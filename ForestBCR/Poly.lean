import ForestBCR.Numerics
import ForestBCR.Model
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# Exact bit complexity of selecting the output (Section 11)

We use the CslibFrontier polynomial-time predicate for multitape Turing machines.
Edge sets are masks in the supplied edge order. The score routine totals the
selected input rationals itself, so no claimed trial costs need be trusted.
-/

namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Mask := List Bool
abbrev Costs := List ℚ
abbrev maskEnc := encList encBool
abbrev costsEnc := encList encRat
abbrev scoreEnc := encProd costsEnc maskEnc

/-- Missing mask entries mean false. Extra mask entries are ignored. -/
def score (c : Costs) (s : Mask) : ℚ :=
  ((List.range c.length).map fun i => if s.getD i false then c.getD i 0 else 0).sum

theorem score_time :
    ComputableInPolyTime (fun z : Costs × Mask => score z.1 z.2) scoreEnc encRat := by
  let z := fst scoreEnc encUnary
  let i := snd scoreEnc encUnary
  have b := listGetDWithInput z.snd' i false
  have q := listGetDWithInput z.fst' i 0
  exact rat_sum.comp (listTabulate ((length_list encRat).comp (fst _ _)) (b.ite q (const 0)))

/-- Ties favor the first trial. -/
def cheaper (c : Costs) (s t : Mask) : Mask :=
  if decide (score c s ≤ score c t) then s else t

variable {I : Type} {input : I ↪ List Bool} {costs : I → Costs}

theorem cheaper_time {s t : I → Mask}
    (hc : ComputableInPolyTime costs input costsEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (ht : ComputableInPolyTime t input maskEnc) :
    ComputableInPolyTime (fun x => cheaper (costs x) (s x) (t x)) input maskEnc :=
  (rat_le' (score_time.comp (hc.prod hs)) (score_time.comp (hc.prod ht))).ite hs ht

theorem cheaper_spec (c : Costs) (s t : Mask) :
    (cheaper c s t = s ∨ cheaper c s t = t) ∧
    score c (cheaper c s t) = min (score c s) (score c t) := by
  simp only [cheaper, decide_eq_true_eq]
  split
  · exact ⟨Or.inl rfl, (min_eq_left ‹_›).symm⟩
  · exact ⟨Or.inr rfl, (min_eq_right (le_of_not_ge ‹_›)).symm⟩

/-- Start with a fallback trial, then process a variable number of other trials. -/
def champion (c : Costs) (s : Mask) (L : List Mask) : Mask := L.foldl (cheaper c) s

theorem champion_spec (c : Costs) (s : Mask) (L : List Mask) :
    champion c s L ∈ s :: L ∧ ∀ t ∈ s :: L, score c (champion c s L) ≤ score c t := by
  induction L generalizing s with
  | nil => simp [champion]
  | cons a L ih =>
    obtain ⟨h,hh⟩ := ih (cheaper c s a)
    obtain ⟨hm,he⟩ := cheaper_spec c s a
    change champion c (cheaper c s a) L ∈ s :: a :: L ∧ _
    constructor
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · rw [h]; exact hm.imp_right Or.inl
      · exact Or.inr (Or.inr h)
    · intro t ht
      have hbound := hh _ (List.mem_cons_self ..)
      rw [he] at hbound
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact (le_min_iff.mp hbound).1
      · exact (le_min_iff.mp hbound).2
      · exact hh _ (List.mem_cons_of_mem _ ht)

theorem champion_time {s : I → Mask} {L : I → List Mask}
    (hc : ComputableInPolyTime costs input costsEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hl : ComputableInPolyTime L input (encList maskEnc)) :
    ComputableInPolyTime (fun x => champion (costs x) (s x) (L x)) input maskEnc := by
  have p := fst scoreEnc maskEnc
  refine foldlWith_of_bounded_growth (step := cheaper) hc hl hs
    (cheaper_time p.fst' p.snd' (snd _ _)) hl.polyBounded_length ?_
  intro x state a ha
  have h := length_le_encList_of_mem maskEnc ha
  rcases (cheaper_spec (costs x) state a).1 with h' | h' <;> rw [h'] <;> omega

/-- Edges refer to their positions, preserving parallel edges. -/
def edges (m : ℕ) (s : Mask) : Finset (Fin m) :=
  Finset.univ.filter fun i => s.getD i.val false

theorem score_eq (c : Costs) (s : Mask) :
    (score c s : ℝ) = price (fun i : Fin c.length => (c.get i : ℝ)) (edges c.length s) := by
  rw [score, List.map_range_eq_ofFn, List.sum_ofFn, price, edges, Finset.sum_filter,
    Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [apply_ite Rat.cast, Rat.cast_zero, List.getD_eq_getElem c 0 i.isLt]
  rfl

theorem champion_correct {V D : Type} (c : Costs) (s : Mask) (L : List Mask)
    (G : Network V (Fin c.length) D)
    (good : ∀ t ∈ s :: L, G.feasible (edges c.length t) ∧ G.forest (edges c.length t)) :
    let F := edges c.length (champion c s L)
    let w := fun i : Fin c.length => (c.get i : ℝ)
    G.feasible F ∧ G.forest F ∧ ∀ t ∈ s :: L, price w F ≤ price w (edges c.length t) := by
  obtain ⟨hm,hle⟩ := champion_spec c s L
  refine ⟨(good _ hm).1, (good _ hm).2, ?_⟩
  intro t ht
  rw [← score_eq, ← score_eq]
  exact_mod_cast hle _ ht

/-- The six fixed timed trials are folded against the isolated-pair forest. -/
def select (c : Costs) (pair : Mask) (timed : Fin 6 → Mask) : Mask :=
  champion c pair (List.ofFn timed)

theorem select_time {pair : I → Mask} {timed : Fin 6 → I → Mask}
    (hc : ComputableInPolyTime costs input costsEnc)
    (hp : ComputableInPolyTime pair input maskEnc)
    (ht : ∀ j, ComputableInPolyTime (timed j) input maskEnc) :
    ComputableInPolyTime (fun x => select (costs x) (pair x) (fun j => timed j x))
      input maskEnc := by
  refine champion_time hc hp ?_
  have h : ∀ n : ℕ, ∀ T : Fin n → I → Mask,
      (∀ j, ComputableInPolyTime (T j) input maskEnc) →
      ComputableInPolyTime (fun x => List.ofFn (fun j => T j x)) input (encList maskEnc) := by
    intro n
    induction n with
    | zero => intro T _; simpa using const ([] : List Mask) (encIn := input) (encOut := encList maskEnc)
    | succ n ih =>
      intro T hT
      simp only [List.ofFn_succ]
      exact (hT 0).cons' (ih (fun j => T j.succ) (fun j => hT j.succ))
  exact h _ timed ht

/-- Real price of the set encoded by an output mask. -/
noncomputable def value (c : Costs) (s : Mask) :=
  price (fun i : Fin c.length => (c.get i : ℝ)) (edges c.length s)

/-- Connect the algebraic bound to the scored masks. The timed index is an
arbitrary witness for the cost used in the ledger. It need not be provided to
the machine. Only the seven actual masks are provided. -/
theorem select_correct {V D : Type} (c : Costs) (pair : Mask) (timed : Fin 6 → Mask)
    (G : Network V (Fin c.length) D)
    (hp : G.feasible (edges c.length pair) ∧ G.forest (edges c.length pair))
    (ht : ∀ j, G.feasible (edges c.length (timed j)) ∧ G.forest (edges c.length (timed j)))
    {B : ℝ} (hB : 0 ≤ B) (j : Fin 6)
    (w : Ledger B (value c (timed j)) (value c pair)) :
    let F := edges c.length (select c pair timed)
    G.feasible F ∧ G.forest F ∧ value c (select c pair timed) ≤ (2 - (1:ℝ) / 115000) * B := by
  have good : ∀ t ∈ pair :: List.ofFn timed,
      G.feasible (edges c.length t) ∧ G.forest (edges c.length t) := by
    intro t ht'
    simp only [List.mem_cons, List.mem_ofFn] at ht'
    rcases ht' with rfl | ⟨i,rfl⟩
    · exact hp
    · exact ht i
  obtain ⟨h₁,h₂,h₃⟩ := champion_correct c pair (List.ofFn timed) G good
  refine ⟨h₁,h₂,le_trans (le_min ?_ ?_) (w.rounding hB)⟩
  · exact h₃ _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · exact h₃ _ (List.mem_cons_self ..)

end ForestBCR.Poly
