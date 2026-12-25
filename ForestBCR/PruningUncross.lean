import ForestBCR.PruningBox
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-!
Uncrossing of the cut multipliers for the pruning lemma. Minimize
a single strictly increasing and strictly concave function of size
on the compact set preserving the needed bounds. This replaces the
two successive tie criteria in the paper.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset
variable {V : Type*} [DecidableEq V]

/-- Indicator for an arc entering the complement. -/
def leaves (S : Finset V) (u v : V) : ℝ := if u ∈ S ∧ v ∉ S then 1 else 0

/-- Undirected cut indicator, with a separate copy for each arc. -/
def crosses (S : Finset V) (u v : V) : ℝ := leaves S u v + leaves S v u

/-- Largest requirement in a root-free cut, or zero for a dummy cut. -/
def need (p : V → ℝ) (r : V) (S : Finset V) : ℝ :=
  if h : r ∉ S ∧ S.Nonempty then p (S.exists_max_image p h.2).choose else 0

lemma le_need {p : V → ℝ} {r v : V} {S : Finset V} (hr : r ∉ S) (hv : v ∈ S) :
    p v ≤ need p r S := by
  have h : r ∉ S ∧ S.Nonempty := ⟨hr,v,hv⟩
  rw [need, dite_eq_left h]
  exact (S.exists_max_image p h.2).choose_spec.2 v hv

lemma need_nonneg {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) (r : V) (S : Finset V) :
    0 ≤ need p r S := by
  unfold need
  split
  · exact hp _
  · exact le_rfl

lemma need_pos {p : V → ℝ} {r : V} {S : Finset V} (h : 0 < need p r S) :
    r ∉ S ∧ ∃ v ∈ S, need p r S = p v := by
  unfold need at *
  split at h
  · rename_i hS
    exact ⟨hS.1,_,(S.exists_max_image p hS.2).choose_spec.1, dite_eq_left hS⟩
  · exact (lt_irrefl _ h).elim

private lemma prefer_inter {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) {r : V}
    {A B : Finset V} (h : need p r (A \ B) < need p r A) :
    need p r A ≤ need p r (A ∩ B) ∧ need p r B ≤ need p r (A ∪ B) := by
  obtain ⟨ha,u,hu,hu'⟩ := need_pos ((need_nonneg hp _ _).trans_lt h)
  constructor
  · rw [hu']
    refine le_need (fun hr => ha (mem_inter.mp hr).1) (mem_inter.mpr ⟨hu, ?_⟩)
    by_contra hb
    exact h.not_ge (hu' ▸ le_need (p := p) (S := A \ B)
      (fun hr => ha (mem_sdiff.mp hr).1) (mem_sdiff.mpr ⟨hu,hb⟩))
  · rcases le_or_gt (need p r B) 0 with hz|hz
    · exact hz.trans (need_nonneg hp _ _)
    obtain ⟨hb,v,hv,hv'⟩ := need_pos hz
    rw [hv']
    exact le_need (by simp [ha,hb]) (mem_union_right A hv)

private lemma uncross_need {p : V → ℝ} (hp : ∀ i, 0 ≤ p i)
    (r : V) (A B : Finset V) :
    need p r A + need p r B ≤ need p r (A ∩ B) + need p r (A ∪ B) ∨
    need p r A + need p r B ≤ need p r (A \ B) + need p r (B \ A) := by
  rcases le_or_gt (need p r A) (need p r (A \ B)) with ha|ha
  · rcases le_or_gt (need p r B) (need p r (B \ A)) with hb|hb
    · exact .inr (add_le_add ha hb)
    · have h := prefer_inter hp hb
      rw [inter_comm, union_comm] at h
      exact .inl (by linarith)
  · have h := prefer_inter hp ha
    exact .inl (add_le_add h.1 h.2)

private lemma uncross_edges (A B : Finset V) (u v : V) :
    crosses (A ∩ B) u v + crosses (A ∪ B) u v ≤ crosses A u v + crosses B u v ∧
    crosses (A \ B) u v + crosses (B \ A) u v ≤ crosses A u v + crosses B u v := by
  by_cases au : u ∈ A <;> by_cases bu : u ∈ B <;>
    by_cases av : v ∈ A <;> by_cases bv : v ∈ B <;>
    simp [crosses, leaves, au, bu, av, bv]

variable [Fintype V]

private def charge (A : Finset V) : ℝ := (2 * Fintype.card V + 1 - (A.card : ℝ)) * A.card

omit [DecidableEq V] in
private lemma charge_mono {A B : Finset V} (h : A ⊂ B) : charge A < charge B := by
  have hs : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (card_lt_card h)
  have hc : (B.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr B.card_le_univ
  unfold charge
  linarith only [mul_pos (sub_pos.mpr hs)
    (show (0:ℝ) < 2 * Fintype.card V + 1 - A.card - B.card by linarith)]

private lemma uncross_charge {A B : Finset V} (ha : ¬A ⊆ B) (hb : ¬B ⊆ A)
    {v : V} (hva : v ∈ A) (hvb : v ∈ B) :
    charge (A ∩ B) + charge (A ∪ B) < charge A + charge B ∧
    charge (A \ B) + charge (B \ A) < charge A + charge B := by
  constructor
  · have hs : ((A ∩ B).card : ℝ) < A.card :=
      Nat.cast_lt.mpr (card_lt_card (ssubset_def.mpr
        ⟨inter_subset_left, fun h => ha (h.trans inter_subset_right)⟩))
    have ht : ((A ∩ B).card : ℝ) < B.card :=
      Nat.cast_lt.mpr (card_lt_card (ssubset_def.mpr
        ⟨inter_subset_right, fun h => hb (h.trans inter_subset_left)⟩))
    have hc : ((A ∪ B).card : ℝ) = A.card + (B.card : ℝ) - (A ∩ B).card := by
      apply eq_sub_of_add_eq
      exact_mod_cast card_union_add_card_inter A B
    unfold charge
    rw [hc]
    linarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]
  · exact add_lt_add
      (charge_mono (ssubset_def.mpr ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hva)).2 hvb⟩))
      (charge_mono (ssubset_def.mpr ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hvb)).2 hva⟩))

/-- Rooted laminarity, stated using a common vertex. -/
def Nested (y : Finset V → ℝ) : Prop :=
  ∀ {A B : Finset V} {v}, 0 < y A → 0 < y B → v ∈ A → v ∈ B → A ⊆ B ∨ B ⊆ A

def form (f y : Finset V → ℝ) : ℝ := ∑ S, y S * f S

def length (y : Finset V → ℝ) (u v : V) : ℝ := form (fun S => crosses S u v) y

omit [DecidableEq V] in
private lemma continuous_form (f : Finset V → ℝ) : Continuous (form f) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private def swapCuts (y : Finset V → ℝ) (A B C D : Finset V) (q : ℝ) (S : Finset V) : ℝ :=
  y S - (if S = A then q else 0) - (if S = B then q else 0) +
        (if S = C then q else 0) + (if S = D then q else 0)

private lemma swap_form (y f : Finset V → ℝ) (A B C D : Finset V) (q : ℝ) :
    form f (swapCuts y A B C D q) =
      form f y + q * (f C + f D - (f A + f B)) := by
  simp only [form, swapCuts, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

omit [Fintype V] in
private lemma swap_nonneg {y : Finset V → ℝ} (hy : ∀ S, 0 ≤ y S) {A B : Finset V}
    (hne : A ≠ B) {q : ℝ} (hq : 0 ≤ q) (ha : q ≤ y A) (hb : q ≤ y B)
    (C D S : Finset V) : 0 ≤ swapCuts y A B C D q S := by
  unfold swapCuts
  refine add_nonneg (add_nonneg ?_ (by split <;> first | exact hq | exact le_rfl))
    (by split <;> first | exact hq | exact le_rfl)
  by_cases h : S = A
  · subst S; simp [hne, ha]
  by_cases k : S = B
  · subst S; simp [h, hb]
  simp [h, k, hy]

private def admissible (p : V → ℝ) (r : V) (y : Finset V → ℝ) : Set (Finset V → ℝ) :=
  Set.Icc 0 (fun _ => form (fun _ => 1) y) ∩
  ({z | form (fun _ => 1) z ≤ form (fun _ => 1) y} ∩
   {z | form (need p r) y ≤ form (need p r) z} ∩
    ⋂ u : V, ⋂ v : V, {z | length z u v ≤ length y u v})

private lemma compact_admissible (p : V → ℝ) (r : V) (y : Finset V → ℝ) :
    IsCompact (admissible p r y) := by
  refine isCompact_Icc.inter_right (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
  · exact isClosed_le (continuous_form _) continuous_const
  · exact isClosed_le continuous_const (continuous_form _)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_form _) continuous_const

private lemma mem_admissible {p : V → ℝ} {r : V} {y z : Finset V → ℝ}
    (hz : ∀ S, 0 ≤ z S)
    (hh : form (fun _ => 1) z ≤ form (fun _ => 1) y)
    (hn : form (need p r) y ≤ form (need p r) z)
    (hl : ∀ u v, length z u v ≤ length y u v) : z ∈ admissible p r y := by
  refine ⟨⟨hz, fun S => le_trans ?_ hh⟩, ⟨hh,hn⟩, Set.mem_iInter.mpr fun u =>
    Set.mem_iInter.mpr fun v => hl u v⟩
  simp only [form, mul_one]
  exact single_le_sum (fun T _ => hz T) (mem_univ S)

/-- Uncross multipliers without decreasing the demand or increasing any
arc's length. Dummy cuts, including cuts containing the root, cause no
difficulty. -/
theorem uncross {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (r : V)
    {y : Finset V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    ∃ z : Finset V → ℝ, (∀ S, 0 ≤ z S) ∧ Nested z ∧
      form (need p r) y ≤ form (need p r) z ∧ ∀ u v, length z u v ≤ length y u v := by
  obtain ⟨z,hz,hm⟩ := (compact_admissible p r y).exists_isMinOn
    ⟨y, mem_admissible hy le_rfl le_rfl (fun _ _ => le_rfl)⟩
    (continuous_form charge).continuousOn
  have hn : ∀ S, 0 ≤ z S := hz.1.1
  have hl (u v) : length z u v ≤ length y u v :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hz.2.2 u) v
  refine ⟨z, hn, ?_, hz.2.1.2, hl⟩
  intro A B v hA hB ha hb
  by_contra! h
  have hne : A ≠ B := fun he => h.1 (he ▸ Subset.rfl)
  let q := min (z A) (z B)
  have hq : 0 < q := lt_min hA hB
  have bad (C D : Finset V)
      (hs : need p r A + need p r B ≤ need p r C + need p r D)
      (he : ∀ u v, crosses C u v + crosses D u v ≤ crosses A u v + crosses B u v)
      (hf : charge C + charge D < charge A + charge B) : False := by
    have hm' : swapCuts z A B C D q ∈ admissible p r y := by
      refine mem_admissible (swap_nonneg hn hne hq.le (min_le_left _ _) (min_le_right _ _) C D)
        ?_ ?_ ?_
      · rw [swap_form, sub_self, mul_zero, add_zero]
        exact hz.2.1.1
      · rw [swap_form]
        exact hz.2.1.2.trans (le_add_of_nonneg_right (mul_nonneg hq.le (sub_nonneg.mpr hs)))
      · intro u w
        unfold length
        rw [swap_form]
        exact le_trans (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr (he u w)))) (hl u w)
    have hbest : form charge z ≤ form charge (swapCuts z A B C D q) := hm hm'
    rw [swap_form] at hbest
    linarith only [hbest, mul_pos hq (sub_pos.mpr hf)]
  have hc := uncross_charge h.1 h.2 ha hb
  rcases uncross_need hp r A B with h1|h2
  · exact bad _ _ h1 (fun u w => (uncross_edges A B u w).1) hc.1
  · exact bad _ _ h2 (fun u w => (uncross_edges A B u w).2) hc.2

end ForestBCR.Pruning
