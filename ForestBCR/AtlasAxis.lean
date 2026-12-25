import ForestBCR.LedgerBitWindow
import ForestBCR.PolySort

/-! # A rational offset axis covering all active intervals -/
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime RayIndex LedgerBit Pruning Finset Network
open scoped Classical

def marksAt (a : Request) (i : Row) (t : PathKey) := [winLo a i t,winHi a i t]
def allMarks (a : Request) (s : Slot) (ws : List Row) :=
  ws.flatMap fun i => (tags a s).flatMap (marksAt a i)

def cap : ℚ := 188 / 1000
def trim (l : Costs) := 0 :: cap :: l.filter fun z => decide (0 ≤ z) && decide (z ≤ cap)
def axisList (l : Costs) := increasing (trim l)
def value (l : Costs) (i : ℕ) := (axisList l).getD i 0
def span (l : Costs) (i : ℕ) : ℚ × ℚ :=
  ((value l i + value l (i+1)) / 2, value l i)
def portfolio (l : Costs) := (List.range ((axisList l).length - 1)).map (span l)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {ws : I → List Row}
    {l : I → Costs} {i : I → ℕ}
theorem allMarks_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input rowsEnc) :
    ComputableInPolyTime (fun z => allMarks (a z) (s z) (ws z)) input costsEnc := by
  let p := fst input rowEnc
  let q := fst (encProd input rowEnc) pathKeyEnc
  have x := winLo_time (ha.comp q.fst') q.snd' (snd _ _)
  have y := winHi_time (ha.comp q.fst') q.snd' (snd _ _)
  have g := flatMapWithInput (f:=fun z : I × Row => marksAt (a z.1) z.2)
    ((tags_time ha hs).comp p) (x.cons' (y.cons' (const [])))
  exact flatMapWithInput (f:=fun z i => (tags (a z) (s z)).flatMap (marksAt (a z) i)) hw g

theorem axisList_time : ComputableInPolyTime axisList costsEnc costsEnc := by
  let z := snd costsEnc encRat
  have k := bool_and.comp ((rat_le' (const 0) z).prod (rat_le' z (const cap)))
  exact increasing_time.comp ((const 0).cons' ((const cap).cons' (filterWith k id' id')))

theorem value_time (hl : ComputableInPolyTime l input costsEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => value (l z) (i z)) input encRat :=
  listGetDWithInput (axisList_time.comp hl) hi 0

abbrev offsetEnc := encProd encRat encRat
theorem portfolio_time : ComputableInPolyTime portfolio costsEnc (encList offsetEnc) := by
  let p := fst costsEnc encUnary
  let q := snd costsEnc encUnary
  have x := value_time p q
  have y := value_time p (unary_succ.comp q)
  exact mapWithInput (f:=span) (range.comp (unary_sub' (length_list' axisList_time) (const 1)))
    ((rat_div' (rat_add' x y) (const 2)).prod x)
end Time


noncomputable section
theorem cap_real : (cap:ℝ) = Params.ε := by norm_num [cap,Params.ε]

theorem mem_axis (l : Costs) (x : ℚ) :
    x ∈ axisList l ↔ x = 0 ∨ x = cap ∨ x ∈ l ∧ 0 ≤ x ∧ x ≤ cap := by
  simp [axisList,trim]

theorem axis_bounds {x : ℚ} {l : Costs} (h : x ∈ axisList l) : 0 ≤ x ∧ x ≤ cap := by
  rcases (mem_axis l x).mp h with rfl|rfl|⟨_,h⟩
  · norm_num [cap]
  · norm_num [cap]
  exact h

theorem axis_pos (l : Costs) : 0 < (axisList l).length :=
  List.length_pos_of_mem ((mem_axis l 0).mpr (.inl rfl))

theorem value_get {l : Costs} {i : ℕ} (h : i < (axisList l).length) :
    value l i = (axisList l)[i] := by rw [value,List.getD_eq_getElem _ _ h]

theorem value_mem {l : Costs} {i : ℕ} (h : i < (axisList l).length) :
    value l i ∈ axisList l := by rw [value_get h];exact List.getElem_mem _

theorem value_witness {l : Costs} {x : ℚ} (h : x ∈ axisList l) :
    ∃ i < (axisList l).length, value l i = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨_,hi,(value_get hi).trans he⟩

theorem value_strict {l : Costs} {i j : ℕ} (h : i < j) (hj : j < (axisList l).length) :
    value l i < value l j := by
  rw [value_get (h.trans hj),value_get hj]
  exact List.pairwise_iff_getElem.mp (increasing_strict (trim l)) i j (h.trans hj) hj h


def axis (l : Costs) : Ray.Axis where
  n := (axisList l).length - 1
  cut i := value l i
  start := by
    obtain ⟨i,hi,he⟩ := value_witness ((mem_axis l 0).mpr (.inl rfl))
    have hz : i = 0 := by
      by_contra! h
      exact (axis_bounds (value_mem (axis_pos l))).1.not_gt
        ((value_strict (Nat.pos_of_ne_zero h) hi).trans_eq he)
    subst i
    exact_mod_cast he
  stop := by
    have hu := axis_pos l
    obtain ⟨i,hi,he⟩ := value_witness ((mem_axis l cap).mpr (.inr (.inl rfl)))
    have hz : i = (axisList l).length - 1 := by
      by_contra h
      have hh := value_strict (l:=l) (i:=i) (j:=(axisList l).length-1) (by omega) (by omega)
      exact (axis_bounds (value_mem (l:=l) (i:=(axisList l).length-1) (by omega))).2.not_gt
        (he.symm.trans_lt hh)
    rw [← hz,he,cap_real]
  strict i j hij hj := by
    have hu := axis_pos l
    exact Rat.cast_lt.mpr (value_strict hij (by omega))

theorem axis_in {l : Costs} {x : ℚ} (h : x ∈ l) {y : ℝ} (he : (x:ℝ) = y)
    (hy : 0 ≤ y) (hu : y ≤ Params.ε) : (axis l).contains y := by
  subst y
  rw [← cap_real] at hu
  obtain ⟨i,hi,hi'⟩ := value_witness ((mem_axis l x).mpr
    (Or.inr (Or.inr ⟨h,Rat.cast_nonneg.mp hy,Rat.cast_le.mp hu⟩)))
  exact ⟨i,by change i ≤ (axisList l).length - 1; omega,congrArg Rat.cast hi'⟩

theorem portfolio_covers (l : Costs) (i : ℕ) (hi : i < (axis l).n) :
    ∃ b ∈ portfolio l, (b.1:ℝ) = (axis l).point i ∧ (b.2:ℝ) = (axis l).cut i := by
  change i < (axisList l).length-1 at hi
  refine ⟨span l i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_,rfl⟩
  simp only [span,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]; rfl


variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {P : Finset (Fin m)} {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {C : Type} [Fintype C] {q : H.Sheet k L C} {μ : q.Mosaic u.grid}
  {ws : List Row} {f : C → Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p

include h hw hg hr hf
omit [Fintype J] in
theorem fits :
    (u.marks hist hs ho hk μ).fits (axis (allMarks A s ws)) := by
  intro i t ht
  obtain ⟨hl,hm,hu,_⟩ := (u.marks hist hs ho hk μ).time i t ht
  have one (x : ℚ) (hx : x ∈ marksAt A (f i) (Scan.tagOf G c p u t)) :
      x ∈ allMarks A s ws :=
    List.mem_flatMap.mpr ⟨_,(hf.mem _).mpr ⟨i,rfl⟩,List.mem_flatMap.mpr
      ⟨_,(h.keys _).mpr ⟨t,rfl⟩,hx⟩⟩
  have h₁ := winLo_eq h hw hg hr hf hist hs ho hk i t
  have h₂ := winHi_eq h hw hg hr hf hist hs ho hk i t
  exact ⟨axis_in (one _ (List.mem_cons_self ..)) h₁ hl (hm.trans hu),
    axis_in (one _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h₂ (hl.trans hm) hu⟩

end
end ForestBCR.Poly.Atlas

