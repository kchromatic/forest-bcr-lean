import ForestBCR.LocationInitial
import ForestBCR.LocationTrace
import ForestBCR.PortSheet

/-!
A finite sheet covering all separating locations in all rows.
Given any finite set of breakpoints in route coordinates, insert
every inverse image in both possible orientations. Open cells are
therefore stable simultaneously for all the tests on the routes.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Selection.Levels ForestBCR.Subdivision
open scoped Classical
variable {V E D R C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {P Q : Finset E} {r : R} {u : D × Bool} {U : Finset V}
    {k : Finset E → Finset V → D} {c : E → ℝ} {B : Finset ℝ} [Fintype C]

namespace Sheet

def part (s : H.Sheet k L C) (i : C) := H.holder (s.phase i) (s.label i)
def base (s : H.Sheet k L C) (i : C) := H.root (s.row i)

def coordinate (s : H.Sheet k L C) (i : C) (v : V) (t : ℝ) :=
  if s.base i ∈ s.part i then
    H.G.phi L (s.base i) v - H.G.climb L (s.phase i) (s.base i) - t
  else H.G.climb L (s.phase i) v + t

def Grid (s : H.Sheet k L C) (B : Finset ℝ) (left right : C → ℝ) : Prop :=
  (∀ i, 0 ≤ left i ∧ left i < right i ∧ right i ≤ observed L (s.phase i) ∧
    right i - left i = s.len i) ∧
  (∀ i j, i ≠ j → s.phase i = s.phase j → s.row i = s.row j → s.label i = s.label j →
    right i ≤ left j ∨ right j ≤ left i) ∧
  ∀ i v t, left i < t → t < right i → s.coordinate i v t ∉ B

structure Mosaic (s : H.Sheet k L C) (B : Finset ℝ) where
  left : C → ℝ
  right : C → ℝ
  grid : Grid s B left right

namespace Refine

def cuts (G : Network V E D) (L : List (Phase V E)) (B : Finset ℝ) (P : Finset E) :=
  univ.biUnion (fun v => univ.biUnion fun r =>
    (B.image (fun z => z - G.climb L P v)) ∪
    (B.image (fun z => G.phi L r v - G.climb L P r - z)))

def ticks (G : Network V E D) (L : List (Phase V E)) (B : Finset ℝ) (P : Finset E) :=
  (insert (observed L P) (cuts G L B P)).filter (fun t => 0 < t ∧ t ≤ observed L P)

def pool (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E)) (B : Finset ℝ)
    (j : Finset E × R × (D × Bool)) :=
  if j.2.2 ∈ H.labels k j.1 then ticks H.G L B j.1 else ∅

abbrev Cell (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (B : Finset ℝ) :=
  Σ j, ↥(pool H k L B j)

variable (i : Cell H k L B)

lemma live : i.1.2.2 ∈ H.labels k i.1.1 ∧ i.2.val ∈ ticks H.G L B i.1.1 := by
  have hh := i.2.property
  unfold pool at hh;split at hh
  · exact ⟨by assumption,hh⟩
  contradiction

lemma bounds : 0 < i.2.val ∧ i.2.val ≤ observed L i.1.1 := (mem_filter.mp (live i).2).2

def left (i : Cell H k L B) :=
  highest ((ticks H.G L B i.1.1).filter (· < i.2.val))

lemma lt : left i < i.2.val := by
  have hh : left i ∈ insert 0 ((ticks H.G L B i.1.1).filter (· < i.2.val)) := max'_mem _ (insert_nonempty _ _)
  rcases mem_insert.mp hh with h|h
  · rw [h];exact (bounds i).1
  exact (mem_filter.mp h).2

lemma gap : Gap (ticks H.G L B i.1.1) (left i) i.2.val := by
  intro t hl ht h
  exact hl.not_ge (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h,ht⟩)))

omit [Fintype D] [LinearOrder D] in
lemma sum (hist : H.G.History H.x.total P c L) (Q) (B : Finset ℝ) :
    ∑ t ∈ ticks H.G L B Q, Selection.Levels.width (ticks H.G L B Q) t = observed L Q := by
  rw [sum_width _ (fun t ht => (mem_filter.mp ht).2.1)]
  refine le_antisymm (highest_le (hist.seen_nn _) (fun t ht => (mem_filter.mp ht).2.2)) ?_
  rcases (hist.seen_nn Q).eq_or_lt with he|h
  · exact he.ge.trans (highest_nn _)
  exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_self ..,h,le_rfl⟩))

variable (hist : H.G.History H.x.total P c L) (k : Finset E → Finset V → D) (B : Finset ℝ)

def sheet : H.Sheet k L (Cell H k L B) where
  phase i := i.1.1
  row i := i.1.2.1
  label i := i.1.2.2
  len i := i.2.val - left i
  nn i := sub_nonneg.mpr (lt i).le
  mem i := seen ((bounds i).1.trans_le (bounds i).2)
  live i := (live i).1
  volume Q r u := by
    rw [sum_filter,Fintype.sum_sigma]
    rw [sum_eq_single (Q,r,u)]
    · simp only [ite_true]
      have he := Finset.sum_attach (pool H k L B (Q,r,u)) (Selection.Levels.width (ticks H.G L B Q))
      rw [← attach_eq_univ]
      refine he.trans ?_
      unfold pool
      by_cases h : u ∈ H.labels k Q
      · simp only [h,ite_true];exact sum hist Q B
      simp only [h,ite_false,sum_empty]
    · intro j _ hj
      exact sum_eq_zero fun _ _ => ite_eq_right hj
    simp

def mosaic : (sheet hist k B).Mosaic B where
  left i := left i
  right i := i.2.val
  grid := by
    refine ⟨fun i => ⟨highest_nn _,lt i,(bounds i).2,rfl⟩,?_,?_⟩
    · intro i j hn hp hr hu
      have hh : i.1 = j.1 := Prod.ext hp (Prod.ext hr hu)
      have hne : i.2.val ≠ j.2.val := by
        intro he;apply hn;cases i;cases j
        simp only at hh he
        subst_vars;congr;exact Subtype.ext he
      rcases lt_or_gt_of_ne hne with h|h
      · have ht := (live i).2
        rw [show i.1.1 = j.1.1 from hp] at ht
        exact .inl (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ht,h⟩)))
      · have ht := (live j).2
        rw [show j.1.1 = i.1.1 from hp.symm] at ht
        exact .inr (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨ht,h⟩)))
    · intro i v t hl ht he
      refine gap i t hl ht (mem_filter.mpr ⟨mem_insert_of_mem ?_,(highest_nn _).trans_lt hl,
        ht.le.trans (bounds i).2⟩)
      refine mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr
        ⟨(sheet hist k B).base i,mem_univ _,mem_union.mpr ?_⟩⟩
      unfold coordinate at he
      split at he
      · exact .inr (mem_image.mpr ⟨_,he,by dsimp only [sheet];ring⟩)
      · exact .inl (mem_image.mpr ⟨_,he,by dsimp only [sheet];ring⟩)
end Refine

theorem mosaic_exists (hist : H.G.History H.x.total P c L) (k : Finset E → Finset V → D)
    (B : Finset ℝ) :
    ∃ (C : Type) (_ : Fintype C) (s : H.Sheet k L C), Nonempty (s.Mosaic B) :=
  ⟨_,_,_,⟨Refine.mosaic hist k B⟩⟩

end Sheet
end ForestBCR.Pruning.Run
