import ForestBCR.SpineShortcut
import ForestBCR.PortLoss

/-!
# Overlap tests for a finite set of purchased walks

For each token it suffices to list the rounded spines used by the
whole walk and its suffix. No list of mutual contacts, earlier labels
or prefix assignments is required by the deletion algorithm.
-/

noncomputable section
namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning Pruning.Run Ray Segments Params Restoration ForestBCR.Window
open scoped Classical
variable {V E D R C M B J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype M] [Fintype B] [Fintype T]
    [LinearOrder J] [Fintype J] {H : Run V E D R}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {c : E → ℝ} {S : Finset (D × Bool)} {d : Chart C M B J T}
    {X : Finset (Finset E)}


open WindowWalks

def Entire (w : H.WindowWalks k L c S d) (t : T) (N : Finset E) :=
  View H.G c (H.loc (w.loc (d.label t))) (fun j => H.loc (w.loc j)) (d.earlier t)
    (w.cost t + ∑ j ∈ d.earlier t, lead d t j) N

def Tail (w : H.WindowWalks k L c S d) (t : T) (N : Finset E) :=
  (d.earlier t).Nonempty → ∃ v, View H.G c v (fun j => H.loc (w.loc j)) (d.earlier t)
    (w.cost t - d.dur (d.label t) + ∑ j ∈ d.earlier t, lead d t j) N

structure ListedWalks (w : H.WindowWalks k L c S d) (X : Finset (Finset E)) : Prop where
  whole : ∀ t, ∃ N ∈ X, Entire w t N
  suffix : ∀ t, ∃ N ∈ X, Tail w t N

namespace ListedWalks

omit [Fintype D] [Fintype M] in
lemma whole_possible (w : H.WindowWalks k L c S d) (t : T) :
    ∃ B, Entire w t B := by
  obtain ⟨θ,B,N,h,hn,hprice⟩ := same_threshold (I:=d.earlier t)
    (f:=lead d t) (Q:=w.joins t) (w.whole t) (fun _ hj => w.prefix_funds hj)
  refine ⟨B,N,?_,hprice⟩
  intro i hi
  obtain ⟨j,e,hj,he⟩ := hn _ hi
  exact (enlarge he subset_union_right).trans (enlarge (h _ _ hj).symm subset_union_left)

omit [Fintype D] [Fintype M] in
lemma tail_possible (w : H.WindowWalks k L c S d) (t : T) :
    ∃ B, Tail w t B := by
  by_cases ht : (d.earlier t).Nonempty
  case neg => exact ⟨∅,fun h => (ht h).elim⟩
  obtain ⟨j,h⟩ := ht
  obtain ⟨_,_,i,hi⟩ := mem_filter.mp h
  obtain ⟨_,e,h',_⟩ := mem_filter.mp hi
  obtain ⟨θ,B,N,h,hn,hprice⟩ := same_threshold (I:=d.earlier t)
    (f:=lead d t) (Q:=w.joins t) (w.suffix t ⟨i,e,h'⟩) (fun _ hj => w.prefix_funds hj)
  refine ⟨B,fun _ => ⟨w.paint i e θ,N,?_,hprice⟩⟩
  intro a ha
  obtain ⟨i',e',hi',he⟩ := hn a ha
  exact (enlarge he subset_union_right).trans (enlarge (h _ _ hi' _ _ h') subset_union_left)

omit [Fintype D] [Fintype M] in
theorem finite (w : H.WindowWalks k L c S d) :
    ∃ X, X.card ≤ 2 * Fintype.card T ∧ ListedWalks w X := by
  choose f hf using whole_possible w
  choose g hg using tail_possible w
  refine ⟨univ.image f ∪ univ.image g,?_,fun t => ⟨_,mem_union_left _
    (mem_image_of_mem f (mem_univ t)),hf t⟩,fun t => ⟨_,mem_union_right _
    (mem_image_of_mem g (mem_univ t)),hg t⟩⟩
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _))
    (card_image_le.trans (card_le_univ _)))

variable {w : H.WindowWalks k L c S d} (z : ListedWalks w X) (hp : Good H k L c S X)

include z hp in
omit [Fintype M] in
lemma first (t : T) : A * (∑ j ∈ d.earlier t, d.dur j) ≤ w.cost t + ∑ j ∈ d.earlier t, lead d t j :=
  hp.from_view (w.kept t) (w.distinct_other t) (fun _ hi =>
    ⟨(w.other hi).1,(w.other hi).2.1⟩) (fun _ hi => (w.other hi).2.2.2)
    (d.dur_nn _) (fun _ hi => (w.other hi).2.2.1) (w.dur t) (z.whole t)

include z hp in
omit [Fintype M] in
lemma second {t : T} {j : J} (h : j ∈ d.earlier t)
    (hm : ∀ i ∈ d.earlier t, d.dur i ≤ d.dur j) :
    A * ((∑ i ∈ d.earlier t, d.dur i) - d.dur j) ≤
      w.cost t - d.dur (d.label t) + ∑ i ∈ d.earlier t, lead d t i := by
  obtain ⟨B,hB,h'⟩ := z.suffix t
  obtain ⟨v,N,hn,hprice⟩ := h' ⟨j,h⟩
  exact ((hp B hB).indexed (w.distinct_other t) (fun _ hi => (w.other hi).1)
    (fun _ hi => (w.other hi).2.2.2) (d.dur_nn _) hm hn).trans hprice

def layout (z : ListedWalks w X) (hp : Good H k L c S X) :
    Overlap.Layout J T (Chart.Cell C M J T) where
  label := d.label
  offers := d.offers
  inj := d.inj
  vol := d.vol
  vol_nn := d.vol_nn
  mass := d.mass
  mass_nn := d.mass_nn
  dur := d.dur
  dur_nn := d.dur_nn
  v := w.excess
  v_nn := w.nn
  earlier := d.earlier
  all_earlier := d.before
  u := d.offset
  offset_nn _ _ h := (d.bounds h).1
  offset_le _ _ h := (d.bounds h).2
  overlap_bound := d.overlap
  walk := w.cost
  walk_cost := w.price
  lead := lead d
  lead_cost _ _ _ := le_rfl
  whole := z.first hp
  suffix _ _ := z.second hp

end ListedWalks
end ForestBCR.Poly.Deletion.Spine
end

