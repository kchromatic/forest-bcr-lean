import ForestBCR.PortMatch

/-!
# Overlap over a common partition of locations

A location may have several directed ports but a token uses only one
of them. Restrict its overlaps with j to the part of j's window starting
at the first simultaneous offer. The disjoint subintervals of this
window and the residual marginal law give the overlap inequality.
-/

noncomputable section
namespace ForestBCR.Ray
open Finset Params
open scoped Classical
variable {C E B J T : Type} [Fintype C] [Fintype E] [Fintype B] [Fintype J] [Fintype T]
    [LinearOrder J]

structure Chart (C E B J T : Type) [Fintype T] [Fintype B] [LinearOrder J] where
  port : C → E → Port J T B
  len : C → ℝ
  nn : ∀ i, 0 ≤ len i
  label : T → J
  same : ∀ i e, (port i e).label = label
  mass : T → ℝ
  mass_nn : ∀ t, 0 ≤ mass t
  offer : C → T → Option E
  ticket : ∀ i e t, (port i e).child t = if offer i t = some e then mass t else 0
  dur : J → ℝ
  dur_nn : ∀ j, 0 ≤ dur j
  ordered : Monotone dur
  lo : C → J → ℝ
  hi : C → J → ℝ
  pieces : ∀ j, DisjointLevels (fun i => lo i j) (fun i => hi i j)
  window : ∀ i t e, offer i t = some e →
    0 ≤ lo i (label t) ∧ lo i (label t) ≤ hi i (label t) ∧ hi i (label t) ≤ ε ∧
    len i = (hi i (label t) - lo i (label t)) * dur (label t)

namespace Chart
variable (d : Chart C E B J T)

abbrev Cell (C E J T : Type) := C × E × Port.Choice J T
def vol (x : Cell C E J T) := d.len x.1 * (d.port x.1 x.2.1).amount x.2.2
def offers (x : Cell C E J T) := (d.port x.1 x.2.1).offers x.2.2

omit [Fintype C] [Fintype E] in
lemma vol_nn (x) : 0 ≤ d.vol x := mul_nonneg (d.nn _) ((d.port ..).positive _)

omit [Fintype C] [Fintype E] [Fintype J] in
lemma inj (x) : Set.InjOn d.label ↑(d.offers x) := by
  rw [← d.same x.1 x.2.1]
  exact (d.port ..).injective _

omit [Fintype C] [Fintype E] [Fintype J] in
lemma offered {i e s t} (h : t ∈ d.offers (i,e,s)) : d.offer i t = some e := by
  have hh : 0 < (d.port i e).child t := (mem_filter.mp h).2.2
  rw [d.ticket] at hh
  split at hh;assumption;exact (lt_irrefl _ hh).elim

lemma total : ∑ x, d.vol x = ∑ i, d.len i * (∑ e, (d.port i e).free) := by
  simp only [vol,Fintype.sum_prod_type,← mul_sum,Port.total]

omit [Fintype C] [Fintype E] in
lemma lost (i e t) : (∑ s with t ∈ d.offers (i,e,s), d.vol (i,e,s)) =
    d.len i * (d.port i e).lost t := by
  dsimp only [offers,vol]
  rw [← mul_sum]
  exact congrArg (d.len i * ·) ((d.port i e).marginal t)

def meet (t : T) (j : J) : Finset C :=
  univ.filter fun i => ∃ e, d.offer i t = some e ∧ ∃ t', d.label t' = j ∧ d.offer i t' = some e

omit [Fintype E] [Fintype J] in
lemma meet_offer {t j i} (h : i ∈ d.meet t j) :
    ∃ e, d.offer i t = some e ∧ ∃ t', d.label t' = j ∧ d.offer i t' = some e :=
  (mem_filter.mp h).2

def earlier (t : T) := univ.filter fun j => j < d.label t ∧ (d.meet t j).Nonempty

def offset (t : T) (j : J) :=
  if h : (d.meet t j).Nonempty then d.lo
    ((d.meet t j).exists_min_image (fun i => d.lo i j) h).choose j else 0

omit [Fintype J] [Fintype E] in
lemma meet_spec {t j i} (h : i ∈ d.meet t j) :
    0 ≤ d.lo i j ∧ d.lo i j ≤ d.hi i j ∧ d.hi i j ≤ ε ∧
    d.len i = (d.hi i j - d.lo i j) * d.dur j := by
  obtain ⟨_,e,_,u,rfl,hu⟩ := mem_filter.mp h
  exact d.window _ _ _ hu

omit [Fintype E] in
lemma first {t j} (h : j ∈ d.earlier t) :
    ∃ i ∈ d.meet t j, d.offset t j = d.lo i j ∧
      ∀ u ∈ d.meet t j, d.offset t j ≤ d.lo u j := by
  have hh := (mem_filter.mp h).2.2
  rw [offset,dite_eq_left hh]
  have hm := ((d.meet t j).exists_min_image (fun i => d.lo i j) hh).choose_spec
  exact ⟨_,hm.1,rfl,hm.2⟩

omit [Fintype E] in
lemma bounds {t j} (h : j ∈ d.earlier t) : 0 ≤ d.offset t j ∧ d.offset t j ≤ ε := by
  obtain ⟨i,hi,he,_⟩ := d.first h
  obtain ⟨hn,ha,hb,_⟩ := d.meet_spec hi
  rw [he];exact ⟨hn,ha.trans hb⟩

omit [Fintype E] in
lemma length_bound {t j} (h : j ∈ d.earlier t) :
    ∑ i ∈ d.meet t j, d.len i ≤ (ε - d.offset t j) * d.dur j := by
  obtain ⟨_,_,_,hm⟩ := d.first h
  have hh := (d.pieces j).bound _ (d.bounds h).2 hm
    (fun _ hi => (d.meet_spec hi).2.2.1) (fun _ hi => (d.meet_spec hi).2.1)
  rw [sum_congr rfl (fun i hi => (d.meet_spec hi).2.2.2),← sum_mul]
  exact mul_le_mul_of_nonneg_right hh (d.dur_nn _)

omit [Fintype E] [Fintype J] in
lemma companion {i e s t j} (h : t ∈ d.offers (i,e,s))
    (hj : j ∈ (d.offers (i,e,s)).image d.label) : i ∈ d.meet t j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,e,d.offered h,u,rfl,d.offered hu⟩

omit [Fintype E] in
lemma before (x : Cell C E J T) (t) (ht : t ∈ d.offers x) (j)
    (hj : j ∈ (d.offers x).image d.label) (hh : j < d.label t) : j ∈ d.earlier t :=
  mem_filter.mpr ⟨mem_univ _,hh,x.1,d.companion ht hj⟩

omit [Fintype C] in
lemma at_location (i t) :
    ∑ e, ∑ s with t ∈ d.offers (i,e,s), d.vol (i,e,s) ≤ d.len i * d.mass t := by
  simp_rw [d.lost,← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum
    (fun e _ => (d.port i e).lost_le t)).trans ?_) (d.nn _)
  simp_rw [d.ticket]
  cases h : d.offer i t <;> simp [d.mass_nn]

theorem overlap (t j) (hj : j ∈ d.earlier t) :
    (∑ x, if t ∈ d.offers x ∧ j ∈ (d.offers x).image d.label then d.vol x else 0) ≤
      d.mass t * ((ε - d.offset t j) * d.dur j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [mul_comm (d.mass t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.length_bound hj) (d.mass_nn _))
  unfold meet
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next hm =>
    refine le_trans (sum_le_sum fun e _ => ?_) (d.at_location i t)
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.vol_nn _)
    exact fun _ hh => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2.1⟩
  next hm =>
    refine le_of_eq (sum_eq_zero fun e _ => sum_eq_zero fun s _ => ite_eq_right ?_)
    exact fun h => hm (mem_filter.mp (d.companion h.1 h.2)).2

end Chart
end ForestBCR.Ray
end
