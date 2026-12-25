import ForestBCR.PortOwners

/-!
# A finite partition of the separating segments

Locations are indexed by prior edges, row and primary label. A finite
partition may split a location arbitrarily, provided the lengths sum
to its time in the growth history. Full and partial ray offers on
these subsegments come from tagged raw paths with one LP copy per
label. They never compete for the same capacity as owner offers.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset ForestBCR.Window Routing Params
open scoped Classical
variable {V E D R C T J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {r : R} {P : Finset E} {u : D × Bool}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T}

structure Sheet (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (C : Type) [Fintype C] where
  phase : C → Finset E
  row : C → R
  label : C → D × Bool
  len : C → ℝ
  nn : ∀ i, 0 ≤ len i
  mem : ∀ i, ∃ p ∈ L, p.prior = phase i
  live : ∀ i, label i ∈ H.labels k (phase i)
  volume : ∀ P r u, (∑ i with (phase i,row i,label i) = (P,r,u), len i) =
    if u ∈ H.labels k P then observed L P else 0

namespace Sheet
variable (s : H.Sheet k L C)

def cap (i : C) := H.windowCapacity (s.row i) (s.phase i) (s.label i)

def isRay (i : C) := s.label i ∈ H.rays k (s.row i) (s.phase i)

lemma integrate (f : Finset E → R → D × Bool → ℝ) :
    (∑ i, s.len i * f (s.phase i) (s.row i) (s.label i)) =
    Network.integrate L (fun A => ∑ r, ∑ u ∈ H.labels k A, f A r u) := by
  rw [← sum_fiberwise univ (fun i => (s.phase i,s.row i,s.label i)),Fintype.sum_prod_type,
    ← weight_times]
  refine sum_congr rfl fun P _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have he (u) (i) (hi : i ∈ univ.filter (fun i => (s.phase i,s.row i,s.label i) = (P,r,u))) :
      s.len i * f (s.phase i) (s.row i) (s.label i) = s.len i * f P r u := by
    obtain ⟨hp,hr,hu⟩ := (show s.phase i = P ∧ s.row i = r ∧ s.label i = u by
      simpa using (mem_filter.mp hi).2)
    rw [hp,hr,hu]
  simp_rw [fun u => sum_congr rfl (he u),← sum_mul,s.volume]
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

lemma total_capacity :
    ∑ i, s.len i * (∑ e, s.cap i e) = Network.integrate L (H.capacityPhase k) := by
  simp_rw [cap,window_sum]
  exact s.integrate (fun P r u => H.G.toward H.root H.x (H.holder P u) r)

def Owners (l : Lists H.G H.root H.x) (h : Family.Supplements H) :=
  ∀ i, Seats l h (s.row i) (s.phase i) (s.label i)

theorem owners_exist (l : Lists H.G H.root H.x) (h : Family.Supplements H)
    (ho : H.G.Ordered L) (hl : ∀ a ∈ L, l.outside a.prior) :
    Nonempty (s.Owners l h) := by
  refine ⟨fun i => Classical.choice ?_⟩
  obtain ⟨p,hp,he⟩ := s.mem i
  rw [← he]
  exact Seats.exists_seats l h (ho _ hp) (hl _ hp) _ _

structure Rays (v : Ray.Tokens J T) where
  row : T → R
  label : T → D × Bool
  raw : T → AP E
  cap : ∀ r u e, ∑ t with row t = r ∧ label t = u ∧ e ∈ raw t, v.mass t ≤ arcs H.x r e
  cross : C → T → Option (E ⊕ E)
  valid : ∀ i t e, cross i t = some e →
    s.isRay i ∧ row t = s.row i ∧ label t = s.label i ∧ e ∈ raw t ∧
    H.G.src e ∈ H.far (s.row i) (s.phase i) (s.label i) ∧
    H.G.dst e ∉ H.far (s.row i) (s.phase i) (s.label i)

namespace Rays
variable {s : H.Sheet k L C} (w : s.Rays v) (a : s.Owners l h)

def offer (i : C) (t : T) (e : E ⊕ E) :=
  if w.cross i t = some e then v.mass t else 0

lemma load (i : C) : Ports.Load (s.cap i) (w.offer i) := by
  refine ⟨fun t e => ?_,fun e => ?_⟩
  · unfold offer;split;exact v.nn _;exact le_rfl
  · unfold offer Sheet.cap windowCapacity
    rw [← sum_filter]
    unfold leaves
    split
    · rw [one_mul]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => v.nn _)) (w.cap _ (s.label i) _)
      intro t ht
      obtain ⟨_,hr,hl,he,_⟩ := w.valid _ _ _ (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,hr,hl,he⟩
    next hn =>
      rw [zero_mul]
      exact (sum_eq_zero fun t ht => False.elim
        (hn (w.valid _ _ _ (mem_filter.mp ht).2).2.2.2.2)).le

def both (i : C) := Sum.elim (a i).traffic (w.offer i)

lemma jointly (i : C) : Ports.Load (s.cap i) (w.both a i) := by
  refine ⟨?_,fun e => ?_⟩
  · rintro (j|t) e
    · exact (a i).load.nn j e
    · exact (w.load i).nn t e
  rw [Fintype.sum_sum_type]
  change ∑ j, (a i).traffic j e + ∑ t, w.offer i t e ≤ _
  by_cases hv : s.isRay i
  · rw [sum_eq_zero (fun j _ => (a i).ray hv j e),zero_add]
    exact (w.load i).cap e
  rw [show (∑ t, w.offer i t e) = 0 from sum_eq_zero fun t _ =>
    ite_eq_right (fun he => hv (w.valid i t e he).1),add_zero]
  exact (a i).load.cap e

def used (t : T) := ∑ i, if (w.cross i t).isSome then s.len i else 0
def occupied := ∑ t, v.mass t * w.used t

lemma sum_offer :
    ∑ i, s.len i * (∑ t, ∑ e, w.offer i t e) = w.occupied := by
  unfold occupied used
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by
    cases he : w.cross i t <;> simp [offer,he,mul_comm]

def free (i : C) (e : E ⊕ E) :=
  s.cap i e - ∑ j, w.both a i j e

lemma free_nn (i e) : 0 ≤ w.free a i e := sub_nonneg.mpr ((w.jointly a i).cap _)

def emptyArea := ∑ i, s.len i * ∑ e, w.free a i e

lemma free_eq :
    w.emptyArea a + w.occupied + Network.integrate L (H.deposit k) =
      Network.integrate L (H.capacityPhase k) := by
  have he (i) : ∑ e, w.free a i e =
      (∑ e, s.cap i e) - H.ownerDeposit (s.row i) (s.phase i) (s.label i) -
      ∑ t, ∑ e, w.offer i t e := by
    unfold free
    rw [sum_sub_distrib,sum_comm
      (f:=fun e j => w.both a i j e)]
    conv_lhs => rhs; rw [Fintype.sum_sum_type]
    simp only [both,Sum.elim_inl,Sum.elim_inr,(a i).measure,sub_add_eq_sub_sub]
  rw [emptyArea]
  simp_rw [he,mul_sub,sum_sub_distrib,s.total_capacity,w.sum_offer]
  rw [s.integrate (fun P r u => H.ownerDeposit r P u)]
  unfold deposit
  ring

end Rays
end Sheet
end ForestBCR.Pruning.Run
end
