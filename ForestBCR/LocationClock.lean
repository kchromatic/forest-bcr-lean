import ForestBCR.LocationWindows

/-!
Comparison with event time. Every ascending coordinate and every
remaining distance on descent is at most the clock time of the
contact. A ray present at a cell is present through all earlier
phases. These estimates include contacts at either cell boundary.
-/
noncomputable section
namespace ForestBCR
open Network Finset
open scoped Classical
variable {V E D R C : Type} [Fintype V] [Fintype E] {G : Network V E D} {x c : E → ℝ}
    {L : List (Phase V E)} {P Q : Finset E}

namespace Network

def elapsed (L : List (Phase V E)) (Q : Finset E) :=
  integrate L (fun S => if S ⊆ Q then (1:ℝ) else 0)

lemma History.ascends (hist : G.History x P c L) (Q i) :
    G.climb L Q i + observed L Q ≤ elapsed L Q := by
  rw [climb,observed,integrated_add]
  refine hist.on_list fun p _ => ?_
  unfold climbRate
  by_cases he : Q = p.prior
  · rw [← he];simp
  simp only [he,ite_false,add_zero]
  split
  next hh => rw [ite_eq_left hh.1.1]
  split <;> norm_num

lemma History.alive [Fintype D] [LinearOrder D] (hist : G.History x P c L) {j}
    (hj : j ∈ G.separated Q) : elapsed L Q ≤ G.meetTime L j := by
  refine hist.on_list fun p _ => ?_
  unfold delay
  split
  next h => rw [ite_eq_left (separated_anti h hj)]
  split <;> norm_num

end Network

namespace Pruning.Run.Sheet.Mosaic
variable [Fintype D] [LinearOrder D] [Fintype R] [Fintype C]
    {H : Run V E D R} {k : Finset E → Finset V → D} {B : Finset ℝ}
    {s : H.Sheet k L C} {r : R} {u v : D × Bool} {i : C} {l l' : ℝ} (m : s.Mosaic B)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

include hist in
lemma ascent (h : s.Along i r u) (hr : H.root r ∉ s.part i) :
    m.hi i u ≤ elapsed L (s.phase i) := by
  apply (m.fits h).2.trans
  rw [routeHi,routeLo,ite_eq_right hr]
  exact hist.ascends _ _

include hist in
lemma descent (h : s.Along i r u) (hr : H.root r ∈ s.part i) :
    H.G.phi L (H.root r) (H.loc u) - m.lo i u ≤ elapsed L (s.phase i) := by
  have hh := (m.fits h).1
  rw [routeLo,ite_eq_left hr] at hh
  linarith [hist.ascends (s.phase i) (H.root r)]

include hist hs ho hk in
lemma length_bound (hu : s.Along i r u) (hv : s.Along i r v)
    (h : m.mid i v < H.rayTime k L r v) :
    m.hi i u ≤ H.rayTime k L r v := by
  obtain ⟨hr,he⟩ := (m.initial hist hs ho hk hv).mp h
  have hn : H.root r ∉ s.part i := by
    rw [← hv.1];exact (mem_filter.mp hr).2.1
  apply (m.ascent hist hu hn).trans
  obtain ⟨p,hp,hq⟩ := s.mem i
  rw [← hq]
  unfold isRay at hr
  rw [he,hv.1,← hq] at hr
  refine hist.on_list fun q hq => ?_
  split
  next hh => rw [ite_eq_left (ray_sub hs ho hk hq hp hh r hr)]
  split <;> norm_num

include hist hs ho hk in
theorem longer (h : m.Inside i r u l (Params.a*l)) (hp : m.Inside i r v 0 l')
    (he : H.rayTime k L r v = l') : l < l' :=
  (h.2.1.trans (m.interior i u).2).trans_le ((m.length_bound hist hs ho hk h.1 hp.1
    (by rw [he];exact hp.2.2)).trans_eq he)

include hist hs hk in
theorem live_owner {j} (hj : j = (s.label i).1) :
    elapsed L (s.phase i) ≤ H.G.meetTime L j := by
  apply hist.alive
  obtain ⟨p,hp,he⟩ := s.mem i
  obtain ⟨t,ht⟩ := hs.covers p hp
  have hl := s.live i
  rw [← he,← ht] at hl ⊢
  obtain ⟨hm,hk'⟩ := label_iff.mp hl
  rw [hj,← hk']
  exact mem_filter.mpr ⟨mem_univ _,(hk t).live _ hm⟩

end Pruning.Run.Sheet.Mosaic
end ForestBCR
