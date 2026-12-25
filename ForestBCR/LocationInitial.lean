import ForestBCR.LocationTiling

/-!
The initial interval of each route is precisely the set of regular
locations at which this label is a ray. This also handles a root part
which is active simultaneously with the label's own part.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {P Q S : Finset E} {r : R} {u : D × Bool} {U : Finset V}
    {k : Finset E → Finset V → D} {c : E → ℝ}
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

include hs ho hk in
lemma ray_sub {p q : Phase V E} (hp : p ∈ L) (hq : q ∈ L) (h : p.prior ⊆ q.prior) (r) :
    H.rays k r q.prior ⊆ H.rays k r p.prior := by
  obtain ⟨s,h₁⟩ := hs.covers p hp
  obtain ⟨t,h₂⟩ := hs.covers q hq
  rcases le_total s t with hst|hst
  · rw [← h₁,← h₂];exact ray_earlier hk (h₂ ▸ ho q hq) hst r
  have he : p.prior = q.prior := Subset.antisymm h (by rw [← h₁,← h₂];exact H.grow hst)
  rw [he]

include hist hs ho hk in
lemma ray_inside {p : Phase V E} (hp : p ∈ L) (hr : u ∈ H.rays k r p.prior) :
    H.G.routeHi L p.prior (H.holder p.prior u) (H.root r) (H.loc u) ≤ H.rayTime k L r u := by
  obtain ⟨hu,hn,_⟩ := mem_filter.mp hr
  rw [routeHi,routeLo,ite_eq_right hn,hist.climb_add _ _ (mem_filter.mp hu).2.1]
  refine hist.on_list fun q hq => ?_
  split
  next h => rw [ite_eq_left (ray_sub hs ho hk hq hp h.1 r hr)]
  split <;> norm_num

include hist hs ho hk in
lemma ray_ended {p : Phase V E} (hp : p ∈ L) (hr : u ∉ H.rays k r p.prior) :
    H.rayTime k L r u ≤ H.G.climb L p.prior (H.loc u) := by
  refine hist.on_list fun q hq => ?_
  unfold climbRate
  split
  next hu =>
    have hn : ¬p.prior ⊆ q.prior := fun he => hr (ray_sub hs ho hk hp hq he r hu)
    have he := (hist.chain hq hp).resolve_right hn
    rw [ite_eq_left ⟨⟨he,hn⟩,(mem_filter.mp (mem_filter.mp hu).1).2.1⟩]
  split <;> norm_num

include hist in
lemma ray_root (hu : U ∈ H.G.act Q) (hi : splits U (H.loc u) (H.root r))
    (hr : H.root r ∈ U) :
    H.rayTime k L r u ≤ H.G.routeLo L Q U (H.root r) (H.loc u) := by
  have he := (pick_end hu hi).1 hr
  rw [routeLo,ite_eq_left hr,le_sub_iff_add_le,
    hist.climb_add Q _ (by rwa [he]),rayTime,integrated_add]
  refine hist.on_list fun q _ => ?_
  by_cases hh : H.G.part q.prior (H.loc u) = H.G.part q.prior (H.root r)
  · have hn : u ∉ H.rays k r q.prior := fun h =>
      (mem_filter.mp h).2.1 (by unfold holder;rw [hh];exact H.G.self_part _ _)
    have hq : ¬q.prior ⊆ Q := fun h => apart h (mem_filter.mp hu).1 hi hh
    simp [hn,hq,cutDist_zero _ _ _ _ hh.symm]
  rw [cutDist_eq _ _ _ _ (Ne.symm hh)]
  have he' : (if u ∈ H.rays k r q.prior then (1:ℝ) else 0) ≤
      if H.G.part q.prior (H.loc u) ∈ H.G.act q.prior then 1 else 0 := by
    split
    next h =>
      have ht : H.G.part q.prior (H.loc u) ∈ H.G.act q.prior := (mem_filter.mp (mem_filter.mp h).1).2.1
      rw [ite_eq_left ht]
    split <;> norm_num
  rw [add_comm]
  exact add_le_add (by split_ifs <;> first | norm_num;done | tauto) he'

include hist hs ho hk in
theorem ray_position {p : Phase V E} (hp : p ∈ L) (hu : U ∈ H.G.act p.prior)
    (hi : splits U (H.loc u) (H.root r)) :
    (u ∈ H.rays k r p.prior ∧ H.holder p.prior u = U ∧
      H.G.routeHi L p.prior U (H.root r) (H.loc u) ≤ H.rayTime k L r u) ∨
    H.rayTime k L r u ≤ H.G.routeLo L p.prior U (H.root r) (H.loc u) := by
  by_cases hr : H.root r ∈ U
  · exact .inr (ray_root hist hu hi hr)
  have he : H.holder p.prior u = U := (pick_end hu hi).2 hr
  by_cases hx : u ∈ H.rays k r p.prior
  · exact .inl ⟨hx,he,he ▸ ray_inside hist hs ho hk hp hx⟩
  rw [routeLo,ite_eq_right hr];exact .inr (ray_ended hist hs ho hk hp hx)

include hist hs ho hk in
theorem ray_initial (d : H.G.Location L) (hi : splits d.part (H.loc u) (H.root r)) :
    d.coord (H.root r) (H.loc u) < H.rayTime k L r u ↔
      u ∈ H.rays k r d.phase.prior ∧ H.holder d.phase.prior u = d.part := by
  have hb : H.G.routeLo L d.phase.prior d.part (H.root r) (H.loc u) <
      d.coord (H.root r) (H.loc u) := by
    rw [routeLo,hist.seen_exact d.onList,d.position];split <;> linarith [d.pos,d.interior]
  constructor
  · intro hh
    obtain ⟨hr,he,_⟩ := (ray_position hist hs ho hk d.onList d.active hi).resolve_right
      (not_le_of_gt (hb.trans hh))
    exact ⟨hr,he⟩
  · rintro ⟨hr,he⟩
    have hh := ray_inside hist hs ho hk d.onList hr
    rw [he,routeHi,routeLo,hist.seen_exact d.onList] at hh
    rw [d.position];by_cases h : H.root r ∈ d.part <;> simp only [h,ite_true,ite_false] at hh ⊢ <;> linarith [d.pos,d.interior]

end ForestBCR.Pruning.Run
