import ForestBCR.SpineOverlap
import ForestBCR.Endgame

/-!
# Winner and ray-distance estimates using the tested stars

The weighted distance consequences proved by the star machine suffice
for the whole charge for winners. We also use the observed score of
the greedy triples here, with the tie order fixed by the machine.
-/

noncomputable section
namespace ForestBCR.Poly.Deletion
open Pruning Pruning.Run Network Finset Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E}
    {c : E → ℝ} {S : Finset (D × Bool)}

theorem DistanceTests.ray_distance (hp : DistanceTests H k L c S)
    (hist : H.G.History H.x.total P c L) (n : R → D × Bool → ℝ)
    (hn : ∀ r u, n r u ≤ H.mass r u) :
    ∑ r, ∑ u ∈ S, n r u * H.shortfall c r (H.rayTime k L r) u ≤ A * (lam * H.widthTotal k L) := by
  have hh (r) : ∑ u ∈ S, n r u * H.shortfall c r (H.rayTime k L r) u ≤
      A * (lam * integrate L (H.heightP k r)) := by
    apply hp.distance_ambient hist r (n r) (hn r) (by norm_num [lam])
      (f:=fun u P => if u ∈ H.rays k r P then (1:ℝ) else 0)
      (fun u _ => ray_time_le hist k r u) (by intros;split <;> norm_num)
    intro u _ T h
    split at h
    next hu =>
      obtain ⟨hl,_,hsmall⟩ := mem_filter.mp hu
      obtain ⟨hU,he⟩ := (mem_filter.mp hl).2
      have h₀ : base (share H.x r) u.1 ≤ H.heightP k r T := by
        rw [← he]
        exact le_peak (i:=H.holder T u) hU
      exact (small_share (p:=share H.x r) (i:=u.1) (H.valid.p u.1 r) hsmall).trans
        (mul_le_mul_of_nonneg_left h₀ (by norm_num [lam]))
    · norm_num at h
  apply le_trans (sum_le_sum (fun r _ => hh r))
  rw [← mul_sum,← mul_sum,integrate_sum]
  exact le_rfl

end ForestBCR.Poly.Deletion

namespace ForestBCR.Pruning.Run.Family.Winners
open Network Finset ForestBCR.Window Routing Segments
open Params (A a lam)
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t₀ : ℝ} {i : G}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {l : Lists H.G H.root H.x}
    (z : d.Winners D₀ l)


open Poly.Deletion
lemma dist_sum_tested (hist : H.G.History H.x.total P c L) (hp : DistanceTests H k L c D₀) :
    ∑ i ∈ z.W, d.mass i * z.gap k L c i ≤ A * (lam * H.widthTotal k L) := by
  refine le_trans (le_of_eq ?_) (hp.ray_distance hist z.supply z.supply_le)
  rw [← sum_fiberwise z.W d.row]
  refine sum_congr rfl fun r _ => ?_
  have h : ∀ i ∈ z.W.filter (fun i => d.row i = r), z.pick i ∈ D₀ :=
    fun i hi => z.kept i (mem_filter.mp hi).1
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun u _ => ?_
  rw [supply,sum_mul,filter_filter]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨_,hr,hu⟩ := mem_filter.mp hi
  rw [gap,hr,hu]


/-- Eliminate winners by combining the distance and triple comparisons.
The excesses on winner prefixes are paid in the total full-walk budget. -/
theorem estimate_tested [LinearOrder (Triple D)]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : DistanceTests H k L c D₀)
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀)
    (w e : G → ℝ) (hw : ∀ i ∈ z.W, Nonempty (z.Passage k L c i (w i)))
    (he : ∀ i ∈ z.W, w i ≤ a * z.span k L i + e i) :
    let s := H.G.stats H.root H.x c L
    2 * (∑ i ∈ z.W, d.mass i * (z.span k L i - d.height L i)) ≤
      4 * (s.excess + A * lam * H.widthTotal k L) +
      (2*H.thirdTotal L + 2*s.F + 2*s.excess + 6*t₀) +
      5 * (∑ i ∈ z.W, d.mass i * e i) := by
  have hh (i : G) (hi : i ∈ z.W) :
      2 * (z.span k L i - d.height L i) ≤
        4 * (z.first L c i + z.gap k L c i) +
        (z.surcharge L i + z.first L c i + z.second L c i + z.bid k L c i) + 5 * e i := by
    obtain ⟨p⟩ := hw i hi
    refine Ray.winners (w:=w i) ?_ ?_ (he _ hi)
    · linarith only [p.first_test hist]
    · linarith only [p.second_test hist hs ho hk]
  have hsum := sum_le_sum (s:=z.W) (fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (d.nn i))
  dsimp only
  simp only [mul_add,mul_left_comm,sum_add_distrib,← mul_sum] at hsum
  change _ ≤ 4 * ((H.G.stats H.root H.x c L).excess + _) +
      (2 * _ + 2 * integrate L (H.G.fCharge H.root H.x) + _ + _) + _
  linarith only [hsum,z.first_sum hist,z.second_sum hist,z.surcharge_sum hist ho,
    z.dist_sum_tested hist hp,z.bid_sum ht]


end ForestBCR.Pruning.Run.Family.Winners

namespace ForestBCR.Pruning.Run.Family.Pieces
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {θ t₀ : ℝ} (p : d.Pieces l k L c D₀ v θ)


open Poly.Deletion
lemma winner_bound_tested [LinearOrder (Triple D)]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : DistanceTests H k L c D₀)
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀)
    (hθ : θ ≤ ε) :
    let s := H.G.stats H.root H.x c L
    p.deficit ≤ 4 * (s.excess + A * lam * H.widthTotal k L) +
      (2*H.thirdTotal L + 2*s.F + 2*s.excess + 6*t₀) + 5 * v.excess := by
  have hh := p.winners.estimate_tested hist hs ho hk hp ht (fun i => p.walk i (p.pick i)) p.excess
    (fun i hi => ⟨p.winner_path i hi⟩) (p.winner_cost hθ)
  simp only [deficit,extra,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← p.f.surplus_total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (d.nn i) (p.excess_nn i))


end ForestBCR.Pruning.Run.Family.Pieces
end

