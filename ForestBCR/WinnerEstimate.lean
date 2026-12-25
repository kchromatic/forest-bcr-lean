import ForestBCR.WinnerMass
import ForestBCR.RayDuration

/-!
# Winners in groups with a short owner

The prefix of a winning group reaches a point on the owner's A-path.
A link may end in the interior of a physical edge. The first comparison
uses a funded suffix to the root and the second buys both paths. In a
direct group the first comparison ends at the physical root itself.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family.Winners
open Network Finset Window Routing Segments
open Params (A a lam)
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t₀ : ℝ} {i : G}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {l : Lists H.G H.root H.x}
    (z : d.Winners D₀ l)

def span (k : Finset E → Finset V → D) (L : List (Phase V E)) (i : G) :=
  H.rayTime k L (d.row i) (z.pick i)

structure Passage (z : d.Winners D₀ l) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (i : G) (w : ℝ) where
  stop : ℝ → V
  pre : link H.G c w (site (H.loc (z.pick i))) stop
  rest : link H.G c (d.height L i + z.first L c i) stop (site (H.root (d.row i)))
  win : ∀ j, d.owner i = some j → d.height L i < z.span k L i
  Apath : ∀ j, d.owner i = some j →
    Route H.G.src H.G.dst (H.root (d.row i)) (l.a (d.row i) j) (z.u i)
  Bpath : ∀ j, d.owner i = some j →
    Route H.G.src H.G.dst (H.root (d.row i)) (l.b (d.row i) j) (z.w i)
  onPath : ∀ j, d.owner i = some j → ∀ θ, 0 < θ → θ ≤ 1 →
    H.G.part ((z.u i).image und) (stop θ) = H.G.part ((z.u i).image und) (H.root (d.row i))

namespace Passage
variable {z} {w : ℝ} (p : z.Passage k L c i w)

include p

lemma first_test (hist : H.G.History x P c L) :
    A * z.span k L i ≤ w + d.height L i + z.first L c i + z.gap k L c i := by
  obtain ⟨_,_,_,N,hn,hN⟩ := funds.choose (p.pre.trans hist.cost_nonneg p.rest)
  have he : H.G.part N (H.loc (z.pick i)) = H.G.part N (H.root (d.row i)) := hN
  have hh := pay_distance (l:=H.rayTime k L (d.row i)) hist.cost_nonneg he
  unfold span gap
  linarith only [hn,hh]

lemma price_owner {j : D} (h : d.owner i = some j) :
    price (arcCost c) (z.u i) + price (arcCost c) (z.w i) -
      Record.net H.G L j (H.root (d.row i)) =
    z.surcharge L i + z.first L c i + z.second L c i := by
  rw [excessPrice_eq (p.Apath _ h),excessPrice_eq (p.Bpath _ h)]
  rcases l.ends (d.row i) j with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp [surcharge,first,second,due,h,Record.margin,ha,hb] <;> ring

lemma buy_owner (hist : H.G.History x P c L) {j : D} (h : d.owner i = some j) :
    ∃ S, H.connects S (triple (j,z.pick i)) ∧
      price c S ≤ w + price (arcCost c) (z.u i) + price (arcCost c) (z.w i) := by
  obtain ⟨θ,hθ,hθ',N,hn,hN⟩ := funds.choose p.pre
  let S := (N ∪ (z.u i).image und) ∪ (z.w i).image und
  have hA : (z.u i).image und ⊆ S := subset_union_right.trans subset_union_left
  have hB : (z.w i).image und ⊆ S := subset_union_right
  have hv := (l.ends (d.row i) j).reach ((p.Apath _ h).part hA) ((p.Bpath _ h).part hB)
  have hm (v) (hv' : v ∈ triple (j,z.pick i)) :
      H.holder S v = H.G.part S (H.root (d.row i)) := by
    rcases mem_insert.mp hv' with hh|hh
    · rw [hh]; exact hv.1
    rcases mem_insert.mp hh with hh|hh
    · rw [hh]; exact hv.2
    rw [mem_singleton.mp hh]
    exact (enlarge hN (subset_union_left.trans subset_union_left)).trans
      (enlarge (p.onPath j h θ hθ hθ') hA)
  refine ⟨S,fun u hu v hv => (hm _ hu).trans (hm _ hv).symm,?_⟩
  have hc := hist.cost_nonneg
  exact (price_union hc _ _).trans (add_le_add
    ((price_union hc _ _).trans (add_le_add hn (arc_price hc _))) (arc_price hc _))

lemma second_test (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) :
    2 * d.height L i ≤ w + z.surcharge L i + z.first L c i + z.second L c i + z.bid k L c i := by
  cases h : d.owner i with
  | none =>
    obtain ⟨_,_,_,N,hn,_⟩ := funds.choose p.pre
    have hh := (sum_nonneg (s:=N) (fun e _ => hist.cost_nonneg e)).trans hn
    simp [height,surcharge,first,second,due,bid,h,hh]
  | some j =>
    obtain ⟨S,hS,hprice⟩ := p.buy_owner hist h
    have hwin := p.win _ h
    rw [height,h] at hwin
    have hh := winner_offer hist hs ho hk hwin hS
    have he : z.bid k L c i = H.offer k L c (j,z.pick i) := by simp [bid,test,h]
    rw [he,height,h]
    linarith only [hh,hprice,p.price_owner h]

end Passage

/-- Eliminate winners by combining the distance and triple comparisons.
The excesses on winner prefixes are paid in the total full-walk budget. -/
theorem estimate [LinearOrder (Triple D)]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c D₀)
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
    z.dist_sum hist hp,z.bid_sum ht]

end ForestBCR.Pruning.Run.Family.Winners
end
