import ForestBCR.SpineProfit

/-!
# Duration from a finite walk catalog and the two measured scores
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Sheet
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (D × Bool)}

namespace Children
variable {b : Children w I}


namespace Marks
variable (m : b.Marks) (a : s.Owners l h)
open Poly.Deletion.Spine
def subdivision_tested {E₁ E₂ : Type} [Fintype J] [Fintype E₁] [Fintype E₂]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hr : Family.Restored H k L S v)
    {X : Finset (Finset E)} (hp : Poly.Deletion.Spine.Good H k L c S X)
    (first : Restoration.Account J T E₁ pT v.mass (fun i => (v.v i).wT))
    (second : Restoration.Account J T E₂ pF v.mass (fun i => (v.v i).wF))
    (hfirst : ∑ e, first.c e ≤ (H.G.stats H.root H.x c L).excess)
    (hsecond : ∑ e, second.c e ≤ (H.G.stats H.root H.x c L).excess)
    (p : H.WindowWalks k L c S (b.chart a)) (z : ListedWalks p X) (he : p.excess = surplus v)
    {d : Ray.Axis} (hd : m.fits d) :
    H.Subdivision k L c S v (d.windows (m.loss a)) I T (Ray.Chart.Cell C (E ⊕ E) I T) E₁ E₂ where
  starts := hr
  partials := first
  branches := second
  first := hfirst
  second := hsecond
  unmatched := z.layout hp
  Ic := m.Ic
  Ip := m.Ip
  c_nn := m.c_nn
  disjoint := m.lost_le
  terms := by
    simp only [Overlap.Layout.fullTerm,ListedWalks.layout,chart,b.term,he,
      Ray.Tokens.fullLength,Ray.Tokens.excess,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun t _ => by unfold full surplus;split <;> ring
  port := m.vacant a hist hs hk hr
  offsets := m.offsets a hd

end Marks
end Children

end ForestBCR.Pruning.Run.Sheet

namespace ForestBCR
open Network Finset ForestBCR.Window Routing Params Segments Restoration
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]


open Poly.Deletion
namespace Pruning.Run
variable {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {t₀ : ℝ}
    {I M E₀ E₁ E₂ : Type} [LinearOrder I] [Fintype J] [Fintype M] [Fintype E₀]
    [Fintype E₁] [Fintype E₂]


variable {off : Ray.Windows}
theorem duration_tested [LinearOrder (Triple D)]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : DistanceTests H k L c D₀)
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀)
    (hdel : ∑ u ∈ D₀ᶜ, H.lifetime k L u ≤ t₀ / (2-A))
    (b : H.Subdivision k L c D₀ v off I M E₀ E₁ E₂)
    (p : d.Pieces l k L c D₀ v (off.chosen v.fullLength))
    (hq : d.prediction k L p.bill ≤ t₀)
    (hfailed : p.failures = off.loss (off.optimum v.fullLength)) :
    H.DurationBound k L c t₀ D₀ := by
  have hw := p.winner_bound_tested hist hs ho hk hp ht
    (off.chosen_le _)
  have hc := restoration v.v v.mass v.nn b.partials b.branches b.first b.second
  have hh : ε * (off.integral / ε) = b.unmatched.total + b.Ic := by
    rw [mul_div_cancel₀ _ (by norm_num [ε] : ε ≠ 0),b.offsets]
  have hf := b.unmatched.failures b.port hh
  rw [b.terms] at hf
  have ht' := p.profit_prediction hist hs ho hk hq
  rw [hfailed] at ht'
  unfold DurationBound rayTotal
  rw [Family.retained_total hist b.starts]
  exact Ray.aggregate p.excess_nonneg b.c_nn b.disjoint v.duration_split v.charge_eq.symm hc
    (p.z.charged hist ho)
    (add_le_add (add_le_add (add_le_add le_rfl hdel) le_rfl) le_rfl)
    hf (off.average v.full_nn) hw ht' le_rfl

end Pruning.Run
end ForestBCR
end


