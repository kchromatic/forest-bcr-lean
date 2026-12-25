import ForestBCR.RayProfit
import ForestBCR.Main

/-!
# The duration conclusion from restored walks and contact data

The surviving labels, directed prices, path tags and times in this
statement refer to the original LP point and growth history. The grouped
walks are only needed at the minimizing endpoint. The remaining geometric
inputs are the two directed segment accounts and the subdivision of the
offers, including misses and unused port capacity.
-/

noncomputable section
namespace ForestBCR
open Network Finset Window Routing Params Segments Restoration
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]

namespace Ray.Windows
variable (d : Windows)
lemma cut_le {n : ℕ} (h : n ≤ d.n) : d.cut n ≤ ε := by
  rw [← d.stop]
  suffices ∀ m ≤ d.n, n ≤ m → d.cut n ≤ d.cut m from this _ le_rfl h
  intro m hm hn
  induction hn with
  | refl => exact le_rfl
  | step h ih => exact (ih (Nat.le_of_succ_le hm)).trans (d.ordered _ hm)

def chosen (T : ℝ) := d.cut (d.optimum T)
lemma chosen_le (T : ℝ) : d.chosen T ≤ ε := d.cut_le (Nat.le_of_lt (mem_range.mp
  ((range d.n).exists_min_image (d.objective T) d.nonempty).choose_spec.1))
end Ray.Windows

namespace Pruning.Run
variable {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {t₀ : ℝ}
    {I M E₀ E₁ E₂ : Type} [LinearOrder I] [Fintype J] [Fintype M] [Fintype E₀]
    [Fintype E₁] [Fintype E₂]

/-- These fields use the two kinds of prefixes of Section 8, the
unoccupied cells of Section 9, and the same common offset partition. -/
structure Subdivision (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (D₀ : Finset (D × Bool))
    (v : Ray.Tokens J T) (off : Ray.Windows)
    (I M E₀ E₁ E₂ : Type) [LinearOrder I] [Fintype M] [Fintype E₀]
    [Fintype E₁] [Fintype E₂] where
  starts : Family.Restored H k L D₀ v
  partials : Account J T E₁ pT v.mass (fun i => (v.v i).wT)
  branches : Account J T E₂ pF v.mass (fun i => (v.v i).wF)
  first : ∑ e, partials.c e ≤ (H.G.stats H.root H.x c L).excess
  second : ∑ e, branches.c e ≤ (H.G.stats H.root H.x c L).excess
  unmatched : Overlap.Layout I M E₀
  Ic : ℝ
  Ip : ℝ
  c_nn : 0 ≤ Ic
  disjoint : Ip + Ic ≤ v.missed
  terms : unmatched.fullTerm = Ω * v.fullLength + v.excess
  port : ∑ e, unmatched.vol e ≤ (H.G.stats H.root H.x c L).F +
    2*μ*H.widthTotal k L/lam^(Params.g-1) +
    (∑ u ∈ D₀ᶜ, H.lifetime k L u) + v.uncovered + Ip
  offsets : off.integral = unmatched.total + Ic

variable {off : Ray.Windows}

theorem duration_of_subdivision
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c D₀)
    (ht : ∀ S, 2 * H.G.savedRank S L - price c S ≤ t₀)
    (hdel : ∑ u ∈ D₀ᶜ, H.lifetime k L u ≤ t₀ / (2-A))
    (b : H.Subdivision k L c D₀ v off I M E₀ E₁ E₂)
    (p : d.Pieces l k L c D₀ v (off.chosen v.fullLength))
    (hfailed : p.failures = off.loss (off.optimum v.fullLength)) :
    H.DurationBound k L c t₀ D₀ := by
  let := tripleOrder D
  have hw := p.winner_bound hist hs ho hk hp ((triple_gain hist hs hk).trans (ht _))
    (off.chosen_le _)
  have hc := restoration v.v v.mass v.nn b.partials b.branches b.first b.second
  have hh : ε * (off.integral / ε) = b.unmatched.total + b.Ic := by
    rw [mul_div_cancel₀ _ (by norm_num [ε] : ε ≠ 0),b.offsets]
  have hf := b.unmatched.failures b.port hh
  rw [b.terms] at hf
  have ht' := p.profit hist hs ho hk ht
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
