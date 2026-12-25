import ForestBCR.Reduction
import ForestBCR.WidthEstimate
import ForestBCR.PruningExterior
import ForestBCR.RayTree

/-!
# Combining the structural estimates

This intermediate reduction isolates the duration inequality. Endgame.lean
proves that inequality. Gap.lean closes the argument for arbitrary inputs.
-/
noncomputable section
namespace ForestBCR
open Network Pruning Finset Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] {G : Network V E D} {root : R → V} {x : Point E D R}
    {L : List (Phase V E)} {c : E → ℝ}

namespace Pruning.Run
variable [LinearOrder D] {H : Run V E D R} {k : Finset E → Finset V → D} {t : ℝ}

def rayTotal (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (S : Finset (D × Bool)) :=
  ∑ r, ∑ u ∈ S, H.mass r u * H.rayTime k L r u

def DurationBound (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (t : ℝ) (S : Finset (D × Bool)) : Prop :=
  let s := H.G.stats H.root H.x c L
  let d := H.thirdTotal L
  let w := H.widthTotal k L
  χ * H.rayTotal k L S ≤ t / α + 2 * (1 + μ) * (d + s.F) +
    (2 * (Params.g : ℝ) + 2 + Q) * s.excess + (4 * lam + 2 * Kstar * μ / lam ^ (Params.g - 1)) * w +
    Kstar * (s.F + t / (2 - A)) + 4 * (s.excess + A * lam * w) +
    (2 * d + 2 * s.F + 2 * s.excess + 6 * t)

theorem estimates_of_duration [Nonempty D] (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hn : 0 ≤ t) (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t)
    (hr : ∀ S, H.Packed k L c S → (∑ u ∈ Sᶜ, H.lifetime k L u) ≤ t / (2-A) →
      H.DurationBound k L c t S) :
    FourEstimates (H.G.stats H.root H.x c L) (H.thirdTotal L) (H.widthTotal k L)
      (H.exteriorTotal k L) t := by
  obtain ⟨S,hS,hL⟩ := deletion hist hs ho hk ht
  refine ⟨root_estimate hist hs ho ht,width_of_purchases hist hs ho hk hn ht,
    Ext.exterior hist hs ho hk ht,H.rayTotal k L S,hr S hS hL,?_⟩
  apply (remaining hist hs hk S).trans
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hL) le_rfl) le_rfl) le_rfl
end Pruning.Run

def RayObligation (hv : G.Valid root x) (c : E → ℝ) : Prop :=
  ∀ L, ∀ hist : G.History x.total ∅ c L,
    letI := G.priority L
    let H := Run.mkRun hist hv
    ∀ k : Finset E → Finset V → D, (∀ j, H.Primary j (k (H.edges j))) →
    ∀ t : ℝ, 0 ≤ t → (∀ F, 2 * G.savedRank F L - price c F ≤ t) →
    ∀ S, H.Packed k L c S → (∑ u ∈ Sᶜ, H.lifetime k L u) ≤ t / (2-A) →
      H.DurationBound k L c t S

theorem sharp_of_ray_bound (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e)
    (missing : RayObligation hv c) : Achieves G x c (2 - 1/114847) := by
  apply gap_of_structural hv hc
  intro L hist
  let _ := G.priority L
  intro k hk t hn ht
  rcases isEmpty_or_nonempty D with he|h
  · exact (isEmptyElim (k ∅ ∅))
  exact Run.estimates_of_duration (H:=Run.mkRun hist hv) hist (Run.sync_mkRun hist hv)
    hist.ordered hk hn ht (missing L hist k hk t hn ht)

theorem gap_of_ray_bound (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e)
    (missing : RayObligation hv c) : Achieves G x c (2 - 1/115000) := by
  obtain ⟨F,hf,hg,hc'⟩ := sharp_of_ray_bound hv hc missing
  exact ⟨F,hf,hg,by linarith [hv.budget_nonneg hc]⟩
end ForestBCR
