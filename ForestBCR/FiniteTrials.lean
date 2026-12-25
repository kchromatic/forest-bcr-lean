import ForestBCR.SixTrials
import ForestBCR.SpineTasks

/-! # Finite data for a single-table version of the binary rounding theorem -/
namespace ForestBCR.Poly
open Network Deletion.Spine

theorem finite_trials (Q : Catalog) (W : GroupTrial.Builder)
    (hQ : Efficient Q) (hW : GroupTrial.Fast W) :
    BitTime (Deletion.Spine.round Flow.builder Q W) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      Provided Q W G c p hp →
      let F := edges m (Deletion.Spine.round Flow.builder Q W (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨hu,hv⟩ := Deletion.Spine.conditional Flow.builder Q W Flow.builder_time hQ hW
  exact ⟨hu,fun G c p hc hp => hv G c p hc hp (flow_paths G c p hp)⟩

end ForestBCR.Poly
