import ForestBCR.Endgame
import ForestBCR.Main

/-!
# Forest-BCR has integrality gap at most 2 − 1/115000

The proof applies to an arbitrary feasible point over the reals. The
finite searches in this proof are for existence. Machine results are
kept separate from this bound.
-/
noncomputable section
namespace ForestBCR
open Network Pruning Finset Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] {G : Network V E D} {root : R → V} {x : Point E D R}
    {c : E → ℝ}

theorem rays (hv : G.Valid root x) (c : E → ℝ) : RayObligation hv c := by
  intro L hist
  let _ := G.priority L
  intro H k hk t hn ht S hp hd
  exact Run.duration_bound (H:=Run.mkRun hist hv) hist (Run.sync_mkRun hist hv)
    hist.ordered hk hp ht hd

theorem Network.Valid.sharp (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e) :
    Achieves G x c (2 - (1:ℝ)/114847) := sharp_of_ray_bound hv hc (rays hv c)

theorem Network.Valid.gap (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e) :
    ∃ F, G.feasible F ∧ G.forest F ∧
      price c F ≤ (2 - (1:ℝ)/115000) * budget c x.total :=
  gap_of_ray_bound hv hc (rays hv c)

/-- The existence statement of Theorem 1 with all vertices as possible
roots, expressed using paths and the cost of the directed capacity array. -/
theorem forest_bcr {x : Point E D V} (hv : G.Valid id x) (hc : ∀ e, 0 ≤ c e) :
    ∃ F : Finset E, (∀ i, G.Path F (G.first i) (G.second i)) ∧ G.forest F ∧
      (∑ e ∈ F, c e) ≤ (2 - (1:ℝ)/115000) * ∑ r, ∑ e, c e * (x.fwd r e + x.rev r e) := by
  obtain ⟨F,hF,hg,hp⟩ := hv.gap hc
  refine ⟨F,feasible_iff.mp hF,hg,?_⟩
  rw [sum_comm (f:=fun r e => c e * (x.fwd r e + x.rev r e))]
  simpa only [price, budget, Point.total, mul_sum] using hp

end ForestBCR
