import ForestBCR.RangeWitness
import ForestBCR.BitSharp

/-!
# Deterministic polynomial-time Forest-BCR rounding

One fixed machine takes a binary encoding of the graph, pairs, costs
and fractional point. The time bound applies to the whole encoded input
domain. Only the approximation claim uses feasibility and nonnegativity.
-/

namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset
open Deletion.Spine RangeTrial

/-- All producers, including the two path lists, the deletion tests and
the offset search, are fixed here. -/
def roundForest : Request → Mask :=
  seven Flow.builder (tests catalog) (trialWith realized menu)

theorem roundForest_time : BitTime roundForest binaryRequest := by
  have hm : FastMenu menu := menu_time (fst _ _) (snd _ _)
  exact (conditional_rays _ _ (tests_time catalog_time) (fast hm)).1

/-- The factor before rounding the numerical constant in the paper. -/
theorem roundForest_sharp {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d))
    (c : Fin m → ℚ) (p : RatPoint m d n) (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let F := edges m (roundForest (request G c p))
    G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/114847) * budget (realWeights c) p.real.total :=
  seven_sharp hc hp (RangeTrial.rays hc hp (covered hc hp))

/-- Theorem 1, rational inputs. The output of a single deterministic
binary polynomial-time machine has the claimed bound for every valid
point, with no limitation on the number of demands or terminals. -/
theorem forest_bcr_polynomial :
    BitTime roundForest binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → G.Valid id p.real →
      let F := edges m (roundForest (request G c p))
      (∀ i, G.Path F (G.first i) (G.second i)) ∧ G.forest F ∧
      (∑ e ∈ F, realWeights c e) ≤ (2 - (1:ℝ)/115000) *
        ∑ r, ∑ e, realWeights c e * (p.real.fwd r e + p.real.rev r e) := by
  refine ⟨roundForest_time,?_⟩
  intro n m d G c p hc hp
  obtain ⟨hf,ha,hb⟩ := roundForest_sharp G c p hc hp
  refine ⟨feasible_iff.mp hf,ha,?_⟩
  have hn := hp.budget_nonneg (c:=realWeights c) (fun e => Rat.cast_nonneg.mpr (hc e))
  have hu := hb.trans (mul_le_mul_of_nonneg_right
    (show (2 - (1:ℝ)/114847) ≤ 2 - 1/115000 by norm_num) hn)
  rw [sum_comm (f:=fun r e => realWeights c e * (p.real.fwd r e + p.real.rev r e))]
  simpa only [price,budget,Point.total,mul_sum] using hu

end ForestBCR.Poly
