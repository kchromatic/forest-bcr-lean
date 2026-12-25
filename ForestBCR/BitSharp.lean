import ForestBCR.SixTrials

/-!
# Keeping the unrounded constant in the seven-trial machine

The passage from the explicit plans to the binary machine changes only
the encoding. Thus the sharper coefficient proved for the plan comparison
applies without any change in the choice of purchases.
-/
namespace ForestBCR.Poly
open Network Deletion

theorem seven_sharp {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)}
    {c : Fin m → ℚ} {p : RatPoint m d n} {T : Tests} {R : RayBuilder}
    (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) (h : RaysFor T R G c p hp) :
    let F := edges m (seven Flow.builder T R (request G c p))
    G.feasible F ∧ G.forest F ∧
    price (realWeights c) F ≤ (2 - (1:ℝ)/114847) * budget (realWeights c) p.real.total := by
  have ht := path_ray_tasks hc hp (flow_paths G c p hp) h
  have hs := tasks_suffice hc hp ht
  have hl := later_suffices hc hp hs
  have hr := plans_remain hc hp hl
  have ho := remaining_suffices hc hp hr
  rw [seven, roundWith, binaryRound, Function.comp_apply, unpack_eq]
  exact execute_correct hc hp ho

end ForestBCR.Poly
