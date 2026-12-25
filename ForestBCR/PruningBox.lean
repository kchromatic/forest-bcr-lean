import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite box form of Farkas' alternative. Minimize squared positive
violations, then move toward a point selected using their multipliers.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset

private lemma improve (a d t : ℝ) :
    max (a - t*d) 0 ^ 2 ≤ max a 0 ^ 2 - 2*t*(max a 0*d) + t^2*d^2 := by
  calc
    _ ≤ (max a 0 - t*d)^2 := by
      rcases le_total (a-t*d) 0 with h|h
      · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left h]
        exact pow_le_pow_left₀ h (by linarith [le_max_left a 0]) _
    _ = _ := by ring

/-- Box constraints and finitely many linear lower bounds have a common
solution when each nonnegative aggregation has a solution in the box. -/
theorem box_feasible {E I : Type*} [Fintype E] [Fintype I] (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (C : I → E → ℝ) (b : I → ℝ)
    (H : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → ∃ w ∈ Set.Icc (0 : E → ℝ) x,
      ∑ i, y i * b i ≤ ∑ i, y i * ∑ e, C i e * w e) :
    ∃ z ∈ Set.Icc (0 : E → ℝ) x, ∀ i, b i ≤ ∑ e, C i e * z e := by
  let L (w : E → ℝ) (i : I) := ∑ e, C i e * w e
  let Φ (w : E → ℝ) := ∑ i, max (b i - L w i) 0 ^ 2
  have hc : Continuous Φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_const.sub (continuous_finsetSum _ fun e _ =>
        continuous_const.mul (continuous_apply e))).max continuous_const).pow 2
  obtain ⟨z, hz, hm⟩ := (isCompact_Icc (a := (0 : E → ℝ)) (b := x)).exists_isMinOn
    ⟨0, le_rfl, hx⟩ hc.continuousOn
  refine ⟨z, hz, ?_⟩
  intro i
  by_contra! h
  let y (j : I) := max (b j - L z j) 0
  have hy (j : I) : 0 ≤ y j := le_max_right _ _
  have hp : 0 < Φ z := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _,
    pow_pos (lt_max_of_lt_left (sub_pos.mpr h)) 2⟩
  obtain ⟨w, hw, hagg⟩ := H y hy
  let d (j : I) := L w j - L z j
  have hdes : Φ z ≤ ∑ j, y j * d j := by
    change (∑ j, y j * b j) ≤ ∑ j, y j * L w j at hagg
    change (∑ j, y j ^ 2) ≤ ∑ j, y j * (L w j - L z j)
    calc
      _ = ∑ j, y j * (b j - L z j) := by
        apply sum_congr rfl
        intro j _
        unfold y
        rcases le_total (b j - L z j) 0 with hj|hj
        · rw [max_eq_right hj, zero_mul, zero_pow (by decide : 2 ≠ 0)]
        · rw [max_eq_left hj, sq]
      _ ≤ _ := by simp only [mul_sub, sum_sub_distrib]; linarith
  let M := ∑ j, d j ^ 2
  have hM : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  let t := min 1 (Φ z / (M + 1))
  have ht : 0 < t := lt_min one_pos (div_pos hp (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htM : t * M < Φ z := by
    have := (le_div_iff₀ (by linarith : 0 < M + 1)).mp (min_le_right (1:ℝ) (Φ z / (M+1)))
    change t * (M+1) ≤ Φ z at this
    linarith
  let u := fun e => (1-t) * z e + t * w e
  have hu : u ∈ Set.Icc (0 : E → ℝ) x := by
    constructor
    · exact fun e => add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hz.1 e))
        (mul_nonneg ht.le (hw.1 e))
    · intro e
      calc
        _ ≤ (1-t)*x e + t*x e :=
          add_le_add (mul_le_mul_of_nonneg_left (hz.2 e) (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left (hw.2 e) ht.le)
        _ = _ := by ring
  have hlin (j : I) : b j - L u j = b j - L z j - t*d j := by
    unfold d L u
    simp only [mul_add, sum_add_distrib, mul_left_comm (C j _) (1-t),
      mul_left_comm (C j _) t, ← mul_sum]
    ring
  have hstep : Φ u ≤ Φ z - 2*t*(∑ j, y j*d j) + t^2*M := by
    unfold Φ M
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [hlin j]
    exact improve _ _ _
  have hmin : Φ z ≤ Φ u := hm hu
  linarith only [hstep, hmin, mul_le_mul_of_nonneg_left hdes ht.le,
    mul_lt_mul_of_pos_left htM ht, mul_pos ht hp]

end ForestBCR.Pruning
