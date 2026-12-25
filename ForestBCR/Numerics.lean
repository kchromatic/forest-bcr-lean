import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forest-BCR: numerical implication of the structural estimates

All quantities here are real. Terminating decimals in the paper are exact
fractions. The section on discounts checks the entire continuous family of
local inequalities. The input to the final aggregation is a ledger of
the bounds stated in the paper at the end of the individual graph arguments.
In particular its width estimate contains the actual logarithm.

No table entry is supplied as a hypothesis. The six column bounds below use
the original estimates before rounding any coefficient in a preceding column.
-/

noncomputable section

namespace ForestBCR

namespace Params

def σ : ℝ := 2 / 5
def C : ℝ := 4 / (1 - σ)
def bp : ℝ := 1 / C
def δ : ℝ := bp / 2
def p : ℝ := 1 / 12
def q : ℝ := p * (1 - p) * (1 - p / 2)
def h : ℝ := 1 / 55
def hG : ℝ := 1 / 4
def A : ℝ := 1985 / 1000
def lam : ℝ := 7 / 5
def μ : ℝ := lam / (lam - 1)
def g : ℕ := 25
def α : ℝ := 1 / 1000
def ε : ℝ := 188 / 1000
def b : ℝ := 306 / 1000
def y : ℝ := 19 / 100
def B' : ℝ := 13 / 10
def a : ℝ := 1 + ε
def β : ℝ := a + b
def n : ℕ := 10
def Kstar : ℝ := (n + 3 : ℝ) / ε
def R₀ : ℝ := 2 / (n * (A - 1 - b))
def Ω : ℝ := ε + β / A
def cstar : ℝ := 1 - ε / 2 - R₀ * Ω
def U : ℝ := cstar + B'
def Λ : ℝ := U / b
def χ : ℝ := cstar - 5 * α - y

def k : ℝ := Kstar / Λ
def ζ : ℝ := y / (a * Λ)
def cap : ℝ := ε + b / 2
def endpoint (t : ℝ) : ℝ := ζ * (A - β + t) / ((2 + ζ) * (β - t) + k * t)
def pF : ℝ := min (endpoint 0) (endpoint cap)
def pT : ℝ := (A - B') * (B' - 1) / (B' * (B' + 2))
def dstar : ℝ := (U - y) / (Λ * (1 + ζ))
def Q : ℝ := Λ * (1 + ζ) / pF + Kstar / pT

theorem growth_parameters :
    0 < σ ∧ σ < 1 ∧ 0 < bp ∧ bp < 1 ∧ 2 * δ = bp ∧ bp ≤ σ ∧
    C * bp = 1 ∧ 2 / δ = 4 * C ∧ (1 + 1 / σ) / 2 = 7 / 4 := by
  norm_num [σ, C, bp, δ]

theorem selection_parameters :
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < p ∧ 0 < h ∧ h ≤ 1 ∧
    0 < α ∧ α ≤ 1 / 2 ∧ 0 < hG ∧ hG ≤ 1 / 3 ∧
    0 < 2 * A - 3 - 3 * hG ∧ 0 < 2 * A - 3 - 3 * hG / 2 := by
  norm_num [q, p, h, α, hG, A]

theorem packing_parameters :
    1 < lam ∧ 1 ≤ g ∧ 1 < a ∧ a < β ∧ β < A ∧ A < 2 ∧ 1 < B' ∧ B' < A ∧
    ε < A - 1 - b ∧ 4 * A = 5 * a + 2 ∧ 2 * (1 + μ) = 9 ∧
    2 * (g : ℝ) + 2 = 52 ∧ lam + 2 * μ = 42 / 5 := by
  norm_num [μ, lam, g, a, ε, β, b, A, B']

theorem Kstar_eq : Kstar = 3250 / 47 := by norm_num [Kstar, n, ε]
theorem R₀_eq : R₀ = 200 / 679 := by norm_num [R₀, n, A, b]
theorem cstar_eq : cstar = 12109777 / 19254500 := by
  norm_num [cstar, R₀_eq, Ω, β, b, a, ε, A]
theorem Λ_eq : Λ = 12380209 / 1963959 := by norm_num [Λ, U, cstar_eq, B', b]
theorem χ_eq : χ = 16710299 / 38509000 := by norm_num [χ, cstar_eq, α, y]
theorem ζ_eq : ζ = 62192035 / 2451281382 := by norm_num [ζ, a, ε, Λ_eq, y]
theorem k_eq : k = 6382866750 / 581869823 := by norm_num [k, Kstar_eq, Λ_eq]
theorem pT_eq : pT = 137 / 2860 := by norm_num [pT, A, B']
theorem pF_eq : pF = 2431957336640 / 700003424539109 := by
  unfold pF
  rw [min_eq_right]
  · norm_num [endpoint, cap, k_eq, ζ_eq, β, a, ε, b, A]
  · norm_num [endpoint, cap, k_eq, ζ_eq, β, a, ε, b, A]
theorem Q_eq : Q = 32928509169392271906066697 / 9966226984418226107520 := by
  norm_num [Q, Λ_eq, ζ_eq, pF_eq, Kstar_eq, pT_eq]

theorem charge_parameters :
    6 + R₀ < Λ ∧ 2 / ε ≤ Kstar ∧ 0 < y ∧ y < U ∧ 0 < cap ∧ cap < β ∧
    0 < ζ ∧ 0 < k ∧ 0 < dstar ∧ dstar < b ∧ Λ * b = U ∧
    ζ * a + (1 + ζ) * dstar = b := by
  norm_num [R₀_eq, Λ_eq, Kstar_eq, cap, β, a, ε, b, ζ_eq, k_eq, dstar, y, U, cstar_eq, B']

theorem net_parameters :
    43393 / 100000 < χ ∧ χ < 43394 / 100000 ∧ 0 < pT ∧ pT < 1 ∧
    0 < pF ∧ pF < 1 ∧ 3304 < Q ∧ Q < 3305 := by
  norm_num [χ_eq, Q_eq, pF_eq, pT_eq]


/-- The partial-walk substitution satisfies the local shortcut test with equality. -/
theorem partial_local :
    pT * ((1 + (B' - 1)) * (2 * B' + 1) - (B' - 1) * A) =
      (1 - pT) * (B' - 1) * (A - B') := by
  norm_num [pT_eq, B', A]

/-- Both affine pieces of the clipped full-walk inequality. In fact no
upper bound on the nonnegative offset is needed here. -/
theorem full_discount (t : ℝ) :
    pF * ((2 + ζ) * (β - t) + k * min t cap) ≤ ζ * (A - β + t) := by
  rcases le_total t cap with htc | hct
  · rw [min_eq_left htc]
    norm_num [pF_eq, ζ_eq, k_eq, β, a, b, ε, A, cap] at htc ⊢
    linarith only [htc]
  · rw [min_eq_right hct]
    norm_num [pF_eq, ζ_eq, k_eq, β, a, b, ε, A, cap] at hct ⊢
    linarith only [hct]

/-- Returning to the original local test with distance β-t, excess 2(β-t)
and missed length at most min(t,cap). -/
theorem full_local (t : ℝ) :
    pF * ((1 + ζ) * (2 * (β - t)) + k * min t cap - ζ * A) ≤
      (1 - pF) * ζ * (A - (β - t)) := by
  linarith only [full_discount t]

/-- Taylor lower bound to degree eleven, as used for the width estimate. -/
theorem log_five : Real.log 5 < 161 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

end Params

open Params


/-- Scalar data at the interface of the graph arguments and Section 3.

The free scalars B, loc, pair are the LP cost and the two candidate costs.
Each of the last six fields is a separate estimate. They have common inputs
from the *same* run of growth. No independent choice of budgets for these
estimates is valid. -/
structure Ledger (B loc pair : ℝ) where
  t : ℝ
  F : ℝ
  W : ℝ
  Dn : ℝ
  L₀ : ℝ
  K : ℝ
  J : ℝ
  M : ℝ
  D : ℝ
  P : ℝ
  G : ℝ
  T : ℝ
  Z : ℝ
  t_nonneg : 0 ≤ t
  F_nonneg : 0 ≤ F
  W_nonneg : 0 ≤ W
  Dn_nonneg : 0 ≤ Dn
  L₀_nonneg : 0 ≤ L₀
  K_nonneg : 0 ≤ K
  /-- Saving against twice the input cost. -/
  budget : 2 * B - loc = t + 2 * F + 2 * W + 2 * Dn + 2 * L₀
  /-- Cost on the collapsed portions of the edges. -/
  slack : J = K + Dn + L₀
  growth : K ≤ Dn / σ
  /-- Integrated excess over the two copies of the running maximum. -/
  load : Z = B - J - M
  /-- Common suffixes (Section 4). -/
  root : (1 - h / 2) * D ≤ t / q + F / h + 2 * (1 + p / q) * (F + (2 * W + J))
  /-- Third endpoint (Section 5). -/
  width : (1 - h / 2) * P ≤
    5 * Real.log 5 / 3 * (3 / 2 * t + 5 * (2 * W + J) + F / h) + 3 * (F + D)
  /-- Exterior services (Section 6). -/
  exterior : (2 * A - 3 - 3 * hG / 2) * (G - t / (2 - A)) ≤
    t / q + p / q * (2 * D + 2 * F + 2 * (2 * W + J)) +
      3 * (2 * W + J) + 2 * (A + 1) * P + (F + 2 * P) / hG
  /-- Total ray duration (Section 9). -/
  duration : χ * T ≤
    t / α + 2 * (1 + μ) * (D + F) + (2 * (g : ℝ) + 2 + Q) * (2 * W + J) +
    (4 * lam + 2 * Kstar * μ / lam ^ (g - 1)) * P + Kstar * (F + t / (2 - A)) +
    4 * (2 * W + J + A * lam * P) + (2 * D + 2 * F + 2 * (2 * W + J) + 6 * t)
  /-- Remaining load (Section 7). -/
  rays : Z ≤ T + t / (2 - A) + (lam + 2 * μ) * P + F + W
  /-- Isolated pairs (Section 10). -/
  completion : pair ≤ B - J - (F + W) +
    C * (2 * D + 3 * F + 2 * (2 * W + J) + Z + 5 / 2 * P + G +
      (4 * C + 10) * (F + W) + 2 * J)

namespace Ledger

variable {B loc pair : ℝ} (w : Ledger B loc pair)

theorem J_nonneg : 0 ≤ w.J := by
  rw [w.slack]
  exact add_nonneg (add_nonneg w.K_nonneg w.Dn_nonneg) w.L₀_nonneg

theorem J_bound : w.J ≤ 7 / 2 * w.Dn + w.L₀ := by
  have hg := w.growth
  norm_num [σ, div_eq_mul_inv] at hg
  linarith only [hg, w.slack]

theorem width_rat : (1 - h / 2) * w.P ≤
    161 / 60 * (3 / 2 * w.t + 5 * (2 * w.W + w.J) + w.F / h) + 3 * (w.F + w.D) := by
  refine w.width.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _)
  · linarith only [log_five]
  · norm_num [h, div_eq_mul_inv]
    linarith only [w.t_nonneg, w.W_nonneg, w.J_nonneg, w.F_nonneg]

/-- Column of the table evaluated against the five nonnegative budget terms. -/
def column (x₀ xF xW xD xL : ℝ) : ℝ :=
  x₀ * w.t + xF * (2 * w.F) + xW * (2 * w.W) + xD * (2 * w.Dn) + xL * (2 * w.L₀)

set_option maxHeartbeats 3000000 in
/-- Each column is proved directly from the *unrounded* triangular system.
This also checks the use of the bound on J in the last expression, where
one of its occurrences is subtracted. -/
theorem table :
    w.D ≤ w.column 14 30 5 8 3 ∧
    w.P ≤ w.column 46 167 27 47 14 ∧
    w.G ≤ w.column 1218 4030 651 1138 326 ∧
    w.T ≤ w.column 15072 7324 8892 15560 4446 ∧
    w.Z ≤ w.column 15523 8724 9116 15951 4558 ∧
    pair - B ≤ w.column 112551 88326 65739 114846 32814 := by
  have dr := w.root
  have pr := w.width_rat
  have gr := w.exterior
  have tr := w.duration
  have zr := w.rays
  have cr := w.completion
  have jr := w.J_bound
  have t₀ := w.t_nonneg
  have f₀ := w.F_nonneg
  have w₀ := w.W_nonneg
  have d₀ := w.Dn_nonneg
  have l₀ := w.L₀_nonneg
  norm_num [q, p, h, hG, A, α, μ, lam, g, Q_eq, Kstar_eq, χ_eq, C, σ,
    div_eq_mul_inv] at dr pr gr tr zr cr
  unfold column
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith


/-- Stability and completion, expressed against the original benchmark. -/
theorem stability :
    w.Z ≤ 15951 * (2 * B - loc) ∧ B - w.M ≤ 15953 * (2 * B - loc) ∧
    pair ≤ B + 114846 * (2 * B - loc) := by
  obtain ⟨_, _, _, _, hz, hc⟩ := w.table
  unfold column at hz hc
  have ht := w.t_nonneg
  have hf := w.F_nonneg
  have hw := w.W_nonneg
  have hd := w.Dn_nonneg
  have hl := w.L₀_nonneg
  have hb := w.budget
  have hm := w.load
  have hj := w.J_bound
  exact ⟨by linarith, by linarith, by linarith⟩

include w

/-- Selection by cost, written without dividing by the saving. This includes
the case of zero saving and requires no strict positivity hypothesis. -/
theorem sharp : min loc pair ≤ (2 - (1:ℝ) / 114847) * B := by
  linarith only [w.stability.2.2, min_le_left loc pair, min_le_right loc pair]

/-- The factor in the abstract. -/
theorem rounding (hB : 0 ≤ B) : min loc pair ≤ (2 - (1:ℝ) / 115000) * B := by
  linarith only [w.sharp, hB]

end Ledger

end ForestBCR

end

