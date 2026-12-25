import ForestBCR.Numerics

/-!
# Finite uniform averages on a partition of a window

The midpoint of every open cell integrates affine functions exactly.
The values at cell boundaries need not have the same matching pattern.
-/

noncomputable section
namespace ForestBCR

open Finset
structure Sweep (h : ℝ) where
  n : ℕ
  cut : ℕ → ℝ
  start : cut 0 = 0
  stop : cut n = h
  strict : ∀ i < n, cut i < cut (i+1)

namespace Sweep
variable {h : ℝ} (s : Sweep h)
def left (i : ℕ) := s.cut i
def right (i : ℕ) := s.cut (i+1)
def width (i : ℕ) := s.right i - s.left i
def u (i : ℕ) := (s.right i + s.left i) / 2

theorem lengths : ∑ i ∈ range s.n, s.width i = h := by
  rw [show (∑ i ∈ range s.n, s.width i) = s.cut s.n - s.cut 0 from sum_range_sub s.cut s.n,
    s.start,s.stop,sub_zero]

theorem moment : ∑ i ∈ range s.n, s.width i * s.u i = h^2 / 2 := by
  calc
    _ = ∑ i ∈ range s.n, (s.cut (i+1)^2 - s.cut i^2) * (1/2) := by
      refine sum_congr rfl fun i _ => ?_
      unfold width u right left
      ring
    _ = _ := by
      rw [← sum_mul, sum_range_sub (fun i => s.cut i ^ 2), s.start,s.stop]
      ring

theorem ordered {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.n) : s.cut i ≤ s.cut j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (s.strict _ hj).le

theorem inside {i : ℕ} (hi : i ∈ range s.n) : 0 < s.u i ∧ s.u i < h := by
  have hh := mem_range.mp hi
  have h₀ := s.ordered (Nat.zero_le i) hh.le
  have h₁ := s.ordered (show i+1 ≤ s.n from hh) le_rfl
  rw [s.start] at h₀
  rw [s.stop] at h₁
  unfold u right left
  constructor <;> linarith only [s.strict i hh,h₀,h₁]

theorem average {α β C R : ℝ} (hh : 0 < h) (loss : ℕ → ℝ)
    (ht : ∀ i ∈ range s.n, α + β * s.u i ≤ C + loss i)
    (hl : ∑ i ∈ range s.n, s.width i * loss i ≤ R) :
    α + β * (h/2) ≤ C + R/h := by
  have hs := sum_le_sum (s:=range s.n) fun i hi =>
    mul_le_mul_of_nonneg_left (ht i hi) (sub_nonneg.mpr (s.strict i (mem_range.mp hi)).le)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hs
  have ha : ∑ i ∈ range s.n, (s.cut (i+1) - s.cut i) * (β * s.u i) = β * (h^2/2) := by
    rw [← s.moment,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∑ i ∈ range s.n, s.width i)*α + _ ≤
    (∑ i ∈ range s.n, s.width i)*C + (∑ i ∈ range s.n, s.width i * loss i) at hs
  rw [s.lengths,ha] at hs
  rw [← sub_le_iff_le_add',le_div_iff₀ hh]
  linarith only [hs,hl]
end Sweep
end ForestBCR
end
