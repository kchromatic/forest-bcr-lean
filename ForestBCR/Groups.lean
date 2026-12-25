import ForestBCR.Centers

/-!
# Group selection and repeated designations (Section 9)

A block denotes an owner demand, or one free group. Different groups in
a block are mutually exclusive. Each slot represents an interval of time
together with a live label, and its weight represents the interval length.
Only nonprimary owner occurrences have already been charged elsewhere.
The proof separates collisions in a single group from collisions between
distinct groups.
-/

noncomputable section
namespace ForestBCR.Selection
open Finset Params
open scoped Classical

structure Groups (D G : Type*) [Fintype G] [DecidableEq D] where
  block : G → D
  mass : G → ℝ
  nn : ∀ i, 0 ≤ mass i
  load : ∀ d, ∑ i with block i = d, mass i ≤ 2

namespace Groups
variable {D G I : Type*} [Fintype G] [Fintype D] [Fintype I] [DecidableEq D]
variable (u : Groups D G)

def law : Law D (Option G) := lists
  (fun d i => if u.block i = d then α * u.mass i else 0)
  (fun d i => by split; exact mul_nonneg (by norm_num [α]) (u.nn i); exact le_rfl)
  (fun d => by
    change (∑ i, if u.block i = d then α * u.mass i else 0) ≤ 1
    rw [← sum_filter, ← mul_sum]
    have h := u.load d
    norm_num [α]
    linarith only [h])

def chosen (i : G) (s : D → Option G) : ℝ := if s (u.block i) = some i then 1 else 0

def joint (μ : Law D (Option G)) (i j : G) : ℝ :=
  if u.block i = u.block j then 0 else μ.wt (u.block i) (some i) * μ.wt (u.block j) (some j)

theorem one (μ : Law D (Option G)) (i : G) :
    μ.exp (u.chosen i) = μ.wt (u.block i) (some i) := by
  let f (x : Option G) : ℝ := if x = some i then 1 else 0
  exact (μ.exp_block (u.block i) f).trans (by simp [f])

theorem two (μ : Law D (Option G)) (i j : G) :
    μ.exp (fun s => if i=j then 0 else u.chosen i s * u.chosen j s) = u.joint μ i j := by
  by_cases hb : u.block i = u.block j
  · have hh (s : D → Option G) : (if i=j then 0 else u.chosen i s * u.chosen j s) = 0 := by
      by_cases he : i=j
      · exact ite_eq_left he
      by_cases hi : s (u.block j) = some i
      · simp [chosen,hb,hi,he]
      · simp [chosen,hb,hi]
    simp [Law.exp,hh,joint,hb]
  · have hn : i ≠ j := fun h => hb (congrArg u.block h)
    let f (t : G) (x : Option G) : ℝ := if x=some t then 1 else 0
    simp only [ite_eq_right hn, joint,ite_eq_right hb]
    exact (μ.exp_two hb (f i) (f j)).trans (by simp [f])

omit [Fintype D] in
theorem marginal (i : G) : u.law.wt (u.block i) (some i) = α * u.mass i := by
  simp [law,lists]

omit [Fintype D] in
theorem joint_le (i j : G) : u.joint u.law i j ≤ (α*u.mass i)*(α*u.mass j) := by
  rw [joint,u.marginal,u.marginal]
  split
  · have ha : 0 ≤ α := by norm_num [α]
    exact mul_nonneg (mul_nonneg ha (u.nn _)) (mul_nonneg ha (u.nn _))
  · exact le_rfl

/-- Slot data after grouping. For a finite partition into time intervals,
the sum of lengths times the total live-ray mass gives the integrated T. -/
structure Slots (u : Groups D G) (I : Type*) where
  dt : I → ℝ
  dt_nn : ∀ x, 0 ≤ dt x
  ray : I → G → ℝ
  owner : I → G → ℝ
  ray_nn : ∀ x i, 0 ≤ ray x i
  owner_nn : ∀ x i, 0 ≤ owner x i
  rays : ∀ x, ∑ i, u.mass i * ray x i ≤ 1
  owners : ∀ x, ∑ i, u.mass i * owner x i ≤ 2

namespace Slots
variable {u} (z : Slots u I)

def T : ℝ := ∑ x, z.dt x * ∑ i, u.mass i * z.ray x i
def same : ℝ := ∑ i, u.mass i * ∑ x, z.dt x * z.ray x i * z.owner x i
def separate (i j : G) : ℝ := ∑ x, z.dt x * (z.ray x i * (z.ray x j + 2*z.owner x j))
def within (i : G) : ℝ := 2 * ∑ x, z.dt x * z.ray x i * z.owner x i

omit [Fintype D] in
theorem separate_nn (i j : G) : 0 ≤ z.separate i j := by
  apply sum_nonneg
  intro x _
  refine mul_nonneg (z.dt_nn x) (mul_nonneg (z.ray_nn _ _) ?_)
  exact add_nonneg (z.ray_nn _ _) (mul_nonneg (by norm_num) (z.owner_nn _ _))

omit [Fintype D] in
theorem between :
    ∑ i, ∑ j, z.separate i j * ((α*u.mass i)*(α*u.mass j)) ≤ 5 * α^2 * z.T := by
  let term (x : I) (i j : G) := z.dt x * (z.ray x i * (z.ray x j + 2*z.owner x j)) *
    ((α*u.mass i)*(α*u.mass j))
  calc
    _ = ∑ x, ∑ i, ∑ j, term x i j := by
      rw [sum_comm (s := (univ : Finset I))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := (univ : Finset I))]
      exact sum_congr rfl fun j _ => sum_mul _ _ _
    _ ≤ _ := by
      rw [T,mul_sum]
      apply sum_le_sum
      intro x _
      let r := ∑ i, u.mass i * z.ray x i
      let o := ∑ i, u.mass i * z.owner x i
      have h₀ : 0 ≤ r := sum_nonneg fun i _ => mul_nonneg (u.nn _) (z.ray_nn _ _)
      have h : r + 2*o ≤ 5 := by
        unfold r o
        linarith only [z.rays x,z.owners x]
      calc
        _ = z.dt x * α^2 * r * (r + 2*o) := by
          unfold r o
          rw [mul_sum (univ : Finset G) (fun i => u.mass i * z.ray x i) (z.dt x * α^2),
            sum_mul,mul_sum,← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          unfold term
          ring
        _ ≤ z.dt x * α^2 * r * 5 := mul_le_mul_of_nonneg_left h
          (mul_nonneg (mul_nonneg (z.dt_nn x) (sq_nonneg α)) h₀)
        _ = _ := by unfold r; ring


/-- Each ordered pair of distinct ray occurrences costs one unit, yielding
two units for the unordered pair. A ray colliding with an owner costs two. -/
def score (v : G → ℝ) (s : D → Option G) : ℝ :=
  (∑ i, (v i - z.within i) * u.chosen i s) -
    ∑ i, ∑ j, z.separate i j * (if i=j then 0 else u.chosen i s * u.chosen j s)

/-- Conditional expectation for any product law, including a partial
assignment to the blocks. -/
theorem conditional (ν : Law D (Option G)) (v : G → ℝ) :
    ν.exp (z.score v) =
      (∑ i, (v i - z.within i) * ν.wt (u.block i) (some i)) -
        ∑ i, ∑ j, z.separate i j * u.joint ν i j := by
  unfold score
  rw [ν.exp_sub,ν.exp_sum,ν.exp_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [ν.exp_mul,u.one]
  · refine sum_congr rfl fun i _ => ?_
    rw [ν.exp_sum]
    exact sum_congr rfl fun j _ => by rw [ν.exp_mul,u.two]

/-- Expected doubled loss from repeated designations, including the
within-group term. The supplied bound on same-group mass concerns
only collisions with original owner intervals. -/
theorem repeat_bound (v : G → ℝ) {P : ℝ} (hs : z.same ≤ 2*lam*P) :
    α * ((∑ i, u.mass i * v i) - 5*α*z.T - 4*lam*P) ≤ u.law.exp (z.score v) := by
  have hh : ∑ i, ∑ j, z.separate i j * u.joint u.law i j ≤ 5*α^2*z.T :=
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
       mul_le_mul_of_nonneg_left (u.joint_le i j) (z.separate_nn i j)))).trans z.between
  rw [z.conditional]
  have hw : ∑ i, (v i - z.within i) * u.law.wt (u.block i) (some i) =
      α * ∑ i, u.mass i * v i - 2*α*z.same := by
    rw [same,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [u.marginal,within]
    ring
  rw [hw]
  have hs' := mul_le_mul_of_nonneg_left hs (by norm_num [α] : 0 ≤ α)
  linarith only [hh,hs']

/-- The selected groups come from a support point of the block law. The
guarantee is for unscaled walk credit minus the repeated-designation loss. -/
theorem select (v : G → ℝ) {P : ℝ} (hs : z.same ≤ 2*lam*P) :
    ∃ s, (∀ i, 0 < u.law.wt i (s i)) ∧ u.law.exp (z.score v) ≤ z.score v s ∧
      ∑ i, u.mass i * v i ≤ z.score v s / α + 5*α*z.T + 4*lam*P := by
  obtain ⟨s,hp,he⟩ := u.law.attain (z.score v)
  have hh := (z.repeat_bound v hs).trans he
  refine ⟨s,hp,he,?_⟩
  norm_num [α,div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Slots
end Groups
end ForestBCR.Selection
end
