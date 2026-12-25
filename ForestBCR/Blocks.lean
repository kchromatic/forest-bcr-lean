import ForestBCR.Numerics

/-!
# Independent choices with at most one option per block

A block is a finite list encoded by a finite type. Null options allow a list
to be unused. The basic step fixes one block to an option from its support
without decreasing the score. It uses only one conditional expectation for
each option. Iterating over any enumeration of the blocks is sufficient.
-/

noncomputable section
namespace ForestBCR.Selection
open Finset
open scoped Classical

structure Law (D X : Type*) [Fintype X] where
  wt : D → X → ℝ
  nn : ∀ i x, 0 ≤ wt i x
  total : ∀ i, ∑ x, wt i x = 1

namespace Law
variable {D X : Type*} [Fintype X] [DecidableEq D] [Fintype D]
variable (μ : Law D X)

def prob (s : D → X) : ℝ := ∏ i, μ.wt i (s i)
def exp (f : (D → X) → ℝ) : ℝ := ∑ s, μ.prob s * f s

theorem exp_sum {I : Type*} (S : Finset I) (f : I → (D → X) → ℝ) :
    μ.exp (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, μ.exp (f i) := by
  simp only [exp,mul_sum]
  exact sum_comm

theorem exp_sub (f g : (D → X) → ℝ) :
    μ.exp (fun s => f s - g s) = μ.exp f - μ.exp g := by
  simp only [exp,mul_sub,sum_sub_distrib]

theorem exp_add (f g : (D → X) → ℝ) :
    μ.exp (fun s => f s + g s) = μ.exp f + μ.exp g := by
  simp only [exp,mul_add,sum_add_distrib]

theorem exp_mul (c : ℝ) (f : (D → X) → ℝ) :
    μ.exp (fun s => c * f s) = c * μ.exp f := by
  simp only [exp,mul_sum,mul_left_comm]

theorem exp_prod (f : D → X → ℝ) :
    μ.exp (fun s => ∏ i, f i (s i)) = ∏ i, ∑ x, μ.wt i x * f i x := by
  rw [Fintype.prod_sum]
  simp only [exp,prob,prod_mul_distrib]

theorem exp_block (i : D) (f : X → ℝ) :
    μ.exp (fun s => f (s i)) = ∑ x, μ.wt i x * f x := by
  let g (j : D) (x : X) := if j = i then f x else 1
  have he (s : D → X) : (∏ j, g j (s j)) = f (s i) := by simp [g]
  have hw (j : D) : (∑ x, μ.wt j x * g j x) = if j=i then ∑ x, μ.wt i x * f x else 1 := by
    by_cases h : j=i
    · simp [g,h]
    · simp [g,h, μ.total]
  simpa only [he,hw,prod_ite_eq',mem_univ,ite_true] using μ.exp_prod g

theorem exp_two {i j : D} (h : i ≠ j) (f g : X → ℝ) :
    μ.exp (fun s => f (s i) * g (s j)) =
      (∑ x, μ.wt i x * f x) * (∑ x, μ.wt j x * g x) := by
  let H (d : D) (x : X) := (if d=i then f x else 1) * (if d=j then g x else 1)
  have he (s : D → X) : (∏ d, H d (s d)) = f (s i) * g (s j) := by
    simp only [H, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hw (d : D) : (∑ x, μ.wt d x * H d x) =
      (if d=i then ∑ x, μ.wt i x * f x else 1) *
      (if d=j then ∑ x, μ.wt j x * g x else 1) := by
    by_cases hi : d=i
    · simp [H,hi,h]
    by_cases hj : d=j
    · simp [H,hj,Ne.symm h]
    simp [H,hi,hj,μ.total]
  simpa only [he,hw,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using μ.exp_prod H

omit [Fintype D] in
def fix (i : D) (x : X) : Law D X where
  wt j y := if j=i then if y=x then 1 else 0 else μ.wt j y
  nn j y := by
    by_cases h : j=i
    · simp only [h,ite_true]; split <;> norm_num
    · simp [h,μ.nn]
  total j := by by_cases h : j=i <;> simp [h,μ.total]

theorem average (i : D) (f : (D → X) → ℝ) :
    μ.exp f = ∑ x, μ.wt i x * (μ.fix i x).exp f := by
  have hp (s : D → X) : μ.prob s = ∑ x, μ.wt i x * (μ.fix i x).prob s := by
    let tail := ∏ j ∈ univ.erase i, μ.wt j (s j)
    have htail (x : X) : (μ.fix i x).prob s = if s i = x then tail else 0 := by
      unfold prob
      rw [← mul_prod_erase _ _ (mem_univ i)]
      have hj : ∏ j ∈ univ.erase i, (μ.fix i x).wt j (s j) = tail := by
        exact prod_congr rfl fun j hm => by simp [fix,(mem_erase.mp hm).1]
      rw [hj]
      simp [fix,ite_mul]
    simp only [htail,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    exact (mul_prod_erase _ (fun j => μ.wt j (s j)) (mem_univ i)).symm
  unfold exp
  simp_rw [hp,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

/-- One step of conditional expectations. The maximizing option among
positive-mass choices weakly improves the score. -/
theorem step (i : D) (f : (D → X) → ℝ) :
    ∃ x, 0 < μ.wt i x ∧ μ.exp f ≤ (μ.fix i x).exp f := by
  let S := univ.filter (fun x => 0 < μ.wt i x)
  have hs : S.Nonempty := by
    by_contra hn
    have hz : ∑ x, μ.wt i x = 0 := by
      apply sum_eq_zero
      intro x _
      exact le_antisymm (not_lt.mp (fun h => hn ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (μ.nn i x)
    exact one_ne_zero ((μ.total i).symm.trans hz)
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun x => (μ.fix i x).exp f) hs
  refine ⟨x, (mem_filter.mp hx).2, ?_⟩
  rw [μ.average i f]
  calc
    _ ≤ ∑ y, μ.wt i y * (μ.fix i x).exp f := by
      refine sum_le_sum fun y _ => ?_
      rcases (μ.nn i y).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hmax y (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le
    _ = _ := by rw [← sum_mul, μ.total, one_mul]

/-- Iteration records a deterministic row at every visited index, while
preserving support. -/
theorem fix_rows (S : Finset D) (f : (D → X) → ℝ) :
    ∃ ν : Law D X, μ.exp f ≤ ν.exp f ∧
      (∀ i x, 0 < ν.wt i x → 0 < μ.wt i x) ∧
      (∀ i ∈ S, ∃ x, ν.wt i = fun y => if y=x then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨μ,le_rfl,fun _ _ h => h, by simp⟩
  | @insert i S hn ih =>
    obtain ⟨ν,hv,hp,hd⟩ := ih
    obtain ⟨x,hx,he⟩ := ν.step i f
    refine ⟨ν.fix i x, hv.trans he, ?_, ?_⟩
    · intro j y hy
      by_cases hj : j=i
      · subst j
        by_cases he : y=x
        · exact he.symm ▸ hp i x hx
        · simp [fix,he] at hy
      · exact hp _ _ (by simpa [fix,hj] using hy)
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        exact ⟨x,by funext y; simp [fix]⟩
      · have hne : j ≠ i := fun e => hn (e ▸ h)
        obtain ⟨z,hz⟩ := hd _ h
        exact ⟨z,by funext y; simp [fix,hne,hz]⟩

theorem attain (f : (D → X) → ℝ) :
    ∃ s : D → X, (∀ i, 0 < μ.wt i (s i)) ∧ μ.exp f ≤ f s := by
  obtain ⟨ν,hv,hp,hd⟩ := μ.fix_rows univ f
  choose s hs using fun i => hd i (mem_univ i)
  have hh (t : D → X) : ν.prob t = if t=s then 1 else 0 := by
    rw [prob]
    by_cases he : t=s
    · simp [he,hs]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      rw [ite_eq_right he]
      exact prod_eq_zero (mem_univ i) (by simp [hs,hi])
  have he : ν.exp f = f s := by simp [exp,hh,ite_mul]
  exact ⟨s, fun i => hp _ _ (by simp [hs]), hv.trans_eq he⟩

end Law
end ForestBCR.Selection
end
