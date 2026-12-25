import ForestBCR.Restoration

/-! # Exact charges from upper bounds on available discounted budget -/
noncomputable section
namespace ForestBCR.Restoration.Account
open Finset
open scoped Classical
variable {J T E : Type} [LinearOrder J] [Fintype J] [Fintype T] [Fintype E]
    {p : ℝ} {mass charge : T → ℝ} {label : T → J} {c : E → ℝ}
    {covered : J → E → Prop} {used : T → E → ℝ}

theorem scale (hm : ∀ t, 0 ≤ mass t) (hn : ∀ t, 0 ≤ charge t)
    (hc : ∀ e, 0 ≤ c e)
    (hu : ∀ t e, 0 ≤ used t e)
    (hs : ∀ t e, ¬ covered (label t) e → used t e = 0)
    (hf : ∀ i e, ∑ t with label t = i, mass t * used t e ≤ c e)
    (hd : ∀ t, charge t ≤ ∑ e, (∏ j with j < label t,
      (1 - if covered j e then p else 0)) * used t e) :
    ∃ a : Account J T E p mass charge, a.c = c ∧ a.label = label := by
  let val (t : T) := ∑ e, (∏ j with j < label t, (1 - if covered j e then p else 0)) * used t e
  let mul (t : T) := charge t / val t
  have hh (t) : mul t ≤ 1 ∧ mul t * val t = charge t := by
    have hl : charge t ≤ val t := hd t
    rcases ((hn t).trans hl).eq_or_lt with h|h
    · have he := le_antisymm (hl.trans h.ge) (hn t)
      simp [mul,he]
    exact ⟨(div_le_one h).mpr (by simpa using hl),div_mul_cancel₀ _ h.ne'⟩
  refine ⟨⟨label,c,hc,covered,fun t e => mul t * used t e,
    fun t e h => by rw [hs t e h,mul_zero],?_,?_⟩,rfl,rfl⟩
  · intro j e
    exact le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hu t e) (hh t).1) (hm t)) (hf j e)
  intro t
  rw [← (hh t).2]
  unfold val
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end ForestBCR.Restoration.Account
