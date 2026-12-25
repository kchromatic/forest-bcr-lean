import ForestBCR.PortSheet

/-!
# Matching each child label against one port

The product coupling sends a fraction yⱼ/x of every offer to parent j.
For the overlap analysis, represent the residual capacity by a finite
distribution of labeled cells. One child token per label is placed on
each cell, with the null outcome covering unused capacity. This coupling
has the prescribed marginal unmatched amounts. It avoids keeping an
ordering of coincident offers.
-/

noncomputable section
namespace ForestBCR.Ray
open Finset Selection
open scoped Classical
variable {I T B : Type} [Fintype T] [Fintype B]

structure Port (I T B : Type) [Fintype T] [Fintype B] where
  label : T → I
  x : ℝ
  child : T → ℝ
  parent : B → ℝ
  nn : ∀ t, 0 ≤ child t
  pn : ∀ b, 0 ≤ parent b
  cap : ∀ i, ∑ t with label t = i, child t ≤ x
  load : ∑ b, parent b ≤ x

namespace Port
variable (p : Port I T B)

def free := p.x - ∑ b, p.parent b

lemma free_nn : 0 ≤ p.free := sub_nonneg.mpr p.load
lemma cap_nn : 0 ≤ p.x := (sum_nonneg fun _ _ => p.pn _).trans p.load
lemma child_le (t) : p.child t ≤ p.x :=
  (single_le_sum (f:=p.child) (s:=univ.filter (fun u => p.label u = p.label t)) (fun u _ => p.nn u) (mem_filter.mpr ⟨mem_univ t,rfl⟩)).trans
    (p.cap (p.label t))

def share (t : T) := p.child t / p.x
lemma share_nn (t) : 0 ≤ p.share t := div_nonneg (p.nn t) p.cap_nn
lemma share_load (i) : ∑ t with p.label t = i, p.share t ≤ 1 := by
  simp only [share,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  rcases p.cap_nn.eq_or_lt with h|h
  · simp [← h]
  exact (div_le_iff₀ h).mpr (by simpa using p.cap i)

def sent (t : T) (b : B) := p.share t * p.parent b
def lost (t : T) := p.share t * p.free

lemma sent_nn (t b) : 0 ≤ p.sent t b := mul_nonneg (p.share_nn _) (p.pn _)
lemma lost_nn (t) : 0 ≤ p.lost t := mul_nonneg (p.share_nn _) p.free_nn

lemma column (i : I) (b : B) : ∑ t with p.label t = i, p.sent t b ≤ p.parent b := by
  unfold sent
  rw [← sum_mul]
  exact mul_le_of_le_one_left (p.pn b) (p.share_load i)

lemma row (t) : p.lost t + ∑ b, p.sent t b = p.child t := by
  unfold lost sent free
  rw [← mul_sum,← mul_add,sub_add_cancel]
  rcases p.cap_nn.eq_or_lt with h|h
  · have hh := le_antisymm ((p.child_le t).trans_eq h.symm) (p.nn _)
    rw [← h,mul_zero,hh]
  exact div_mul_cancel₀ _ h.ne'

lemma lost_le (t) : p.lost t ≤ p.child t :=
  le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => p.sent_nn ..)) (p.row t).le

lemma contact (t b) (h : 0 < p.sent t b) : 0 < p.child t ∧ 0 < p.parent b := by
  have hh := pos_of_mul_pos_right h (p.share_nn t)
  exact ⟨(single_le_sum (fun j _ => p.sent_nn t j) (mem_univ b) |> fun e =>
    (h.trans_le (e.trans (le_add_of_nonneg_left (p.lost_nn t)))).trans_eq (p.row t)),hh⟩

def law : Law I (Option T) := lists (fun i t => if p.label t = i then p.share t else 0)
  (fun _ _ => by split;exact p.share_nn _;exact le_rfl) (fun i => by
    rw [← sum_filter]; exact p.share_load i)

abbrev Choice (I T : Type) := I → Option T

variable [Fintype I]

def amount (s : Choice I T) := p.free * p.law.prob s
def offers (s : Choice I T) := univ.filter (fun t => s (p.label t) = some t ∧ 0 < p.child t)

lemma positive (s : Choice I T) : 0 ≤ p.amount s :=
  mul_nonneg p.free_nn (prod_nonneg fun _ _ => p.law.nn ..)

omit [Fintype I] in
lemma injective (s : Choice I T) : Set.InjOn p.label ↑(p.offers s) := by
  intro t ht u hu he
  exact Option.some.inj (((mem_filter.mp ht).2.1.symm.trans (congrArg s he)).trans
    (mem_filter.mp hu).2.1)

variable [DecidableEq I]

lemma total : ∑ s, p.amount s = p.free := by
  have hh : ∑ s, p.law.prob s = 1 := by
    simpa [Law.exp,p.law.total] using p.law.exp_prod (fun _ _ => 1)
  unfold amount
  rw [← mul_sum,hh,mul_one]

lemma marginal (t : T) : (∑ s with t ∈ p.offers s, p.amount s) = p.lost t := by
  by_cases h : 0 < p.child t
  · have hh := p.law.exp_block (p.label t) (fun x => if x = some t then (1:ℝ) else 0)
    simp only [Law.exp,mul_ite,mul_one,mul_zero,← sum_filter] at hh
    simp only [offers,mem_filter,mem_univ,true_and,h,and_true,amount,← mul_sum,hh]
    simp [law,lists,lost,mul_comm,sum_filter]
  have hh := le_antisymm (not_lt.mp h) (p.nn t)
  simp [offers,lost,share,hh]
end Port
end ForestBCR.Ray
end
