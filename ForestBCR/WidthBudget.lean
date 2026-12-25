import ForestBCR.Width

/-!
# One account for a reused owner path list

For a path list of weights w and excess costs a, the function

  B(s) = inf { s * y + ∑ i, w i * (a i - y)₊ }

uses thresholds y at least as large as the cost of a path of positive
weight. Each level charges an increment B(s+m)-B(s). A match can use
any sublist of size s+m-δ, while the other endpoint is completed with
one cheap path. The estimate below holds separately at every position
and the increment is independent of the position. This removes the
need to coordinate path consumption across positions.
-/

noncomputable section
namespace ForestBCR.Width
open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure ListCost (I : Type) [Fintype I] where
  w : I → ℝ
  price : I → ℝ
  weight : ∀ i, 0 ≤ w i
  nn : ∀ i, 0 ≤ price i
  support : ∃ i, 0 < w i

namespace ListCost
variable (a : ListCost I)

def total := ∑ i, a.w i * a.price i
def amount := ∑ i, a.w i
def above (y : ℝ) := ∑ i, a.w i * max (a.price i - y) 0
def feasible (y : ℝ) := ∃ i, 0 < a.w i ∧ a.price i ≤ y
def bill (s y : ℝ) := s*y + a.above y
def bills (s : ℝ) : Set ℝ := a.bill s '' {y | a.feasible y}
def top (s : ℝ) := sInf (a.bills s)
def charge (s m : ℝ) := a.top (s+m) - a.top s

theorem feasible_nonneg {y : ℝ} (hy : a.feasible y) : 0 ≤ y := by
  obtain ⟨i,_,h⟩ := hy
  exact (a.nn i).trans h

theorem nonempty (s : ℝ) : (a.bills s).Nonempty := by
  obtain ⟨i,hi⟩ := a.support
  exact ⟨_,_,⟨i,hi,le_rfl⟩,rfl⟩

theorem total_nn : 0 ≤ a.total := sum_nonneg fun i _ => mul_nonneg (a.weight i) (a.nn i)

theorem bills_nn {s : ℝ} (hs : 0 ≤ s) : 0 ∈ lowerBounds (a.bills s) := by
  rintro _ ⟨y,hy,rfl⟩
  exact add_nonneg (mul_nonneg hs (a.feasible_nonneg hy))
    (sum_nonneg fun i _ => mul_nonneg (a.weight i) (le_max_right _ _))

theorem top_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ a.top s :=
  le_csInf (a.nonempty _) (fun _ hz => a.bills_nn hs hz)

theorem top_le {s y : ℝ} (hs : 0 ≤ s) (hy : a.feasible y) : a.top s ≤ a.bill s y :=
  csInf_le ⟨0,a.bills_nn hs⟩ ⟨y,hy,rfl⟩

theorem mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : a.top s ≤ a.top t := by
  refine le_csInf (a.nonempty _) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (a.top_le hs hy).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ht (a.feasible_nonneg hy)) _)

theorem charge_nn {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) : 0 ≤ a.charge s m :=
  sub_nonneg.mpr (a.mono hs (le_add_of_nonneg_right hm))

theorem top_le_total {s : ℝ} (hs : 0 ≤ s) (hm : s ≤ a.amount) :
    a.top s ≤ a.total := by
  let T := univ.filter (fun i => 0 < a.w i)
  have hn : T.Nonempty := by
    obtain ⟨i,hi⟩ := a.support
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := T.exists_min_image a.price hn
  refine (a.top_le hs ⟨i,(mem_filter.mp hi).2,le_rfl⟩).trans ?_
  unfold bill
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hm (a.nn i)) _)
  unfold amount total above
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases (a.weight j).eq_or_lt with h|h
  · simp [← h]
  rw [max_eq_left (sub_nonneg.mpr (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩)))]
  exact le_of_eq (by ring)

variable (b : ListCost J) (child : ListCost K)
    {s m d C l : ℝ} {M : K → I → ℝ}

/-- The clipping difference between two cost thresholds. -/
theorem clipped {y z : ℝ} (hy : y ≤ z)
    (ht : ∀ i, ∑ j, M j i ≤ a.w i) (hc : ∀ j, ∑ i, M j i ≤ child.w j)
    (hM : ∀ j i, 0 ≤ M j i)
    (hp : ∀ j i, M j i ≠ 0 → z ≤ child.price j + a.price i) :
    (∑ j, ∑ i, M j i) * (z-y) ≤ child.total + (a.above y - a.above z) := by
  let f i := max (a.price i-y) 0 - max (a.price i-z) 0
  have hn (i) : 0 ≤ f i := sub_nonneg.mpr (max_le_max (sub_le_sub_left hy _) le_rfl)
  have hv : (∑ j, ∑ i, M j i) * (z-y) ≤
      ∑ j, ∑ i, (M j i * child.price j + M j i * f i) := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases h : M j i = 0
    · simp [h]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hM j i)
    unfold f
    rcases le_total z (a.price i) with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_left (sub_nonneg.mpr (hy.trans h'))]
      linarith only [child.nn j]
    rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [hp j i h,le_max_left (a.price i-y) 0]
  simp only [sum_add_distrib,← sum_mul] at hv
  apply hv.trans
  refine add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (child.nn j)) ?_
  rw [sum_comm]
  unfold above
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul,← mul_sub]
  exact mul_le_mul_of_nonneg_right (ht i) (hn i)


/-- A match threshold at the designated endpoint, and an arbitrary
supported path at the other endpoint. -/
theorem one_end (hs : 0 ≤ s) (hm : 0 ≤ m) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hC : C ≤ l) (ht : ∀ i, ∑ j, M j i ≤ a.w i) (hc : ∀ j, ∑ i, M j i ≤ child.w j)
    (hM : ∀ j i, 0 ≤ M j i) (hw : s+m-d ≤ ∑ j, ∑ i, M j i)
    (hp : ∀ j i n, M j i ≠ 0 → 0 < b.w n → C ≤ child.price j + a.price i + b.price n)
    (y z : ℝ) (hy : a.feasible y) (hz : b.feasible z) :
    m*C + a.top s + b.top s ≤
      a.bill (s+m) y + b.bill (s+m) z + child.total + l*d := by
  have hh := b.top_le hs hz
  have h₀ := mul_nonneg hl hd
  rcases le_total C (y + z) with h|h
  · have hh' := a.top_le hs hy
    unfold bill at hh hh' ⊢
    linarith only [mul_le_mul_of_nonneg_left h hm,h₀,hh,hh',child.total_nn]
  have hu : y ≤ C-z := le_sub_iff_add_le.mpr h
  have hf : a.feasible (C-z) := by
    obtain ⟨i,hi,h'⟩ := hy
    exact ⟨i,hi,h'.trans hu⟩
  have hh' := a.top_le hs hf
  have hp' : ∀ j i, M j i ≠ 0 → C-z ≤ child.price j + a.price i := by
    obtain ⟨n,hn,hn'⟩ := hz
    exact fun j i hM => sub_le_iff_le_add.mpr
      ((hp _ _ _ hM hn).trans (add_le_add_right hn' _))
  have hl' : C-z-y ≤ l := by
    linarith only [a.feasible_nonneg hy,b.feasible_nonneg hz,hC]
  have hm' := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu)
  have hc' := a.clipped child hu ht hc hM hp'
  unfold bill at hh hh' ⊢
  linarith only [hm',hc',hh,hh',mul_le_mul_of_nonneg_right hl' hd]

theorem matched (hs : 0 ≤ s) (hm : 0 ≤ m) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hC : C ≤ l) (ht : ∀ i, ∑ j, M j i ≤ a.w i) (hc : ∀ j, ∑ i, M j i ≤ child.w j)
    (hM : ∀ j i, 0 ≤ M j i) (hw : s+m-d ≤ ∑ j, ∑ i, M j i)
    (hp : ∀ j i n, M j i ≠ 0 → 0 < b.w n → C ≤ child.price j + a.price i + b.price n) :
    m*C ≤ a.charge s m + b.charge s m + child.total + l*d := by
  have he : m*C + a.top s + b.top s - l*d - child.total ≤ a.top (s+m) + b.top (s+m) := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (a.nonempty _) ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [sub_le_comm]
    refine le_csInf (b.nonempty _) ?_
    rintro _ ⟨z,hz,rfl⟩
    linarith only [a.one_end b child hs hm hd hl hC ht hc hM hw hp y z hy hz]
  unfold charge
  linarith only [he]

/-- At the root, there is no need to identify a specific owner path. -/
theorem direct (hs : 0 ≤ s) (hm : 0 ≤ m) (hchild : m ≤ child.amount)
    (hp : ∀ j i n, 0 < child.w j → 0 < a.w i → 0 < b.w n →
        C ≤ child.price j + a.price i + b.price n) :
    m*C ≤ a.charge s m + b.charge s m + child.total := by
  have he : m*C + a.top s + b.top s - child.total ≤ a.top (s+m) + b.top (s+m) := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (a.nonempty _) ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [sub_le_comm]
    refine le_csInf (b.nonempty _) ?_
    rintro _ ⟨z,hz,rfl⟩
    have hh := a.top_le hs hy
    have hh' := b.top_le hs hz
    have hg : m*(C-y-z) ≤ child.total := by
      by_cases h : C-y-z ≤ 0
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hm h) child.total_nn
      obtain ⟨i,hi,hi'⟩ := hy
      obtain ⟨n,hn,hn'⟩ := hz
      apply le_trans (mul_le_mul_of_nonneg_right hchild (not_le.mp h).le)
      rw [amount,sum_mul]
      refine sum_le_sum fun j _ => ?_
      rcases (child.weight j).eq_or_lt with h'|h'
      · simp [← h']
      exact mul_le_mul_of_nonneg_left (by linarith only [hi',hn',hp j i n h' hi hn]) h'.le
    unfold bill at hh hh' ⊢
    linarith only [hh,hh',hg]
  unfold charge
  linarith only [he]

end ListCost
end ForestBCR.Width
end
