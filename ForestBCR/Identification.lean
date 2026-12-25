import ForestBCR.Groups

/-!
# Identifying private copies of a live primary label

At one label, at most one owner copy is selected. If there are m ray
copies and no owner copy, the number of repeated identifications is
at most m(m-1)/2. With an owner it is at most m. Here the losses are
doubled and split into within-group and between-group terms to match
the actual selection law.
-/

noncomputable section
namespace ForestBCR.Selection.Groups
open Finset
open scoped Classical
variable {B G I : Type} [Fintype G] [Fintype I] [DecidableEq B]
    {u : Groups B G}

def selected (u : Groups B G) (s : B → Option G) :=
  univ.filter (fun i => s (u.block i) = some i)

lemma exclusive {s : B → Option G} {i j : G}
    (hi : i ∈ u.selected s) (hj : j ∈ u.selected s) (hb : u.block i = u.block j) : i = j :=
  Option.some.inj (((mem_filter.mp hi).2.symm.trans (congrArg s hb)).trans (mem_filter.mp hj).2)

lemma term_sum (u : Groups B G) (s : B → Option G) (v : G → ℝ) :
    ∑ i, v i * u.chosen i s = ∑ i ∈ u.selected s, v i := by
  simp only [chosen,selected,sum_filter,mul_ite,mul_one,mul_zero]

lemma joint_sum (u : Groups B G) (s : B → Option G) (v : G → G → ℝ) :
    (∑ i, ∑ j, v i j * (if i=j then 0 else u.chosen i s * u.chosen j s)) =
      ∑ i ∈ u.selected s, ∑ j ∈ u.selected s, if i=j then 0 else v i j := by
  rw [selected,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : s (u.block i) = some i
  · rw [ite_eq_left hi,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : s (u.block j) = some j <;> by_cases he : i=j <;> simp [chosen,hi,hj,he]
  · simp [chosen,hi]

omit [Fintype G] in
lemma repeated (J : Finset G) (r o : G → ℝ)
    (hr : ∀ i, r i = 0 ∨ r i = 1) (ho : ∀ i, o i = 0 ∨ o i = 1)
    (he : ∀ i ∈ J, ∀ j ∈ J, o i = 1 → o j = 1 → i = j) :
    2 * ∑ i ∈ J, (r i + o i - r i * o i) ≤
      2 + ∑ i ∈ J, ∑ j ∈ J, if i=j then 0 else r i * (r j + 2 * o j) := by
  let R := J.filter (fun i => r i = 1)
  let O := J.filter (fun i => o i = 1)
  have hR : ∑ i ∈ J, r i = (R.card:ℝ) := by
    have hh : ∑ i ∈ J, r i = ∑ i ∈ J, if r i = 1 then (1:ℝ) else 0 := by
      exact sum_congr rfl fun i _ => by rcases hr i with h|h <;> simp [h]
    rw [hh,sum_boole]
  have hO : ∑ i ∈ J, o i = (O.card:ℝ) := by
    have hh : ∑ i ∈ J, o i = ∑ i ∈ J, if o i = 1 then (1:ℝ) else 0 := by
      exact sum_congr rfl fun i _ => by rcases ho i with h|h <;> simp [h]
    rw [hh,sum_boole]
  have ho' : O.card ≤ 1 := card_le_one.mpr (fun i hi j hj =>
    he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hh (i : G) (hi : i ∈ J) :
      (∑ j ∈ J, if i=j then (0:ℝ) else r i * (r j + 2 * o j)) =
        r i * (R.card + 2*(O.card:ℝ)) - r i - 2*(r i*o i) := by
    have he (j) : (if i=j then (0:ℝ) else r i * (r j + 2*o j)) =
        r i * (r j + 2*o j) - (if i=j then r i * (r j + 2*o j) else 0) := by
      split <;> simp
    simp only [he,sum_sub_distrib,sum_ite_eq,hi,ite_true,← mul_sum,sum_add_distrib,hR,hO]
    rcases hr i with h|h <;> rw [h] <;> ring
  rw [sum_congr rfl hh]
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,hR,hO]
  have hn : (0:ℝ) ≤ R.card := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos O.card with h|h
  · rw [h,Nat.cast_zero]
    by_cases h : R.card ≤ 1
    · have h' : (R.card:ℝ) ≤ 1 := by exact_mod_cast h
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 2-(R.card:ℝ) by linarith)]
    · have h' : (2:ℝ) ≤ R.card := by exact_mod_cast (show 2 ≤ R.card by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (R.card:ℝ)-1 by linarith)]
  · rw [show O.card = 1 by omega,Nat.cast_one]
    rcases Nat.eq_zero_or_pos R.card with hz|hz
    · rw [hz,Nat.cast_zero]; linarith
    · have h₁ : (1:ℝ) ≤ R.card := by exact_mod_cast hz
      linarith only [mul_nonneg hn (sub_nonneg.mpr h₁)]


namespace Slots
variable (z : u.Slots I)

def paidScore (s : B → Option G) (v : G → ℝ) :=
  (∑ i ∈ u.selected s, (v i - z.within i)) -
    ∑ i ∈ u.selected s, ∑ j ∈ u.selected s, if i=j then 0 else z.separate i j

lemma paidScore_eq (s : B → Option G) (v : G → ℝ) :
    z.score v s = z.paidScore s v := by
  rw [score,term_sum,joint_sum,paidScore]

/-- At every occupied slot there is one primary part. A sink is a slot
that earns no rank, represented by setting its kept indicator to zero. -/
theorem kept (s : B → Option G) (v : G → ℝ) (keep : I → Prop)
    (hr : ∀ x i, z.ray x i = 0 ∨ z.ray x i = 1)
    (ho : ∀ x i, z.owner x i = 0 ∨ z.owner x i = 1)
    (he : ∀ x i j, z.owner x i = 1 → z.owner x j = 1 → u.block i = u.block j)
    (hv : ∀ i ∈ u.selected s, v i - z.within i ≤
      ∑ x, if keep x then 2*z.dt x*(z.ray x i + z.owner x i - z.ray x i*z.owner x i) else 0) :
    z.score v s ≤ ∑ x, if keep x then 2*z.dt x else 0 := by
  rw [paidScore_eq,paidScore,sub_le_iff_le_add]
  apply le_trans (sum_le_sum hv)
  rw [sum_comm]
  let J := u.selected s
  let term (x : I) (i j : G) :=
    if i=j then 0 else z.dt x * (z.ray x i * (z.ray x j + 2*z.owner x j))
  have hs : (∑ i ∈ J, ∑ j ∈ J, if i=j then 0 else z.separate i j) =
      ∑ x, ∑ i ∈ J, ∑ j ∈ J, term x i j := by
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=univ)]
    exact sum_congr rfl fun j _ => by by_cases h : i=j <;> simp [h,separate,term]
  rw [hs,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : keep x
  · have hh := repeated J (z.ray x) (z.owner x) (hr x) (ho x)
      (fun i hi j hj ho₁ ho₂ => exclusive hi hj (he x i j ho₁ ho₂))
    have hh' := mul_le_mul_of_nonneg_left hh (z.dt_nn x)
    rw [mul_add,mul_comm (z.dt x) 2, ← mul_assoc, mul_comm (z.dt x) 2] at hh'
    simp only [hx,ite_true]
    simp only [mul_sum,term,mul_ite,mul_zero,mul_assoc] at hh' ⊢
    exact hh'
  · simp only [hx,ite_false,sum_const_zero,zero_add]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold term
    split
    · exact le_rfl
    · exact mul_nonneg (z.dt_nn x) (mul_nonneg (z.ray_nn x i)
        (add_nonneg (z.ray_nn x j) (mul_nonneg (by norm_num) (z.owner_nn x j))))

end Slots
end ForestBCR.Selection.Groups
end
