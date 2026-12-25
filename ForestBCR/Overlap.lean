import ForestBCR.Restoration

/-!
# Multiplicities of unmatched offers (Section 9)

A cell is a piece of a directed port times a capacity interval. It carries
its measure and a set of full tokens offering there but not matched there.
Each label is used at most once in a cell. No global bound on that set's
size is imposed. The two packing tests for each token, and the geometric
bound on the size of one overlap, are the inputs to this finite calculation.
-/

noncomputable section
namespace ForestBCR.Overlap
open Params Finset
open scoped Classical

variable {J T E : Type*} [LinearOrder J]

/-- Count ordered pairs by their larger element. -/
theorem count_before (S : Finset J) :
    2 * ∑ j ∈ S, ((S.filter (· < j)).card : ℝ) = (S.card : ℝ) * (S.card - 1 : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S h ih =>
    have hn : j ∉ S := fun hj => lt_irrefl _ (h j hj)
    have h₀ : (insert j S).filter (· < j) = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem h]
    have h₁ : ∑ i ∈ S, ((((insert j S).filter (· < i)).card) : ℝ) =
        ∑ i ∈ S, ((S.filter (· < i)).card : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [filter_insert, ite_eq_right (not_lt.mpr (h i hi).le)]
    rw [sum_insert hn, h₀, h₁, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    linarith only [ih]

/-- Replacing the number of ordered pairs by a linear bound on the number
of occurrences. The integrality of m matters between 11 and 12. -/
theorem by_pairs (m : ℕ) {pairs : ℝ}
    (h : (m:ℝ) * (m-1:ℝ) ≤ 2*pairs + 2*((m:ℝ)-1)) :
    (m:ℝ) ≤ (n + 3 : ℝ) / 2 + pairs / n := by
  have hc : 0 ≤ ((m:ℝ)-11)*((m:ℝ)-12) := by
    rcases le_or_gt m 11 with h₁|h₁
    · have h₂ : (m:ℝ) ≤ 11 := by exact_mod_cast h₁
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h₂ : (12:ℝ) ≤ m := by exact_mod_cast (show 12 ≤ m by omega)
      exact mul_nonneg (by linarith) (by linarith)
  norm_num [n]
  linarith only [hc,h]

/-- A fixed token can omit at most one earlier label. On each nonempty
cell its earliest token needs no omission. -/
theorem cell (O : Finset T) (label : T → J) (kept : T → Finset J)
    (hinj : Set.InjOn label ↑O)
    (hretain : ∀ t ∈ O, ((O.image label).filter (· < label t)).card ≤
      ((kept t).filter (· ∈ O.image label)).card + 1) :
    (O.card : ℝ) ≤ (n + 3 : ℝ)/2 +
      (∑ t ∈ O, (((kept t).filter (· ∈ O.image label)).card : ℝ)) / n := by
  rcases O.eq_empty_or_nonempty with h|h
  · rw [h]; norm_num [n]
  obtain ⟨t₀,ht₀,hmin⟩ := O.exists_min_image label h
  let S := O.image label
  let count (t : T) : ℝ := ((kept t).filter (· ∈ S)).card
  let before (t : T) : ℝ := (S.filter (· < label t)).card
  have e₀ : before t₀ = 0 := by
    have hn : S.filter (· < label t₀) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro j hj
      obtain ⟨hs,hl⟩ := mem_filter.mp hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      exact (not_lt.mpr (hmin _ ht)) hl
    simp [before,hn]
  have hsum : ∑ t ∈ O, before t ≤ ∑ t ∈ O, (count t + if t = t₀ then 0 else 1) := by
    refine sum_le_sum fun t ht => ?_
    by_cases he : t = t₀
    · rw [he,e₀,ite_eq_left rfl,add_zero]
      exact Nat.cast_nonneg _
    · rw [ite_eq_right he]
      unfold before count S
      exact_mod_cast hretain t ht
  have hsum' : ∑ t ∈ O, (if t = t₀ then (0:ℝ) else 1) = (O.card:ℝ)-1 := by
    have hs : ∑ t ∈ O, (if t = t₀ then (0:ℝ) else 1) + 1 = (O.card:ℝ) := by
      rw [← sum_erase_add _ _ ht₀]
      have hsum1 : ∑ t ∈ O.erase t₀, (if t = t₀ then (0:ℝ) else 1) =
          ∑ _ ∈ O.erase t₀, (1:ℝ) :=
        sum_congr rfl (fun t ht => ite_eq_right (mem_erase.mp ht).1)
      rw [hsum1, sum_const, nsmul_eq_mul, mul_one]
      rw [ite_eq_left rfl, add_zero]
      exact_mod_cast card_erase_add_one ht₀
    linarith only [hs]
  rw [sum_add_distrib, hsum'] at hsum
  have hc := count_before (O.image label)
  rw [sum_image hinj, card_image_iff.mpr hinj] at hc
  change 2 * ∑ t ∈ O, before t = _ at hc
  apply by_pairs
  change (O.card:ℝ) * (O.card - 1:ℝ) ≤ 2 * ∑ t ∈ O, count t + 2 * ((O.card:ℝ) - 1)
  linarith only [hc,hsum]


variable [Fintype E] [Fintype T]

/-- layout of the unmatched offers, with prefix costs leading to their
contacts. The first and second tests are the packing inequalities on
the entire walk and on the suffix after the first length l, respectively. -/
structure Layout (J T E : Type*) [LinearOrder J] [Fintype E] where
  label : T → J
  offers : E → Finset T
  inj : ∀ e, Set.InjOn label ↑(offers e)
  vol : E → ℝ
  vol_nn : ∀ e, 0 ≤ vol e
  mass : T → ℝ
  mass_nn : ∀ t, 0 ≤ mass t
  dur : J → ℝ
  dur_nn : ∀ j, 0 ≤ dur j
  v : T → ℝ
  v_nn : ∀ t, 0 ≤ v t
  earlier : T → Finset J
  all_earlier : ∀ e t, t ∈ offers e → ∀ j ∈ (offers e).image label, j < label t → j ∈ earlier t
  u : T → J → ℝ
  offset_nn : ∀ t j, j ∈ earlier t → 0 ≤ u t j
  offset_le : ∀ t j, j ∈ earlier t → u t j ≤ ε
  overlap_bound : ∀ t j, j ∈ earlier t →
    (∑ e, if t ∈ offers e ∧ j ∈ (offers e).image label then vol e else 0) ≤
      mass t * ((ε - u t j) * dur j)
  walk : T → ℝ
  walk_cost : ∀ t, walk t ≤ a * dur (label t) + v t
  lead : T → J → ℝ
  lead_cost : ∀ t j, j ∈ earlier t → lead t j ≤ (1 + u t j + b) * dur j
  whole : ∀ t, A * (∑ j ∈ earlier t, dur j) ≤ walk t + ∑ j ∈ earlier t, lead t j
  suffix : ∀ t j, j ∈ earlier t → (∀ i ∈ earlier t, dur i ≤ dur j) →
    A * ((∑ i ∈ earlier t, dur i) - dur j) ≤
      walk t - dur (label t) + ∑ i ∈ earlier t, lead t i

namespace Layout
variable (d : Layout J T E)

def kept (t : T) : Finset J :=
  if h : (d.earlier t).Nonempty then (d.earlier t).erase (d.earlier t |>.exists_max_image d.dur h).choose
  else ∅

omit [Fintype T] in
theorem retained (e : E) (t : T) (ht : t ∈ d.offers e) :
    (((d.offers e).image d.label).filter (· < d.label t)).card ≤
      ((d.kept t).filter (· ∈ (d.offers e).image d.label)).card + 1 := by
  let S := (d.offers e).image d.label
  have hh : S.filter (· < d.label t) ⊆ d.earlier t := by
    intro j hj
    exact d.all_earlier e t ht j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  unfold kept
  split
  next h =>
    let j := ((d.earlier t).exists_max_image d.dur h).choose
    have hu : S.filter (· < d.label t) ⊆
        insert j (((d.earlier t).erase j).filter (· ∈ S)) := by
      intro i hi
      by_cases he : i = j
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_filter.mpr
          ⟨mem_erase.mpr ⟨he,hh hi⟩,(mem_filter.mp hi).1⟩))
    exact (card_le_card hu).trans (card_insert_le _ _)
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h] at hh
    exact (card_le_card hh).trans (by simp)

omit [Fintype T] in
theorem kept_sub (t : T) : d.kept t ⊆ d.earlier t := by
  unfold kept
  split
  · exact erase_subset _ _
  · exact empty_subset _

def saving (t : T) (j : J) : ℝ := (A - 1 - b - d.u t j) * d.dur j

omit [Fintype T] in
/-- The two inequalities from the packing tests, combined at their
intersection. No matter which maximum is removed, both bounds apply. -/
theorem after_omission (t : T) :
    ∑ j ∈ d.kept t, d.saving t j ≤ Ω * d.dur (d.label t) + d.v t := by
  unfold kept
  split
  next h =>
    let j := ((d.earlier t).exists_max_image d.dur h).choose
    have hj : j ∈ d.earlier t ∧ ∀ i ∈ d.earlier t, d.dur i ≤ d.dur j :=
      ((d.earlier t).exists_max_image d.dur h).choose_spec
    have hlead : ∑ i ∈ d.earlier t, (d.saving t i + d.lead t i) ≤
        ∑ i ∈ d.earlier t, A * d.dur i := by
      refine sum_le_sum fun i hi => ?_
      unfold saving
      linarith only [d.lead_cost t i hi]
    rw [sum_add_distrib, ← mul_sum, ← sum_erase_add _ _ hj.1] at hlead
    have hlower : (A-β) * d.dur j ≤ d.saving t j := by
      unfold saving β a
      have ho : d.u t j ≤ ε := by
        exact d.offset_le t j hj.1
      linarith only [mul_le_mul_of_nonneg_right ho (d.dur_nn j)]
    have h₁ := d.whole t
    have h₂ := d.suffix t j hj.1 hj.2
    have hc := d.walk_cost t
    change ∑ i ∈ (d.earlier t).erase j, d.saving t i ≤ _
    norm_num [A, a, β, Ω, b, ε] at hlead hlower h₁ h₂ hc ⊢
    linarith only [hlead, hlower, h₁, h₂, hc]
  next =>
    rw [sum_empty]
    exact add_nonneg (mul_nonneg (by norm_num [Ω, β, a, ε, b, A]) (d.dur_nn _)) (d.v_nn t)

def overlap (t : T) (j : J) : ℝ :=
    ∑ e, if t ∈ d.offers e ∧ j ∈ (d.offers e).image d.label then d.vol e else 0

omit [Fintype T] in
/-- The remainder of a window is controlled by its packing saving. -/
theorem token_bound (t : T) :
    ∑ j ∈ d.kept t, d.overlap t j ≤
      ε / (A-1-b) * (d.mass t * (Ω * d.dur (d.label t) + d.v t)) := by
  calc
    _ ≤ ∑ j ∈ d.kept t, ε / (A-1-b) * (d.mass t * d.saving t j) := by
      apply sum_le_sum
      intro j hj
      have he := d.kept_sub t hj
      apply (d.overlap_bound t j he).trans
      rw [mul_left_comm (ε/(A-1-b))]
      apply mul_le_mul_of_nonneg_left _ (d.mass_nn _)
      unfold saving
      have h := mul_nonneg (d.offset_nn t j he) (d.dur_nn j)
      norm_num [ε,A,b]
      linarith only [h]
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num [ε,A,b])
      apply mul_le_mul_of_nonneg_left (d.after_omission t) (d.mass_nn _)


/-- Multiplicity of the retained pairs of labels in a cell. -/
def pairs (e : E) : ℝ :=
  ∑ t ∈ d.offers e, (((d.kept t).filter (· ∈ (d.offers e).image d.label)).card : ℝ)

theorem swap : ∑ t, ∑ j ∈ d.kept t, d.overlap t j = ∑ e, d.vol e * d.pairs e := by
  let R (t : T) (j : J) (e : E) :=
    if t ∈ d.offers e ∧ j ∈ (d.offers e).image d.label then d.vol e else 0
  calc
    _ = ∑ t, ∑ e, ∑ j ∈ d.kept t, R t j e := by
      exact sum_congr rfl fun t _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      unfold pairs
      rw [mul_sum, ← sum_filter_of_ne (s := univ) (p := fun t => t ∈ d.offers e)]
      · rw [filter_mem_eq_inter,univ_inter]
        refine sum_congr rfl fun t ht => ?_
        simp only [R, ht, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      · intro t _ h
        by_contra ht
        apply h
        simp [R,ht]

/-- Integral of unmatched multiplicity. -/
def total : ℝ := ∑ e, d.vol e * (d.offers e).card

/-- Aggregate window term for full tokens. -/
def fullTerm : ℝ := ∑ t, d.mass t * (Ω * d.dur (d.label t) + d.v t)

theorem integral :
    d.total ≤ (n + 3 : ℝ) / 2 * ∑ e, d.vol e + (ε / (A-1-b) * d.fullTerm) / n := by
  have ht := sum_le_sum (s := univ) (fun t _ => d.token_bound t)
  rw [d.swap, ← mul_sum] at ht
  calc
    _ ≤ ∑ e, d.vol e * ((n + 3 : ℝ) / 2 + d.pairs e / n) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (cell (d.offers e) d.label d.kept (d.inj e) (d.retained e)) (d.vol_nn e)
    _ = (n + 3 : ℝ) / 2 * (∑ e, d.vol e) + (∑ e, d.vol e * d.pairs e) / n := by
      rw [mul_sum, div_eq_mul_inv (∑ e, d.vol e * d.pairs e), sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)) _

/-- Section 9, failure estimate. The equation for U is the change of
variable from offsets to window lengths. -/
theorem failures {U R Ic : ℝ} (hR : ∑ e, d.vol e ≤ R)
    (hu : ε*U = d.total + Ic) :
    2 * U ≤ Kstar * R + 2 * Ic / ε + R₀ * d.fullTerm := by
  have hb := d.integral
  norm_num [ε, A, b, n, Kstar_eq, R₀_eq] at hu hb ⊢
  linarith only [hu,hb,hR]

end Layout
end ForestBCR.Overlap
end
