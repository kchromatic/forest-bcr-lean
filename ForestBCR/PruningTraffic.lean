import ForestBCR.PruningRank
import ForestBCR.Potential

/-!
Short-path bound of Section 6. Work with every passage through the
boundary, not just the first departure. Saturation of the long-source
minimum cut keeps all short paths outside its source shore.
-/
noncomputable section
namespace ForestBCR.Pruning.Rank
open Finset
open scoped Classical
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {tail head : E → V} {x : E → ℝ}
    {r : V} {s : I → V} {m n : I → ℝ} {w : I → Finset E → ℝ} {A : Finset I} {S : Finset V}

def traffic (tail head : E → V) (w : I → Finset E → ℝ) (A : Finset I) (S : Finset V) :=
  ∑ i ∈ A, ∑ T, (∑ e ∈ T, leaves S (tail e) (head e)) * w i T

omit [Fintype V] in
lemma positive (hw : Routing.Packing tail head x r s n w) (i : I) : 0 ≤ n i := by
  rw [← hw.amount i]
  exact sum_nonneg fun _ _ => hw.nn _ _

omit [Fintype V] in
lemma traffic_nn (hw : Routing.Packing tail head x r s n w) (A) (S) :
    0 ≤ traffic tail head w A S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sum_nonneg fun _ _ => leaves_nonneg _ _ _) (hw.nn _ _)

omit [Fintype V] in
lemma traffic_cap (hw : Routing.Packing tail head x r s n w) (A) (S) :
    traffic tail head w A S + traffic tail head w Aᶜ S ≤ outgoing tail head x S := by
  unfold traffic
  rw [sum_add_sum_compl A]
  have h := hw.cost (l:=fun e => leaves S (tail e) (head e)) (fun e => leaves_nonneg _ _ _)
  exact h

omit [Fintype V] [Fintype E] [Fintype I] in
lemma passes {v : V} {T : Finset E} (h : Routing.Route tail head r v T)
    (hr : r ∉ S) : (if v ∈ S then 1 else 0) ≤ ∑ e ∈ T, leaves S (tail e) (head e) := by
  have hh := h.telescope (fun u => if u ∈ S then (1:ℝ) else 0)
  rw [ite_eq_right hr, sub_zero] at hh
  rw [← hh]
  refine sum_le_sum fun e _ => ?_
  by_cases hu : tail e ∈ S <;> by_cases hv : head e ∈ S <;> simp [hu,hv,leaves]

omit [Fintype V] in
lemma traffic_floor (hw : Routing.Packing tail head x r s n w) (A : Finset I) (hr : r ∉ S) :
    ∑ i ∈ A, (if s i ∈ S then n i else 0) ≤ traffic tail head w A S := by
  apply sum_le_sum
  intro i _
  rw [← hw.amount]
  by_cases hs : s i ∈ S
  · rw [ite_eq_left hs]
    apply sum_le_sum
    intro T _
    by_cases h : w i T = 0
    · simp [h]
    have hh := passes (hw.support i T h) hr
    rw [ite_eq_left hs] at hh
    simpa using mul_le_mul_of_nonneg_right hh (hw.nn i T)
  rw [ite_eq_right hs]
  exact sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => leaves_nonneg _ _ _) (hw.nn _ _)

omit [Fintype V] in
lemma prefix_upper (hw : Routing.Packing tail head x r s n w) (hm : ∀ i, n i ≤ m i)
    (A : Finset I) (hr : r ∉ S) :
    (∑ i ∈ A, n i) + traffic tail head w Aᶜ S ≤ value tail head x s m A S := by
  have he : ∑ i ∈ A, n i ≤ (∑ i ∈ A, if s i ∈ S then n i else 0) +
      ∑ i, charge s m A S i := by
    have hh : (∑ i, charge s m A S i) = ∑ i ∈ A, if s i ∉ S then m i else 0 := by
      rw [← sum_subset (subset_univ A) (f:=charge s m A S) (fun i _ h => by simp [charge,h])]
      exact sum_congr rfl fun i hi => by simp [charge,hi]
    rw [hh, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : s i ∈ S <;> simp [h,hm i]
  unfold value
  linarith only [he,traffic_floor hw A hr,traffic_cap hw A S]

omit [Fintype V] [Fintype E] [Fintype I] in
lemma escape {v : V} {T : Finset E} (h : Routing.Route tail head r v T)
    (hr : r ∉ S) (hz : ∑ e ∈ T, leaves S (tail e) (head e) = 0) :
    v ∉ S ∧ ∀ e ∈ T, tail e ∉ S ∧ head e ∉ S := by
  induction h with
  | stop => exact ⟨hr,by simp⟩
  | @cons e P h _ hf ih =>
    rw [sum_insert (show e ∉ P from fun he => hf e he rfl)] at hz
    have hh : ∑ f ∈ P, leaves S (tail f) (head f) = 0 :=
      le_antisymm (by linarith only [hz,leaves_nonneg S (tail e) (head e)])
        (sum_nonneg fun _ _ => leaves_nonneg _ _ _)
    obtain ⟨ha,hb⟩ := ih hh
    have he : tail e ∉ S := by
      intro hu
      rw [hh] at hz
      simp [leaves,hu,ha] at hz
    refine ⟨he,?_⟩
    intro f h'
    rcases mem_insert.mp h' with rfl|h'
    · exact ⟨he,ha⟩
    exact hb f h'

omit [Fintype V] in
lemma avoid (hw : Routing.Packing tail head x r s n w) (hr : r ∉ S)
    (hz : traffic tail head w A S = 0) (U) :
    traffic tail head w A (S ∪ U) = traffic tail head w A U := by
  have hh (i : I) (T : Finset E) :
      0 ≤ (∑ e ∈ T, leaves S (tail e) (head e)) * w i T :=
    mul_nonneg (sum_nonneg fun _ _ => leaves_nonneg _ _ _) (hw.nn _ _)
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro T _
  by_cases hn : w i T = 0
  · simp [hn]
  have h0 := (single_le_sum (f:=fun T => (∑ e ∈ T, leaves S (tail e) (head e)) * w i T)
    (fun P _ => hh i P) (mem_univ T)).trans (single_le_sum
      (f:=fun i => ∑ T, (∑ e ∈ T, leaves S (tail e) (head e)) * w i T)
      (fun j _ => sum_nonneg fun P _ => hh j P) hi)
  have he := (mul_eq_zero.mp (le_antisymm (h0.trans hz.le) (hh i T))).resolve_right hn
  have ha := escape (hw.support i T hn) hr he
  refine congrArg (· * w i T) (sum_congr rfl fun e h => ?_)
  simp [leaves,(ha.2 _ h).1,(ha.2 _ h).2]

/-- Every part containing a long source retains enough capacity after
subtracting the full outward traffic of all short paths. The two
cases of the minimum cut proof are combined by testing its union and
intersection with the part. -/
theorem short_bound (hw : Routing.Packing tail head x r s n w)
    (hx : ∀ e, 0 ≤ x e) (hm : ∀ i, n i ≤ m i)
    (hmax : ∑ i ∈ A, n i = rank tail head x r s m A)
    {i : I} (hi : i ∈ A) {U : Finset V} (hu : r ∉ U) (hv : s i ∈ U)
    (hneed : ∀ W, r ∉ W → s i ∈ W → m i ≤ outgoing tail head x W) :
    traffic tail head w Aᶜ U ≤ outgoing tail head x U - m i := by
  let S := mincut tail head x r s m A
  have hs : r ∉ S := avoids _
  change (∑ i ∈ A, n i) = value tail head x s m A S at hmax
  have hz : traffic tail head w Aᶜ S = 0 :=
    le_antisymm (by linarith only [prefix_upper hw hm A hs,hmax]) (traffic_nn hw _ _)
  have hb := prefix_upper hw hm A (S:=S ∪ U) (by simp [hs,hu])
  rw [hmax,avoid hw hs hz] at hb
  have hdom (j) : charge s m A (S ∪ U) j ≤ charge s m A S j := by
    have h := (positive hw j).trans (hm j)
    by_cases h1 : j ∈ A <;> by_cases h2 : s j ∈ S <;> by_cases h3 : s j ∈ U <;>
      simp [charge,h1,h2,h3,h]
  have hh : m i + (∑ j, charge s m A (S ∪ U) j) ≤ outgoing tail head x (S ∩ U) +
      (∑ j, charge s m A S j) := by
    by_cases h : s i ∈ S
    · exact add_le_add (hneed _ (by simp [hs]) (mem_inter.mpr ⟨h,hv⟩))
        (sum_le_sum fun j _ => hdom j)
    have h1 := single_le_sum (f:=fun j => charge s m A S j - charge s m A (S ∪ U) j)
      (fun j _ => sub_nonneg.mpr (hdom j)) (mem_univ i)
    rw [sum_sub_distrib, show charge s m A S i = m i by simp [charge,hi,h],
      show charge s m A (S ∪ U) i = 0 by simp [charge,hv]] at h1
    linarith only [h1,outgoing_nonneg hx tail head (S ∩ U)]
  unfold value at hb
  linarith only [hh,hb,outgoing_submodular hx tail head S U]

end ForestBCR.Pruning.Rank
