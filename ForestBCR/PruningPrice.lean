import ForestBCR.Pruning

/-! Arm pricing and simultaneous restoration for all cuts in one row. -/
noncomputable section
namespace ForestBCR.Pruning
open Finset
variable {V E : Type*} [DecidableEq V] [Fintype E]
    {tail head : E → V} {x z : E → ℝ} {p : V → ℝ} {r : V}

lemma leaves_nonneg (S : Finset V) (u v : V) : 0 ≤ leaves S u v := by
  unfold leaves; split <;> simp

lemma crosses_nonneg (S : Finset V) (u v : V) : 0 ≤ crosses S u v :=
  add_nonneg (leaves_nonneg _ _ _) (leaves_nonneg _ _ _)

lemma outgoing_nonneg (hx : ∀ e, 0 ≤ x e) (tail head : E → V) (S : Finset V) :
    0 ≤ outgoing tail head x S :=
  sum_nonneg fun e _ => mul_nonneg (leaves_nonneg _ _ _) (hx e)

lemma boundary_nonneg (hx : ∀ e, 0 ≤ x e) (tail head : E → V) (S : Finset V) :
    0 ≤ boundary tail head x S :=
  sum_nonneg fun e _ => mul_nonneg (crosses_nonneg _ _ _) (hx e)

lemma outgoing_mono (hz : ∀ e, z e ≤ x e) (tail head : E → V) (S : Finset V) :
    outgoing tail head z S ≤ outgoing tail head x S :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hz e) (leaves_nonneg _ _ _)

lemma boundary_mono (hz : ∀ e, z e ≤ x e) (tail head : E → V) (S : Finset V) :
    boundary tail head z S ≤ boundary tail head x S :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hz e) (crosses_nonneg _ _ _)

lemma cut_net (S : Finset V) (tail head : E → V) (z : E → ℝ) :
    ∑ i ∈ S, (outgoing head tail z {i} - outgoing tail head z {i}) =
      outgoing head tail z S - outgoing tail head z S := by
  unfold outgoing
  simp only [← sum_sub_distrib, ← sub_mul, ← net_single]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul]
  simp only [net, sum_sub_distrib, sum_ite_eq]
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;>
    simp [leaves, ht, hh]

/-- Summing the net inflow over K minus D proves the price bound for
every subshore D that contains all positive requirements in K. -/
theorem Pruned.armprice (hz : Pruned tail head x r p z) {K D : Finset V}
    (hr : r ∉ K) (hd : D ⊆ K) (hs : ∀ i ∈ K, 0 < p i → i ∈ D)
    (hp : ∀ i, 0 ≤ p i) :
    boundary tail head z K ≤ 2 * outgoing head tail x K + outgoing tail head x D := by
  have hm : 0 ≤ ∑ i ∈ K \ D, (outgoing head tail z {i} - outgoing tail head z {i}) := by
    refine sum_nonneg fun i hi => sub_nonneg.mpr (hz.balance i ?_ ?_)
    · exact fun he => hr (he ▸ (mem_sdiff.mp hi).1)
    · exact le_antisymm (not_lt.mp (mt (hs i (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2)) (hp i)
  rw [sum_sdiff_eq_sub hd, cut_net, cut_net] at hm
  rw [boundary_eq]
  linarith only [hm, outgoing_mono hz.le head tail K, outgoing_mono hz.le tail head D,
    outgoing_nonneg hz.nonneg head tail D]

/-- Restored capacities for a family of root-free shores of eligible arms.
The `full` field states that only arcs crossing some eligible shore can change. -/
structure Retained (tail head : E → V) (x : E → ℝ) (r : V) (p : V → ℝ)
    (eligible : Finset V → Prop) (z : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ z e
  le : ∀ e, z e ≤ x e
  cut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, p v ≤ boundary tail head z S
  full : ∀ e, (∀ K, eligible K → (tail e ∈ K ↔ head e ∈ K)) → z e = x e
  price : ∀ K D, eligible K → r ∉ K → D ⊆ K → (∀ i ∈ K, 0 < p i → i ∈ D) →
    boundary tail head z K ≤ 2 * outgoing head tail x K + outgoing tail head x D

theorem restore [Fintype V] (hx : ∀ e, 0 ≤ x e) (hp : ∀ i, 0 ≤ p i)
    (H : Serves tail head x r p) (eligible : Finset V → Prop) :
    ∃ z, Retained tail head x r p eligible z := by
  classical
  obtain ⟨w, hw⟩ := prunedrow hx hp H
  let safe := fun e => ∀ K, eligible K → (tail e ∈ K ↔ head e ∈ K)
  let z := fun e => if safe e then x e else w e
  have hbox (e) : w e ≤ z e ∧ z e ≤ x e := by unfold z; split <;> simp [hw.le e]
  refine ⟨z,fun e => (hw.nonneg e).trans (hbox e).1,fun e => (hbox e).2,
    fun S hr v hv => (hw.cut S hr v hv).trans (boundary_mono (fun e => (hbox e).1) _ _ _),
    fun e h => ite_eq_left h,?_⟩
  intro K D he hr hd hs
  have hh : boundary tail head z K = boundary tail head w K := by
    apply sum_congr rfl
    intro e _
    unfold z
    by_cases h : safe e
    · simp [crosses, leaves, h K he]
    · simp [h]
  rw [hh]
  exact hw.armprice hr hd hs hp

/-- Submodularity of directed exit capacity. -/
lemma outgoing_submodular (hx : ∀ e, 0 ≤ x e) (tail head : E → V) (K R : Finset V) :
    outgoing tail head x (K ∩ R) + outgoing tail head x (K ∪ R) ≤
      outgoing tail head x K + outgoing tail head x R := by
  unfold outgoing
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hx _)
  by_cases h1 : tail e ∈ K <;> by_cases h2 : tail e ∈ R <;>
    by_cases h3 : head e ∈ K <;> by_cases h4 : head e ∈ R <;>
    simp [leaves, h1, h2, h3, h4]

/-- Charge an eligible arm using a light shore R enclosing its protected
vertices. The empty light shore covers an eligible arm avoiding the root. -/
theorem Retained.light_price {eligible : Finset V → Prop}
    (hz : Retained tail head x r p eligible z) (hx : ∀ e, 0 ≤ x e)
    {K R : Finset V} (he : eligible K) (hr : r ∉ K)
    (hR : ∀ i ∈ K, 0 < p i → i ∈ R) {s : ℝ} (hk : s ≤ outgoing tail head x K)
    (hu : s ≤ outgoing tail head x (K ∪ R)) :
    boundary tail head z K ≤ 2 * (boundary tail head x K - s) + outgoing tail head x R := by
  have h := hz.price K (K ∩ R) he hr inter_subset_left fun i hi hi' =>
    mem_inter.mpr ⟨hi,hR i hi hi'⟩
  rw [boundary_eq tail head x]
  linarith only [h, hk, hu, outgoing_submodular hx tail head K R]

end ForestBCR.Pruning
