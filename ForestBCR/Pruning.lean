import ForestBCR.PruningChain
import Mathlib.Data.Fintype.Sum

/-!
Directed row pruning in Section 10. The labels of the arcs are arbitrary,
so two arcs with the same endpoints can have different capacities.
The algebraic dual and finite layer-cake bounds both work over the reals.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset
variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {tail head : E → V} {x : E → ℝ} {p : V → ℝ} {r : V}

/-- Total outgoing arc capacity. Swap tail and head for incoming capacity. -/
def outgoing (tail head : E → V) (x : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, leaves S (tail e) (head e) * x e

/-- Undirected cut capacity, preserving the original arc labels. -/
def boundary (tail head : E → V) (x : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, crosses S (tail e) (head e) * x e

omit [Fintype V] in
lemma boundary_eq (tail head : E → V) (x : E → ℝ) (S : Finset V) :
    boundary tail head x S = outgoing tail head x S + outgoing head tail x S := by
  simp only [boundary, crosses, add_mul, sum_add_distrib, outgoing]

/-- Every separately tested terminal can be served in this row. -/
def Serves (tail head : E → V) (x : E → ℝ) (r : V) (p : V → ℝ) : Prop :=
  ∀ S : Finset V, r ∉ S → ∀ v ∈ S, p v ≤ outgoing tail head x S

omit [Fintype V] in
lemma layer {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) {S : Finset V}
    (hs : ∀ i, i ∈ S ↔ 0 < f i) {a : ℝ} (ha : 0 ≤ a)
    (hmin : ∀ i ∈ S, a ≤ f i) (u v : V) :
    max (f u - f v) 0 = a * leaves S u v +
         max (max (f u - a) 0 - max (f v - a) 0) 0 := by
  by_cases hu : u ∈ S
  · have h1 := hmin _ hu
    by_cases hv : v ∈ S
    · have h2 := hmin _ hv
      simp [leaves, hu, hv, max_eq_left (sub_nonneg.mpr h1),
        max_eq_left (sub_nonneg.mpr h2)]
    · have h2 := le_antisymm (not_lt.mp (mt (hs v).mpr hv)) (hf _)
      simp [leaves, hu, hv, h2, max_eq_left (sub_nonneg.mpr h1), ha, hf]
  · have h1 := le_antisymm (not_lt.mp (mt (hs u).mpr hu)) (hf _)
    simp [leaves, hu, h1, ha, hf]

/-- Finite coarea bound. Peel off the smallest positive level, then
recur on the strictly smaller support. -/
theorem coarea (hx : ∀ e, 0 ≤ x e) (H : Serves tail head x r p)
    (v : V) {f : V → ℝ} (hf : ∀ u, 0 ≤ f u) (hr : f r = 0) :
    f v * p v ≤ ∑ e, max (f (tail e) - f (head e)) 0 * x e := by
  suffices ∀ S : Finset V, ∀ g : V → ℝ, (∀ i, i ∈ S ↔ 0 < g i) → (∀ i, 0 ≤ g i) → g r = 0 →
      g v * p v ≤ ∑ e, max (g (tail e) - g (head e)) 0 * x e from
    this (univ.filter fun i => 0 < f i) f (by simp) hf hr
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro g hs hg hg0
    by_cases hv : v ∈ S
    · obtain ⟨w, hw, hmin⟩ := S.exists_min_image g ⟨v,hv⟩
      have hw0 := (hs w).mp hw
      let g' := fun i => max (g i - g w) 0
      let T := univ.filter fun i => 0 < g' i
      have ht (i) : i ∈ T ↔ 0 < g' i := by simp [T]
      have hsub : T ⊂ S := by
        refine ssubset_def.mpr ⟨fun i hi => (hs i).mpr ?_, fun h => ?_⟩
        · have h := (ht i).mp hi
          exact hw0.trans (sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _)))
        · have h' := (ht w).mp (h hw)
          simp [g'] at h'
      have hi := ih T hsub g' ht (fun _ => le_max_right _ _) (by simp [g', hg0, hw0.le])
      have h0 : r ∉ S := by simp [hs, hg0]
      calc
        _ = g w * p v + g' v * p v := by
          unfold g'
          rw [max_eq_left (sub_nonneg.mpr (hmin _ hv))]
          ring
        _ ≤ g w * outgoing tail head x S + ∑ e, max (g' (tail e) - g' (head e)) 0 * x e :=
          add_le_add (mul_le_mul_of_nonneg_left (H S h0 _ hv) hw0.le) hi
        _ = _ := by
          rw [outgoing, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro e _
          rw [layer hg hs hw0.le hmin (tail e) (head e), add_mul, mul_assoc]
    · have hz := le_antisymm (not_lt.mp (mt (hs v).mpr hv)) (hg v)
      rw [hz, zero_mul]
      exact sum_nonneg fun e _ => mul_nonneg (le_max_right _ _) (hx e)

private lemma laminar_dual (hx : ∀ e, 0 ≤ x e) (H : Serves tail head x r p)
    {l : V → ℝ} (hl : ∀ i, 0 ≤ l i) (h0 : ∀ i, 0 < p i → l i = 0)
    {y : Finset V → ℝ} (hy : ∀ S, 0 ≤ y S) (hn : Nested y) :
    form (need p r) y ≤ ∑ e, max (length y (tail e) (head e) - l (tail e) + l (head e)) 0 * x e := by
  calc
    _ ≤ ∑ S, ∑ e, max (shifted y l S (tail e) - shifted y l S (head e)) 0 * x e := by
      apply sum_le_sum
      intro S _
      rcases le_or_gt (need p r S) 0 with hz|hz
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hy S) hz)
          (sum_nonneg fun e _ => mul_nonneg (le_max_right _ _) (hx e))
      obtain ⟨hr,v,hv,he⟩ := need_pos hz
      have hfix := shifted_fixed hy hn hl hv (h0 _ (he ▸ hz))
      have hc := coarea hx H v (shifted_nonneg hy l S) (shifted_zero y l hr)
      rw [hfix, ← he] at hc
      exact hc
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (shifted_ascent hy hn hl _ _) (hx e)

/-- Dual bound for arbitrary nonnegative cut and vertex multipliers. -/
theorem dual (hx : ∀ e, 0 ≤ x e) (hp : ∀ i, 0 ≤ p i) (H : Serves tail head x r p)
    {l : V → ℝ} (hl : ∀ i, 0 ≤ l i) (h0 : ∀ i, 0 < p i → l i = 0)
    {y : Finset V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    form (need p r) y ≤ ∑ e, max (length y (tail e) (head e) - l (tail e) + l (head e)) 0 * x e := by
  obtain ⟨z,hz,hn,hs,hh⟩ := uncross hp r hy
  refine hs.trans ((laminar_dual hx H hl h0 hz hn).trans ?_)
  apply sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (max_le_max (by linarith only [hh (tail e) (head e)]) le_rfl) (hx e)

/-- The signed incoming amount to a vertex on an arc. -/
def net (i u v : V) : ℝ := (if v = i then 1 else 0) - (if u = i then 1 else 0)

omit [Fintype V] in
lemma net_single (i u v : V) :
    net i u v = leaves {i} v u - leaves {i} u v := by
  by_cases hu : u = i <;> by_cases hv : v = i <;> simp [net, leaves, hu, hv]

lemma net_sum (l : V → ℝ) (u v : V) : (∑ i, l i * net i u v) = l v - l u := by
  simp [net, mul_sub, mul_ite, sum_sub_distrib]

/-- Linear constraints defining the pruned row. -/
structure Pruned (tail head : E → V) (x : E → ℝ) (r : V) (p : V → ℝ) (z : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ z e
  le : ∀ e, z e ≤ x e
  cut : ∀ S : Finset V, r ∉ S → ∀ v ∈ S, p v ≤ boundary tail head z S
  balance : ∀ i, i ≠ r → p i = 0 → outgoing tail head z {i} ≤ outgoing head tail z {i}

/-- The pruning lemma. Values of p at the root are irrelevant. -/
theorem prunedrow (hx : ∀ e, 0 ≤ x e) (hp : ∀ i, 0 ≤ p i) (H : Serves tail head x r p) :
    ∃ z, Pruned tail head x r p z := by
  let m := fun i => if i ≠ r ∧ p i = 0 then (1:ℝ) else 0
  let C : (Finset V ⊕ V) → E → ℝ :=
    Sum.elim (fun S e => crosses S (tail e) (head e))
      (fun i e => m i * net i (tail e) (head e))
  let b : (Finset V ⊕ V) → ℝ := Sum.elim (need p r) (fun _ => 0)
  suffices ∃ z ∈ Set.Icc (0 : E → ℝ) x, ∀ i, b i ≤ ∑ e, C i e * z e by
    obtain ⟨z,hz,h⟩ := this
    refine ⟨z,hz.1,hz.2,fun S hr v hv => (le_need hr hv).trans (h (.inl S)),?_⟩
    intro i hi hi0
    have hh := h (.inr i)
    change 0 ≤ ∑ e, m i * net i (tail e) (head e) * z e at hh
    simp only [m, hi, hi0, ne_eq, not_false_eq_true, and_self, ite_true, one_mul,
      net_single, sub_mul, sum_sub_distrib] at hh
    exact sub_nonneg.mp hh
  apply box_feasible x hx C b
  intro a ha
  let y := fun S => a (.inl S)
  let l := fun i => a (.inr i) * m i
  have hl (i) : 0 ≤ l i := mul_nonneg (ha _) (by unfold m; split <;> simp)
  have h0 (i) (hi : 0 < p i) : l i = 0 := by simp [l,m,hi.ne']
  have hy (S) : 0 ≤ y S := ha _
  let k := fun e => length y (tail e) (head e) - l (tail e) + l (head e)
  have hagg (e) : ∑ i, a i * C i e = k e := by
    rw [Fintype.sum_sum_type]
    change (∑ S, y S * crosses S (tail e) (head e)) +
      (∑ i, a (.inr i) * (m i * net i (tail e) (head e))) = _
    simp only [← mul_assoc]
    change length y (tail e) (head e) + (∑ i, l i * net i (tail e) (head e)) = k e
    rw [net_sum]
    unfold k
    ring
  let w := fun e => if 0 ≤ k e then x e else 0
  have hw (e) : 0 ≤ w e ∧ w e ≤ x e := by unfold w; split <;> simp [hx e]
  refine ⟨w,⟨fun e => (hw e).1,fun e => (hw e).2⟩,?_⟩
  calc
    _ = form (need p r) y := by
      rw [Fintype.sum_sum_type]
      simp [b, form, y]
    _ ≤ ∑ e, max (k e) 0 * x e := dual hx hp H hl h0 hy
    _ = ∑ e, (∑ i, a i * C i e) * w e := by
      apply sum_congr rfl
      intro e _
      rw [hagg]
      by_cases h : 0 ≤ k e
      · simp [w,h]
      · simp [w,h,max_eq_right (not_le.mp h).le]
    _ = _ := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

end ForestBCR.Pruning
