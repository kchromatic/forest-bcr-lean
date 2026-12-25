import ForestBCR.Register
import ForestBCR.Scaling

/-! # The multiplicative charge on the actual directed capacities -/
noncomputable section
namespace ForestBCR.Pruning.Run.Register
open Network Finset Restoration Params Segments Routing ForestBCR.Window ForestBCR.Subdivision Previous
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] (b : H.Register k L S J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (q : Rule) (z : Mesh E R)

def covered (j : J) (p : z.Cell) :=
  b.row j = p.1 ∧ mark hist (cap_pos (H:=H) (k:=k) (L:=L) (r:=p.1)) q (H.root p.1)
    p.2.1 (H.loc (b.label j)) (H.rayTime k L p.1 (b.label j)) (z p.1 p.2.1) p.2.2

def used (t : b.Tag) (p : z.Cell) :=
  if b.covered hist q z t.1 p ∧ p.2.1 ∈ b.path t then z.raw H.G L H.root c p else 0

omit [Fintype J] in
theorem used_nn (t : b.Tag) (p : z.Cell) : 0 ≤ b.used hist q z t p := by
  unfold used;split
  · exact z.raw_nonneg hist _ _
  exact le_rfl

theorem limit (j : J) (p : z.Cell) :
    (∑ t : b.Tag with t.1 = j, b.mass t * b.used hist q z t p) ≤
      z.allot H.G L H.root c H.x p := by
  by_cases hr : b.row j = p.1
  · have hh := b.one_cap j p.2.1
    rw [hr] at hh
    unfold Mesh.allot
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (z.raw_nonneg hist _ _))
    rw [← filter_filter,mul_sum]
    conv_rhs => rw [sum_filter]
    refine sum_le_sum fun t ht => ?_
    by_cases he : p.2.1 ∈ b.path t
    · rw [ite_eq_left he,mul_comm (b.mass t)]
      exact mul_le_mul_of_nonneg_right (by
        unfold used;split
        · exact le_rfl
        exact z.raw_nonneg hist _ _) (b.nn t)
    simp [used,he]
  apply le_trans _ (z.allot_nn hist H.valid p)
  exact (sum_eq_zero (fun t ht => by simp [used,covered,(mem_filter.mp ht).2,hr])).le

theorem discounts (j : J) (e : E ⊕ E) (t : ↥(z (b.row j) e).ticks) :
    (∏ i with i < j, (1 - if b.covered hist q z i ⟨b.row j,e,t⟩ then q.discount else 0)) =
    ∏ i ∈ (b.earlier j).active, (1 - if mark hist (cap_pos (H:=H) (k:=k) (L:=L) (r:=b.row j))
      q (H.root (b.row j)) e (H.loc (b.label i)) (H.rayTime k L (b.row j) (b.label i))
      (z (b.row j) e) t then q.discount else 0) := by
  let A := (b.earlier j).active
  have ha : A ⊆ univ.filter (· < j) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  rw [← prod_subset ha]
  · refine prod_congr rfl fun i hi => ?_
    simp only [covered,(mem_filter.mp hi).2.2,true_and]
  intro i hi he
  have hh : b.row i ≠ b.row j := fun h =>
    he (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,h⟩)
  simp [covered,hh]

theorem same (t : b.Tag) :
    (b.earlier t.1).amount hist hs ho hk q (z (b.row t.1)) (b.path t) =
    ∑ p, (∏ j with j < t.1, (1 - if b.covered hist q z j p then q.discount else 0)) *
      b.used hist q z t p := by
  rw [Fintype.sum_sigma,sum_eq_single (b.row t.1)]
  · rw [Fintype.sum_sigma]
    unfold Previous.amount
    refine Eq.trans ?_ (sum_subset (subset_univ (b.path t)) ?_)
    · refine sum_congr rfl fun e he => ?_
      rw [← sum_coe_sort]
      refine sum_congr rfl fun v _ => ?_
      rw [b.discounts hist q z]
      simp only [used,covered,he,true_and,and_true,Mesh.raw,Subdivision.rate,
        prior,earlier,mul_ite,mul_zero]
      rfl
    · intro e _ he;apply sum_eq_zero
      intro v _;simp [used,he]
  · intro r _ h
    apply sum_eq_zero
    intro p _;simp [used,covered,h.symm]
  · simp

theorem account {w : b.Tag → ℝ} (hn : ∀ t, 0 ≤ w t)
    (hd : ∀ t, w t ≤ (b.earlier t.1).amount hist hs ho hk q (z (b.row t.1)) (b.path t)) :
    ∃ a : Account J b.Tag z.Cell q.discount b.mass w,
      ∑ p, a.c p = (H.G.stats H.root H.x c L).excess := by
  obtain ⟨a,ha,_⟩ := Account.scale (J:=J) (E:=z.Cell) (T:=b.Tag) (used:=b.used hist q z) (mass:=b.mass) (charge:=w) (c:=z.allot H.G L H.root c H.x) b.nn hn (z.allot_nn hist H.valid)
    (b.used_nn hist q z) (label:=fun t => t.1) (covered:=b.covered hist q z)
    (fun t p h => by simp [used,h]) (b.limit hist q z)
    (p:=q.discount) (fun t => (hd t).trans_eq (b.same hist hs ho hk q z t))
  exact ⟨a,by rw [ha,z.total hist H.root]⟩
end ForestBCR.Pruning.Run.Register
