import ForestBCR.RayMachine
import ForestBCR.Groups

/-!
# Table semantics and product laws on the actual finite block types

The choice of indices is arbitrary. This allows group names to remain
the original purchase records in the mathematical proof.
-/

noncomputable section
namespace ForestBCR.Poly.GroupTrial
open Selection Finset
open scoped Classical
variable {D G : Type} [Fintype D] [Fintype G] [DecidableEq D]
    {d n : ℕ} {l : D ≃ Fin d} {r : G ≃ Fin n} {a : Table} {m : ProbMatrix}
    {μ : Law D (Option G)} {u : Groups D G} {b : G → ℝ} {e : G → G → ℝ}

def encode (r : G ≃ Fin n) (x : Option G) := col (x.map r)

structure Weights (l : D ≃ Fin d) (r : G ≃ Fin n) (m : ProbMatrix) (μ : Law D (Option G)) : Prop where
  len : m.length = d
  null : ∀ i, ((weightRow m (l i).val).1 : ℝ) = μ.wt i none
  value : ∀ i j, ((weightRow m (l i).val).2.getD (r j).val 0 : ℝ) = μ.wt i (some j)

omit [Fintype D] [DecidableEq D] in
lemma Weights.probAt (h : Weights l r m μ) (i : D) (x : Option G) :
    (Poly.probAt m (l i).val (encode r x) : ℝ) = μ.wt i x := by
  cases x with
  | none => exact h.null i
  | some j => exact h.value i j

omit [Fintype D] in
lemma Weights.update (h : Weights l r m μ) (i : D) (x : Option G) :
    Weights l r (m.set (l i).val (pointRow n (encode r x))) (μ.fix i x) := by
  have he (j : D) (s) : weightRow (m.set (l i).val s) (l j).val =
      if j = i then s else weightRow m (l j).val := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl,weightRow,List.getD_set_self (by rw [h.len];exact (l i).isLt)]
    rw [ite_eq_right hj]
    simp only [weightRow,List.getD_eq_getElem?_getD,List.getElem?_set_ne (Fin.val_ne_of_ne
      (Ne.symm (l.injective.ne hj)))]
  refine ⟨by rw [List.length_set,h.len],?_,?_⟩
  · intro j
    rw [he,Law.fix]
    by_cases hj : j = i
    · cases x <;> simp [hj,pointRow,bitRat,encode,col]
    · simp [hj,h.null]
  · intro j y
    rw [he,Law.fix]
    by_cases hj : j = i
    · simp only [hj,ite_true]
      simp only [pointRow,List.map_range_eq_ofFn,List.getD_ofFn,bitRat,decide_eq_true_eq]
      cases x <;> simp [encode,col,Fin.val_inj,apply_ite Rat.cast]
    · simp only [hj,ite_false,h.value]

def objective (u : Groups D G) (b : G → ℝ) (e : G → G → ℝ) (s : D → Option G) :=
  (∑ i, b i * u.chosen i s) -
    ∑ i, ∑ j, e i j * (if i=j then 0 else u.chosen i s * u.chosen j s)

structure Entries (l : D ≃ Fin d) (r : G ≃ Fin n) (a : Table)
    (u : Groups D G) (b : G → ℝ) (e : G → G → ℝ) : Prop where
  cols : a.1 = n
  key : ∀ i, block a (r i).val = (l (u.block i)).val
  reward : ∀ i, (a.2.2.1.getD (r i).val 0 : ℝ) = b i
  debit : ∀ i j, ((a.2.2.2.getD (r i).val []).getD (r j).val 0 : ℝ) = e i j

omit [Fintype D] in
lemma single_eq (hm : Weights l r m μ) (ha : Entries l r a u b e) (i : G) :
    (prob m a (r i).val : ℝ) = μ.wt (u.block i) (some i) := by
  rw [prob,ha.key,hm.value]

omit [Fintype D] in
lemma pair_eq (hm : Weights l r m μ) (ha : Entries l r a u b e) (i j : G) :
    (pair m a (r i).val (r j).val : ℝ) = u.joint μ i j := by
  simp only [pair,ha.key,Fin.val_inj,Equiv.apply_eq_iff_eq,decide_eq_true_eq,
    apply_ite Rat.cast,Rat.cast_zero,Rat.cast_mul,single_eq hm ha,Groups.joint]

theorem expected_eq (hm : Weights l r m μ) (ha : Entries l r a u b e) :
    (expected m a : ℝ) = μ.exp (objective u b e) := by
  simp only [expected,Rat.cast_sub,ha.cols,List.map_range_eq_ofFn,List.sum_ofFn,
    Rat.cast_sum,Rat.cast_mul]
  unfold objective
  rw [Law.exp_sub,Law.exp_sum,Law.exp_sum]
  congr 1
  · apply (Fintype.sum_equiv r.symm _ _ ?_)
    intro i
    obtain ⟨j,rfl⟩ := r.surjective i
    rw [Equiv.symm_apply_apply,Law.exp_mul,Groups.one,ha.reward,single_eq hm ha]
  · apply (Fintype.sum_equiv r.symm _ _ ?_)
    intro i
    obtain ⟨x,rfl⟩ := r.surjective i
    rw [Equiv.symm_apply_apply,Law.exp_sum]
    apply (Fintype.sum_equiv r.symm _ _ ?_)
    intro j
    obtain ⟨y,rfl⟩ := r.surjective j
    rw [Equiv.symm_apply_apply,Law.exp_mul,Groups.two,ha.debit,pair_eq hm ha]

end ForestBCR.Poly.GroupTrial
end

