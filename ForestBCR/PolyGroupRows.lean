import ForestBCR.PolyGroupBuy
import ForestBCR.RayTrial

/-! # Exact match of the generated block probabilities with the group law -/
namespace ForestBCR.Poly.RayChoice
open Network Finset Pruning Selection Params
open scoped Classical
noncomputable section

variable {n m d j : ℕ} {U : Type} [Fintype U]
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {l : Family} {g : U ≃ Fin l.length} {Q : U → Finset (Fin m)}

def code (d : ℕ) (g : U ≃ Fin j) : Fin d ⊕ U ≃ Fin (d+j) :=
  (Equiv.sumCongr (Equiv.refl _) g).trans finSumFinEquiv

variable [ord : LinearOrder (Fin d)] {F : H.Family U}

structure Encodes (F : H.Family U) (l : Family) (g : U ≃ Fin l.length)
    (Q : U → Finset (Fin m)) : Prop where
  row : ∀ i, (item l (g i).val).1.1.1 = (F.row i).val
  tag : ∀ i, (item l (g i).val).1.1.2 = (code d g (F.block i)).val
  labels : ∀ i u, Deletion.flagged (item l (g i).val).1.2 (stamp u) = true ↔ u ∈ F.labels i
  network : ∀ i, edges m (item l (g i).val).2.1 = Q i
  mass : ∀ i, ((item l (g i).val).2.2 : ℝ) = F.mass i

theorem Encodes.owner (h : Encodes F l g Q) (i : U) (u : Fin d) :
    (item l (g i).val).1.1.2 = u.val ↔ F.owner i = some u := by
  rw [h.tag]
  cases hx : F.owner i with
  | none =>
    simp [Run.Family.block,hx,code]
    omega
  | some y => simp [Run.Family.block,hx,code,Fin.val_inj]

attribute [local instance 5000] LinearOrder.toDecidableEq

theorem Encodes.weight (h : Encodes F l g Q) (x : Fin d ⊕ U) (i : U) :
    (RayChoice.weight l (code d g x).val (g i).val : ℝ) =
      F.groups.law.wt x (some i) := by
  simp only [RayChoice.weight,h.tag,decide_eq_true_eq,Fin.val_inj,EmbeddingLike.apply_eq_iff_eq,
    apply_ite Rat.cast,Rat.cast_zero,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,h.mass,
    Groups.law,Run.Family.groups,lists,α]
  congr 1

theorem Encodes.distribution (h : Encodes F l g Q) :
    GroupTrial.Weights (code d g) g (probabilities d l) F.groups.law := by
  refine ⟨by simp [probabilities],?_,?_⟩
  · intro x
    rw [weightRow,probabilities,List.map_range_eq_ofFn,List.getD_ofFn]
    simp only [List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sub,Rat.cast_one,Rat.cast_sum]
    rw [← Equiv.sum_comp g]
    simp only [h.weight,Groups.law,lists]
  intro x i
  rw [weightRow,probabilities,List.map_range_eq_ofFn,List.getD_ofFn]
  simp only [List.map_range_eq_ofFn,List.getD_ofFn,h.weight]

theorem Encodes.masks (h : Encodes F l g Q) (a : Request) :
    GroupTrial.masks g (table a l) m = Q := by
  funext i
  simp only [GroupTrial.masks,table,List.map_range_eq_ofFn,List.getD_ofFn,h.network]

end
end ForestBCR.Poly.RayChoice
