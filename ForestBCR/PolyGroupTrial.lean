import ForestBCR.PolyGroupTerms

/-!
# Physical groups suffice to construct the entire deterministic trial

The binary machine computes the weight matrix and all objective
coefficients from the row, block, label masks, physical mask and mass
of each group. The specification requires only the group identities,
that the network connects its labels, and its individual cost bound.
It admits unused budget. Neither analytical upper bounds on group bills
nor the expected value of any score are inputs to the algorithm.
-/
namespace ForestBCR.Poly.RayChoice
open Network Finset Pruning Selection Params
open scoped Classical
noncomputable section

attribute [local instance 5000] LinearOrder.toDecidableEq

variable {n m d : ℕ} {U : Type} [Fintype U]
  (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  {l : Family} {g : U ≃ Fin l.length} {Q : U → Finset (Fin m)}
  {L : List (Phase (Fin n) (Fin m))}
  [ord : LinearOrder (Fin d)] {F : H.Family U}
  (ho : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (h : Encodes F l g Q) (hw : observe (clock (request G c p)) = phases L)
  (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))

include ho hg hx hr h hw hs hk

theorem coefficients_eq :
    GroupTrial.Entries (code d g) g (table (request G c p) l).1 F.groups
      (F.reward k L (price (realWeights c) ∘ Q)) (F.penalty k L) := by
  let a := request G c p
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    simp only [GroupTrial.block,table,List.map_range_eq_ofFn,List.getD_ofFn,h.tag]
    rfl
  · intro i
    simp only [table,List.map_range_eq_ofFn,List.getD_ofFn,net,Run.Family.reward,
      Function.comp_apply,Rat.cast_sub,show (request G c p).1.2 = List.ofFn c from rfl,
      score_price,h.network]
    refine congrArg (· - _) (integralSum_correct hw ?_)
    intro P hP
    obtain ⟨j,hj⟩ := hs.covers _ hP
    rw [← hj]
    exact earned_eq G c p ho hg hx hr h (hk j) _
  intro i j
  simp only [table,List.map_range_eq_ofFn,List.getD_ofFn,collision,Run.Family.penalty]
  refine integralSum_correct hw ?_
  intro P hP
  obtain ⟨q,hq⟩ := hs.covers _ hP
  rw [← hq]
  exact charge_eq G c p ho hg hx hr h (hk q) _ _

theorem prepared {cost : U → ℝ} (hc : ∀ i, H.connects (Q i) (F.tree i))
    (hprice : ∀ i, price (realWeights c) (Q i) ≤ cost i) :
    GroupTrial.Prepared (table (request G c p) l) F k L (realWeights c) cost := by
  have he := coefficients_eq G c p ho hg hx hr h hw hs hk
  have hw' : GroupTrial.Weights (code d g) g (table (request G c p) l).2.1 F.groups.law := by
    have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
    change GroupTrial.Weights _ _ (probabilities (request G c p).1.1.2.length l) _
    rw [len]
    exact h.distribution
  refine ⟨_,_,code d g,g,?_,hw',?_,?_⟩
  · rw [h.masks]
    exact he
  · rw [h.masks]
    exact hc
  rw [h.masks]
  exact hprice

end
end ForestBCR.Poly.RayChoice
