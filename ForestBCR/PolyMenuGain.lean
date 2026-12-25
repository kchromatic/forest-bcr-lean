import ForestBCR.PolyMenuProof

/-!
# The actual purchase earns the predicted center-trial benefit

For every finite list of proposed networks and every supplied law, this
is a polynomial-time deterministic realization of the expected gain.
Constructing the original weighted menu from the directed capacity
arrays remains a separate task.
-/
namespace ForestBCR.Poly
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section

section General
variable {V E D X : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {L : List (Phase V E)} {c : E → ℝ} {B : Finset E}

theorem menu_score (hc : ∀ i, 0 ≤ c i) (a : X → Finset E) (s : D → Option X)
    (hB : ∀ e, e ∈ B ↔ ∃ i, e ∈ paid a (s i)) :
    Centers.score (centerValue G c L a) id (linkValue G c L a) s ≤
      (∑ i, bid G c L i B) - price c B := by
  let T (i) := paid a (s i)
  have he : B = univ.biUnion T := by ext; simp [hB,T]
  have hb (j) : T j ⊆ B := fun e h => (hB e).mpr ⟨j,h⟩
  have item (i) : Centers.fixed (centerValue G c L a) i (s i) +
      Attach.best i (linkValue G c L a i) s ≤ bid G c L i B - price c (T i) := by
    cases h : s i with
    | some x =>
      have hu := bid_mono (G:=G) (c:=c) (L:=L) i (hb i)
      unfold T at hu ⊢
      rw [h] at hu
      simp only [Attach.best,h,reduceCtorEq,↓reduceIte,add_zero,Centers.fixed,paid,centerValue]
      exact sub_le_sub hu le_rfl
    | none =>
      simp only [T,Attach.best,h,↓reduceIte,Centers.fixed,paid,price,sum_empty,sub_zero,zero_add]
      apply Levels.highest_le (bid_nn ..)
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have hh := bid_mono (G:=G) (c:=c) (L:=L) i (hb j)
      unfold T at hh
      cases hj : s j with
      | none => exact bid_nn ..
      | some x =>
        rw [hj] at hh
        exact max_le hh (bid_nn ..)
  have hu : price c B ≤ ∑ i, price c (T i) := by
    rw [he];exact union_price (A:=T) hc univ
  unfold Centers.score
  rw [← sum_add_distrib]
  apply le_trans (sum_le_sum fun i _ => item i)
  rw [sum_sub_distrib]
  exact sub_le_sub le_rfl hu
end General

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) (l : List Mask) {L : List (Phase (Fin n) (Fin m))}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}

theorem computed_center_gain [Nonempty (Fin d)] (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L)
    (hist : G.History p.real.total ∅ (realWeights c) L)
    {w : ProbMatrix} {ν : Law (Fin d) (Option (Fin l.length))} (hd : Distribution w ν) :
    let _ := priorityOrder (request G c p) d
    H.Sync L →
    let F := edges m (centerPurchase (request G c p) l w)
    ν.exp (Centers.score (centerValue G (realWeights c) L (bundle m l)) id
      (linkValue G (realWeights c) L (bundle m l))) ≤
      2 * G.savedRank F L - price (realWeights c) F := by
  let _ := priorityOrder (request G c p) d
  intro _ hs
  obtain ⟨s,_,h,hB⟩ := centers_choice G c p l hc hw hd
  let B := chooseCenters (request G c p) l w
  have hm (e) : e ∈ edges m B ↔ ∃ i, e ∈ paid (bundle m l) (s i) := by
    unfold B
    rw [hB]
    simp only [mem_biUnion,mem_univ,true_and]
  exact h.trans ((menu_score (G:=G) (L:=L) hist.cost_nonneg (bundle m l) s hm).trans
    (computed_bids G c p B hg hc hw hist hs))

end
end ForestBCR.Poly
