import ForestBCR.Ports

/-!
# A shared entry pays for the whole suffix starting at its tail
-/
noncomputable section
namespace ForestBCR
open scoped Classical
open Network Finset Pruning.Run Routing

variable {V E D : Type} [Fintype V] {G : Network V E D}
    {L : List (Phase V E)} {c x : E → ℝ} {S T P : Finset E}
    {v r : V} {A B : Finset (E ⊕ E)} {e : E ⊕ E}

theorem arc_price (hc : ∀ e, 0 ≤ c e) (A : Finset (E ⊕ E)) :
    price c (A.image und) ≤ price (arcCost c) A := by
  apply le_trans (sum_image_le_of_nonneg (f:=c) (g:=und) (s:=A) (fun u _ => hc u))
  exact le_of_eq (sum_congr rfl fun e _ => by cases e <;> rfl)

theorem Routing.Route.part (h : Route G.src G.dst r v A) (hs : A.image und ⊆ S) :
    G.part S v = G.part S r :=
  part_eq ((route_closed h hs (G.part_closed S r)).mpr (G.self_part S r))

theorem Network.arc_eq (h : und e ∈ S) : G.part S (G.src e) = G.part S (G.dst e) := by
  apply part_eq
  have ht := G.part_closed S (G.dst e) (und e) h
  have hv := G.self_part S (G.dst e)
  cases e with
  | inl a => exact ht.mpr hv
  | inr a => exact ht.mp hv

variable [Fintype E] [Fintype D]
omit [Fintype D] in
theorem Routing.Route.lower (h : Route G.src G.dst r v A)
    (hist : G.History x P c L) : G.phi L r v ≤ price (arcCost c) A := by
  have ht := h.telescope (G.phi L r)
  rw [phi_root,sub_zero] at ht
  rw [← ht]
  exact sum_le_sum fun e _ => sub_nonneg.mp (hist.toll_nn r e)

omit [Fintype D] in
theorem Routing.Route.prefix_cost (h : Route G.src G.dst r v A) (he : e ∈ A)
    (hist : G.History x P c L) :
    ∃ B, (∀ S : Finset E, B ⊆ S → G.part S v = G.part S (G.src e)) ∧
      price c B + G.phi L r (G.src e) ≤ price (arcCost c) A := by
  induction h with
  | stop => contradiction
  | @cons f Q tail nr fresh ih =>
    let _ : DecidableEq (E ⊕ E) := fun _ _ => Classical.propDecidable _
    rcases mem_insert.mp he with h|h
    · subst f
      exact ⟨∅,fun _ _ => rfl,by simpa [price] using
        (Route.cons tail nr fresh).lower hist⟩
    obtain ⟨B,hB,hc⟩ := ih h
    refine ⟨{und f} ∪ B,fun S hS => ?_,?_⟩
    · exact (Network.arc_eq (hS (mem_union_left _ (mem_singleton_self _)))).trans
        (hB S (subset_union_right.trans hS))
    have hh := price_union hist.cost_nonneg {und f} B
    have hu : price c {und f} = arcCost c f := by cases f <;> simp [price,arcCost,und]
    rw [hu] at hh
    unfold price at *
    rw [sum_insert (show f ∉ Q from fun h => fresh f h rfl)]
    linarith

variable [LinearOrder D] {i : D} {u w : V}
def Ends (G : Network V E D) (i : D) (u w : V) :=
  (u = G.first i ∧ w = G.second i) ∨ (w = G.first i ∧ u = G.second i)

omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem Ends.reach (h : Ends G i u w) (h1 : G.part S u = G.part S r)
    (h2 : G.part S w = G.part S r) : reaches G S i r := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h1,h2⟩
  · exact ⟨h2,h1⟩

omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem Network.cut_nn (G : Network V E D) (P : Finset E) (r v : V) : 0 ≤ G.cutDist P r v :=
  sum_nonneg fun _ _ => by unfold side; split <;> simp

theorem Ends.credit (h : Ends G i u w) (hist : G.History x P c L) (r : V) :
    rootCredit G L i r ≤ G.phi L r u + G.phi L r w := by
  induction hist with
  | done => simp [rootCredit,integrate,phi]
  | @next P c t e L ht _ _ _ ih =>
    have hh : 2 * earned G P i r ≤ G.cutDist P r u + G.cutDist P r w := by
      have hn : 0 ≤ G.missed P i r := by
        unfold missed
        split
        · exact sum_nonneg fun U _ => by unfold lost;split <;> simp
        · exact le_rfl
      by_cases hi : i ∈ G.separated P
      · have hz := live_price hi r
        unfold earned
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
      · simp only [earned,delay,hi,third,false_and,↓reduceIte]
        linarith [G.cut_nn P r u,G.cut_nn P r w]
    simp only [rootCredit,phi,integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith [mul_le_mul_of_nonneg_left hh ht]

theorem Ends.full (h : Ends G i u w) (hist : G.History x P c L)
    (ha : Route G.src G.dst r u A) (hb : Route G.src G.dst r w B) :
    rootCredit G L i r - price (arcCost c) B ≤ bid G c L i (A.image und) :=
  (sub_le_sub le_rfl (arc_price hist.cost_nonneg B)).trans (bid_offer
    (h.reach (ha.part subset_union_left) (hb.part subset_union_right)))

theorem Ends.shared {C : Finset (E ⊕ E)} (h : Ends G i u w) (hist : G.History x P c L)
    (ha : Route G.src G.dst r u A) (hb : Route G.src G.dst r w B)
    (hc : Route G.src G.dst r v C) (he : e ∈ B) (hf : e ∈ C) :
    rootCredit G L i r + G.phi L r (G.src e) - price (arcCost c) B ≤
      bid G c L i (C.image und) + (if u = v then 0 else price (arcCost c) A) := by
  obtain ⟨T,ht,hcost⟩ := hb.prefix_cost he hist
  obtain ⟨Y,hy,hY⟩ := hc.suffix hf
  have help (Z) (hZ : T ⊆ Z) (hz : C.image und ⊆ Z) : G.part Z w = G.part Z r :=
    (ht Z hZ).trans (hY.part ((image_mono _ hy).trans hz))
  split
  next heq =>
    subst v
    have hh := bid_offer (L:=L) (c:=c) (h.reach (hc.part subset_union_left)
      (help _ subset_union_right subset_union_left))
    linarith only [hh,hcost]
  next =>
    have hh := bid_offer (L:=L) (c:=c) (h.reach (ha.part (S:=C.image und ∪ (A.image und ∪ T))
      (subset_union_left.trans subset_union_right))
      (help _ (subset_union_right.trans subset_union_right) subset_union_left))
    linarith only [hh,hcost,price_union hist.cost_nonneg (A.image und) T,
      arc_price hist.cost_nonneg A]

end ForestBCR
