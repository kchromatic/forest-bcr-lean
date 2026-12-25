import ForestBCR.Priority
/-! # Actual costs of connecting demands -/
noncomputable section
namespace ForestBCR
open scoped Classical
open Finset
def und {E : Type} : E ⊕ E → E := Sum.elim id id
namespace Network
open Routing
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D}
    {S T P : Finset E} {L : List (Phase V E)} {c x : E → ℝ} {i : D}

omit [Fintype V] [Fintype E] in
theorem route_closed {r v : V} {A : Finset (E ⊕ E)} (h : Route G.src G.dst r v A)
    {U : Finset V} (hs : A.image und ⊆ S) (hc : G.closed S U) :
    v ∈ U ↔ r ∈ U := by
  induction h with
  | stop => rfl
  | @cons e A tail _ _ ih =>
    let _ : DecidableEq (E ⊕ E) := fun _ _ => Classical.propDecidable _
    have he := hs (mem_image_of_mem und (mem_insert_self e A))
    have hsub : A.image und ⊆ S := (image_mono _ (subset_insert e A)).trans hs
    apply Iff.trans _ (ih hsub)
    cases e with
    | inl a => exact hc _ he
    | inr a => exact (hc _ he).symm

def Shortest (G : Network V E D) (c : E → ℝ) (i : D) (S : Finset E) :=
  G.Path S (G.first i) (G.second i) ∧
  ∀ T, G.Path T (G.first i) (G.second i) → price c S ≤ price c T

theorem Valid.shortest [Fintype R] {root : R → V} {z : Point E D R} (h : G.Valid root z)
    (c : E → ℝ) (i : D) : ∃ S, G.Shortest c i S := by
  have hf : G.feasible univ := by
    intro U hc hs
    have hh := h.project univ U hc hs
    have hz : G.load z.total U = 0 :=
      sum_eq_zero fun e he => ite_eq_right (not_not.mpr (hc _ he))
    linarith
  let Q := univ.filter fun T => G.Path T (G.first i) (G.second i)
  obtain ⟨T,ht,hmin⟩ := exists_min_image Q (price c)
    ⟨univ,mem_filter.mpr ⟨mem_univ _,feasible_iff.mp hf i⟩⟩
  exact ⟨T,(mem_filter.mp ht).2,fun S hS => hmin _ (mem_filter.mpr ⟨mem_univ _,hS⟩)⟩

omit [Fintype E] in
theorem Shortest.via (h : G.Shortest c i S) (hc : ∀ e, 0 ≤ c e)
    {A B : Finset (E ⊕ E)} {r : V}
    (ha : Route G.src G.dst r (G.first i) A) (hb : Route G.src G.dst r (G.second i) B) :
    price c S ≤ price (arcCost c) A + price (arcCost c) B := by
  let Q := A.image und ∪ B.image und
  have hp := G.part_closed Q (G.first i)
  have he : G.Path Q (G.first i) (G.second i) :=
    mem_part.mp (((route_closed hb subset_union_right hp).trans
      (route_closed ha subset_union_left hp).symm).mpr (G.self_part _ _))
  apply (h.2 Q he).trans
  have hu (W : Finset (E ⊕ E)) : price c (W.image und) ≤ price (arcCost c) W := by
    apply le_trans (sum_image_le_of_nonneg (f:=c) (g:=und) (s:=W) (fun u _ => hc u))
    exact le_of_eq (sum_congr rfl fun e _ => by cases e <;> rfl)
  exact (price_union hc _ _).trans (add_le_add (hu A) (hu B))

variable [Fintype D] [LinearOrder D]
def meetTime (G : Network V E D) (L : List (Phase V E)) (i : D) :=
  integrate L (fun P => G.delay P i)

theorem connects_charge (hp : G.Path T (G.first i) (G.second i)) (P : Finset E) :
    2 * G.delay P i ≤ price (G.rate (G.growing x P)) T := by
  rw [degree_sum]
  have hn (U) : (0:ℝ) ≤ ((T.filter (G.crosses U)).card : ℝ) := Nat.cast_nonneg _
  by_cases hi : i ∈ G.separated P
  · have hh (U) (hu : U ∈ G.parts P) (hs : splits U (G.first i) (G.second i)) :
        U ∈ G.growing x P ∧ 1 ≤ ((T.filter (G.crosses U)).card : ℝ) := by
      refine ⟨G.growth_sub _ _ (mem_filter.mpr ⟨hu,i,hs⟩),?_⟩
      have hh : (T.filter (G.crosses U)).Nonempty := by
        by_contra hn
        refine hs (hp.stays _ ?_)
        intro e he
        by_contra hn'
        exact hn ⟨e,mem_filter.mpr ⟨he,hn'⟩⟩
      exact_mod_cast card_pos.mpr hh
    have hne := (mem_filter.mp hi).2
    have ha := G.mem_parts P (G.first i)
    have hb := G.mem_parts P (G.second i)
    obtain ⟨ha',h1⟩ := hh _ ha (by simp [splits,mem_part_iff_eq ha,Ne.symm hne])
    obtain ⟨hb',h2⟩ := hh _ hb (by simp [splits,mem_part_iff_eq hb,hne])
    have hsub : ({G.part P (G.first i), G.part P (G.second i)} : Finset (Finset V)) ⊆
        G.growing x P := by simpa [insert_subset_iff] using And.intro ha' hb'
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => hn U))
    rw [sum_pair hne, delay,ite_eq_left hi]
    linarith
  · rw [delay,ite_eq_right hi,mul_zero]
    exact sum_nonneg fun U _ => hn U

theorem History.distance (H : G.History x P c L)
    (hp : G.Path T (G.first i) (G.second i)) : 2 * G.meetTime L i ≤ price c T := by
  induction H with
  | @done P c hc =>
    simpa [meetTime,integrate] using (show 0 ≤ price c T from sum_nonneg fun e _ => hc e)
  | @next P c t e L ht _ _ _ ih =>
    rw [price_debit] at ih
    simp only [meetTime,integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith [mul_le_mul_of_nonneg_left (connects_charge (x:=x) hp P) ht]

omit [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] in
theorem average_pair {A : Type} [Fintype A] {u w : A → ℝ} (f : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) {d m : ℝ} (h1 : ∑ a, u a = m)
    (h2 : ∑ a, w a = m) (h : ∀ a b, u a ≠ 0 → w b ≠ 0 → d ≤ f a + f b) :
    d * m ≤ (∑ a, f a * u a) + ∑ b, f b * w b := by
  have hm : 0 ≤ m := h1 ▸ (sum_nonneg fun a _ => hu a)
  rcases hm.eq_or_lt with he|hp
  · have hh (a) : u a = 0 := le_antisymm ((single_le_sum (f:=u) (fun b _ => hu b) (mem_univ a)).trans
      (h1.trans he.symm).le) (hu a)
    have ht (a) : w a = 0 := le_antisymm ((single_le_sum (f:=w) (fun b _ => hw b) (mem_univ a)).trans
      (h2.trans he.symm).le) (hw a)
    simp [hh,ht,← he]
  apply le_of_mul_le_mul_right _ hp
  have hs (a) : d * u a * m ≤ f a * u a * m + (∑ b, f b * w b) * u a := by
    conv_lhs => rw [← h2,mul_sum]
    conv_rhs => lhs;rw [← h2,mul_sum]
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases hz : u a = 0
    · simp [hz]
    by_cases hb : w b = 0
    · simp [hb]
    linarith only [mul_le_mul_of_nonneg_right (h a b hz hb) (mul_nonneg (hu a) (hw b))]
  have hh := sum_le_sum (s:=univ) fun a _ => hs a
  rw [← sum_mul,← mul_sum,h1,sum_add_distrib,← sum_mul,← mul_sum,h1] at hh
  rwa [add_mul]

variable [Fintype R] {root : R → V} {z : Point E D R}

theorem Shortest.weighted (hc : ∀ e, 0 ≤ c e)
    {A : D → Finset E} (hs : ∀ i, G.Shortest c i (A i))
    {u w : R → D → Finset (E ⊕ E) → ℝ}
    (hu : ∀ r, Packing G.src G.dst (arcs z r) (root r) G.first (increment (share z r)) (u r))
    (hw : ∀ r, Packing G.src G.dst (arcs z r) (root r) G.second (increment (share z r)) (w r)) :
    ∑ i, price c (A i) * theta z i ≤ bill c u + bill c w := by
  simp only [theta,mul_sum,bill]
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact average_pair _ ((hu r).nn i) ((hw r).nn i) ((hu r).amount i) ((hw r).amount i)
    fun Q T hQ hT => (hs i).via hc ((hu r).support i Q hQ) ((hw r).support i T hT)


/-- Re-express the time integral of the stepwise maximum using the
owner weights and actual meeting times. -/
theorem Valid.max_identity (hv : G.Valid root z) (ho : G.Ordered L) :
    integrate L (G.maxCharge z) = ∑ i, 2 * G.meetTime L i * theta z i := by
  induction L with
  | nil => simp [meetTime,integrate]
  | cons p L ih =>
    have hp := hv.owner_max (ho p (List.mem_cons_self ..))
    have ht := ih (fun q hq => ho _ (List.mem_cons_of_mem _ hq))
    have h1 : G.maxCharge z p.prior = ∑ i, 2 * G.delay p.prior i * theta z i := by
      rw [← hp,ownerSum,sum_comm,mul_sum]
      apply sum_congr rfl
      intro i _
      simp [theta,mul_sum,mul_assoc]
    simp only [meetTime,integrate,List.map_cons,List.sum_cons] at ht ⊢
    rw [ht,h1,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

/-- The nonnegative weighted excess of demand-connection costs, with
nonprimary charges still on the left. -/
theorem History.spread (h : G.History z.total P c L)
    (hv : G.Valid root z) (ho : G.Ordered L)
    {A : D → Finset E} (hs : ∀ i, G.Shortest c i (A i)) :
    (∑ i, (price c (A i) - 2 * G.meetTime L i) * theta z i) +
        2 * integrate L (G.NEphase root z) ≤
      2 * integrate L (G.Dphase root z) + 2 * integrate L (G.fCharge root z) +
        2 * (G.stats root z c L).excess := by
  choose u hu using fun r => hv.owner_routes r G.first (fun i => Or.inl rfl)
  choose w hw using fun r => hv.owner_routes r G.second (fun i => Or.inr rfl)
  have hc := h.owner_cost hv ho hu hw
  have hh := Shortest.weighted h.cost_nonneg hs hu hw
  simp only [sub_mul,sum_sub_distrib]
  linarith [hv.max_identity ho]

end Network
end ForestBCR
