import ForestBCR.WidthProbe

/-!
# Width of a third endpoint: full estimate for a growth history

The only comparison purchase in the first theorem is the union of
greedily selected minimum-price connections on actual graph triples.
The last theorem specializes it to any upper bound on gains from all
physical purchases. There are no additional hypotheses about sampled
paths, width values or numerical witnesses.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Geometric
open Params (h)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t₀ : ℝ}

def workSteps (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) := (H.widthBands k).steps L

def penaltySteps (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) := ((H.badBands k).steps L).join (H.thirdBands.steps L)

lemma grid_work (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (H.workSteps k L).grid N t = ∑ r, H.rowWork k L r N t := by
  unfold workSteps Steps.grid sample rowWork sample
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum]
  exact congrArg (_ * ·) (width_level (mul_pos ht (pow_pos r_pos n)))

lemma grid_penalty (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (N : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (H.penaltySteps k L).grid N t = ∑ r, H.rowPenalty k L r N t := by
  unfold penaltySteps Steps.grid rowPenalty sample
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun n _ => ?_
  have hu : t*Geometric.r^n ≤ 1 :=
    (mul_le_of_le_one_right ht.le (pow_le_one₀ r_pos.le r_lt.le)).trans ht'
  rw [← mul_sum,Steps.level_join]
  have hb := bad_level (H:=H) (k:=k) (L:=L) hu
  have hd := third_level (H:=H) (L:=L) (t*Geometric.r^n)
  dsimp only at hb hd
  rw [hb,hd,← sum_add_distrib]
  rfl

section
variable [LinearOrder (Triple D)]

lemma offer_bound (_hist : H.G.History x P c L) (_hs : H.Sync L)
    (_hk : ∀ t, H.Primary t (k (H.edges t)))
    (ht : ∑ u ∈ H.picked k L c, (H.tripleTrial k L c).score u ≤ t₀)
    (w : Triple D → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ a, ∑ e with (H.tripleTrial k L c).uses e a, w e ≤ 3/4) :
    ∑ e, w e * H.offer k L c e ≤ 3/2*t₀ := by
  let d := H.tripleTrial k L c
  let z e := if 0 < d.score e then w e else 0
  have hz (e) : 0 ≤ z e := by unfold z; split; exact hw _; exact le_rfl
  have hc' (a) : ∑ e ∈ H.tests with d.uses e a, z e ≤ 3/4 := by
    refine le_trans ?_ (hc a)
    have hsub : H.tests.filter (fun e => d.uses e a) ⊆ univ.filter (fun e => d.uses e a) :=
      filter_subset_filter _ (subset_univ _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hw e))
    exact sum_le_sum fun e _ => by unfold z; split; exact le_rfl; exact hw _
  have he : ∑ e, w e * H.offer k L c e = ∑ e ∈ H.tests, z e * d.score e := by
    refine Eq.trans (sum_subset (subset_univ H.tests) ?_).symm ?_
    · intro e _ hn; simp [offer,hn]
    refine sum_congr rfl fun e he => ?_
    unfold offer
    rw [ite_eq_left he]
    change w e * max (d.score e) 0 = _
    by_cases h : 0 < d.score e
    · simp [max_eq_left h.le,z,h]
    · simp [max_eq_right (not_lt.mp h),z,h]
  rw [he]
  have ha := d.charge H.tests hz hc' H.tests.card le_rfl
  have hb : ∑ e ∈ d.greedy H.tests.card H.tests, d.score e ≤ t₀ :=
    ht
  linarith only [ha,hb]

theorem grid_estimate (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (ht : ∑ u ∈ H.picked k L c, (H.tripleTrial k L c).score u ≤ t₀)
    (N : ℕ) {t : ℝ} (h₁ : 0 < t) (h₂ : t ≤ 1) :
    let s := H.G.stats H.root H.x c L
    3/5*(1-h/2)*(H.workSteps k L).grid N t ≤
      3/2*t₀ + 5*s.excess + s.F/h + 3*(3/5)*(H.penaltySteps k L).grid N t := by
  choose w hw hc hb using fun r => probe_row hist hs ho hk r N h₁
  let a e := ∑ r, w r e
  have ha (j) : ∑ e with (H.tripleTrial k L c).uses e j, a e ≤ 3/4 := by
    unfold a
    rw [sum_comm]
    refine le_trans (sum_le_sum fun r _ => hc r j) ?_
    rw [← mul_sum,H.valid.mass,mul_one]
  have hg := offer_bound hist hs hk ht a (fun e => sum_nonneg fun r _ => hw r e) ha
  unfold a at hg
  simp only [sum_mul] at hg
  rw [sum_comm] at hg
  have hsum := sum_le_sum (s:=univ) (fun r _ => hb r)
  have he : ∑ r, H.rowBudget L r c = (H.G.stats H.root H.x c L).excess := hist.excess H.root
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at hsum
  rw [he,gap_integral _ _ _ hs] at hsum
  dsimp only
  rw [grid_work _ _ _ _ h₁,grid_penalty _ _ _ _ h₁ h₂]
  exact hsum.trans (add_le_add_left (add_le_add_left
    (add_le_add_left hg _) _) _)

/-- The width proposition, with the actual greedy trial as comparison. -/
theorem width_of_scores (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hn : 0 ≤ t₀) (ht : ∑ u ∈ H.picked k L c, (H.tripleTrial k L c).score u ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    (1-h/2)*H.widthTotal k L ≤
      5*Real.log 5/3*(3/2*t₀ + 5*s.excess + s.F/h) + 3*(s.F + H.thirdTotal L) := by
  obtain ⟨hf,hw,hk₀,hd,hl,_⟩ := hist.accounting H.valid
  have hx : 0 ≤ (H.G.stats H.root H.x c L).excess := by
    unfold Stats.excess Stats.J
    linarith only [hw,hk₀,hd,hl]
  refine Steps.width_bound (H.workSteps k L) (H.penaltySteps k L) (H.width_area k L)
    ?_ hn hx hf ?_
  · rw [penaltySteps,Steps.area_join,third_area]
    exact add_le_add_left (bad_area hist hs hk) _
  · intro N t h₁ h₂
    exact grid_estimate hist hs ho hk ht N (r_pos.trans h₁) h₂

/-- The width proposition, with the actual greedy trial as comparison. -/
theorem width_estimate (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hn : 0 ≤ t₀) (ht : let Q := H.buyTriples k L c
          2 * H.G.savedRank Q L - price c Q ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    (1-h/2)*H.widthTotal k L ≤
      5*Real.log 5/3*(3/2*t₀ + 5*s.excess + s.F/h) + 3*(s.F + H.thirdTotal L) := by
  exact width_of_scores hist hs ho hk hn ((triple_gain hist hs hk).trans ht)

end

/-- All-purchases form for the structural reduction. -/
theorem width_of_purchases (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hn : 0 ≤ t₀)
    (hall : ∀ S, 2 * H.G.savedRank S L - price c S ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    (1-h/2)*H.widthTotal k L ≤
      5*Real.log 5/3*(3/2*t₀ + 5*s.excess + s.F/h) + 3*(s.F + H.thirdTotal L) := by
  let := tripleOrder D
  exact width_estimate hist hs ho hk hn (hall _)

end ForestBCR.Pruning.Run
end
