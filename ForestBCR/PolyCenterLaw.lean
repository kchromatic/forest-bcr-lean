import ForestBCR.PolyMenuGain
import ForestBCR.RootEstimate

/-!
# Compressing the analytical path-indexed law to a finite menu

A mask may occur many times among the directed paths. The selection
score depends only on the masks. Group probabilities by menu index and
preserve the null option. The following identity uses only the indices
of paths assigned positive probability.
-/
namespace ForestBCR.Poly
open Network Finset Pruning Run Selection Window
open scoped Classical
noncomputable section

section Laws
variable {D X Y : Type} [Fintype X] [Fintype Y]

def transfer (μ : Law D X) (f : X → Y) : Law D Y where
  wt i y := ∑ x with f x = y, μ.wt i x
  nn i _ := sum_nonneg fun x _ => μ.nn i x
  total i := (sum_fiberwise univ f (μ.wt i)).trans (μ.total i)

variable [Fintype D] [DecidableEq D]

theorem transfer_prob (μ : Law D X) (f : X → Y) (s : D → Y) :
    (transfer μ f).prob s = ∑ t with f ∘ t = s, μ.prob t := by
  let h (i : D) (x : X) : ℝ := if f x = s i then 1 else 0
  have he (t : D → X) : (∏ i, h i (t i)) = if f ∘ t = s then 1 else 0 := by
    by_cases ht : f ∘ t = s
    · rw [ite_eq_left ht]
      exact prod_eq_one fun i _ => ite_eq_left (congrFun ht i)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    rw [ite_eq_right ht]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hc := μ.exp_prod h
  simp only [Law.exp,he,mul_ite,mul_one,mul_zero,← sum_filter] at hc
  rw [hc,Law.prob]
  exact prod_congr rfl fun i _ => by simp [transfer,h,sum_filter]

theorem transfer_exp (μ : Law D X) (f : X → Y) (g : (D → Y) → ℝ) :
    (transfer μ f).exp g = μ.exp (fun t => g (f ∘ t)) := by
  unfold Law.exp
  rw [← sum_fiberwise univ (fun t : D → X => f ∘ t)
    (fun t => μ.prob t * g (f ∘ t))]
  refine sum_congr rfl ?_
  intro s _
  rw [transfer_prob,sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

end Laws

section Scores
variable {V E D X Y : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    [Fintype X] [Fintype Y] (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))

def outcome (a : X → Finset E) :=
  Centers.score (centerValue G c L a) id (linkValue G c L a)

omit [Fintype X] [Fintype Y] in
theorem outcome_eq (a : X → Finset E) (b : Y → Finset E) (s : D → Option X)
    (f : X → Y) (hf : ∀ i x, s i = some x → b (f x) = a x) :
    outcome G c L b (Option.map f ∘ s) = outcome G c L a s := by
  unfold outcome Centers.score
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    cases h : s i with
    | none => simp [h,Centers.fixed]
    | some x => simp [h,Centers.fixed,centerValue,hf _ _ h]
  · refine sum_congr rfl ?_
    intro i _
    have he (j) : Attach.value (linkValue G c L b i) j ((Option.map f ∘ s) j) =
        Attach.value (linkValue G c L a i) j (s j) := by
      cases h : s j with
      | none => simp [h,Attach.value]
      | some x => simp [h,Attach.value,linkValue,hf _ _ h]
    unfold Attach.best
    simp only [he]
    simp

theorem outcome_transfer (μ : Law D (Option X)) (a : X → Finset E) (b : Y → Finset E)
    (f : X → Y) (hf : ∀ i x, 0 < μ.wt i (some x) → b (f x) = a x) :
    (transfer μ (Option.map f)).exp (outcome G c L b) = μ.exp (outcome G c L a) := by
  rw [transfer_exp,Law.exp,Law.exp]
  refine sum_congr rfl ?_
  intro s _
  by_cases h : μ.prob s = 0
  · simp [h]
  refine congrArg (μ.prob s * ·) (outcome_eq G c L a b s f ?_)
  intro i x hx
  have hi := prod_ne_zero_iff.mp h i (mem_univ _)
  rw [hx] at hi
  exact hf i _ (lt_of_le_of_ne (μ.nn i _) (Ne.symm hi))

omit [Fintype Y] in
theorem outcome_lower (a : X → Finset E) (d : Centers D X)
    (w : ∀ i, Attach.Witness d i) :
    Params.p * (∑ i, ∑ x, d.wt i x * (bid G c L i (a x) - price c (a x))) +
    Params.q * (∑ i, ∑ j ∈ univ.erase i, ∑ x, (w i).m j x * bid G c L i (a x)) ≤
      d.choose.exp (outcome G c L a) := by
  rw [outcome,Centers.expected,mul_sum,mul_sum]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_assoc _ _ _ |>.symm)
  · refine sum_le_sum fun i _ => ?_
    rw [← Attach.best_exp]
    simpa only [linkValue,id_eq,max_eq_left (bid_nn ..)] using
      Attach.lower (linkValue G c L a i) (w i)

end Scores

section ListBounds
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R} {L : List (Phase V E)}
    {c : E → ℝ}

def directedPath (z : R × AP E) := z.2.image und

theorem predicted_lower (hv : G.Valid root x) (d : Lists G root x)
    (Q : R → D → Finset E) :
    Params.p * agg (d.fixed c L) + Params.q * d.alt c L Q ≤
      (d.centers hv).choose.exp (outcome G c L directedPath) := by
  apply le_trans _ (outcome_lower G c L directedPath (d.centers hv) (d.witnesses hv Q))
  apply le_of_eq
  congr 2
  · unfold agg Lists.fixed
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, Lists.centers,directedPath]
  · unfold Lists.alt agg Lists.other
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, Lists.witnesses,directedPath]

theorem center_estimate (hist : G.History x.total ∅ c L) (hv : G.Valid root x)
    (ho : G.Ordered L) (d : Lists G root x) (hd : ∀ a ∈ L, d.outside a.prior) {t : ℝ}
    (ht : (d.centers hv).choose.exp (outcome G c L directedPath) ≤ t) :
    let s := G.stats root x c L
    (1 - Params.h / 2) * integrate L (G.Dphase root x) ≤ t / Params.q + s.F / Params.h +
      2 * (1 + Params.p / Params.q) * (s.F + s.excess) := by
  obtain ⟨Q,hQ⟩ := d.lower hist hv hd ho
  have hh := (predicted_lower hv d Q).trans ht
  have he := d.expense_bound hist hv ho
  have hn : 0 ≤ agg (d.fixed c L) + agg (d.expense c L) := by
    rw [← agg_add]
    refine sum_nonneg fun r _ => sum_nonneg fun i _ => ?_
    obtain ⟨f⟩ := d.coupons hist r i
    exact f.signs.2
  dsimp only
  change (1-Params.h/2) * integrate L (G.Dphase root x) ≤
    t / Params.q + integrate L (G.fCharge root x) / Params.h +
    2 * (1 + Params.p / Params.q) * (integrate L (G.fCharge root x) +
      (G.stats root x c L).excess)
  norm_num [Params.q,Params.p,Params.h] at hh hQ ⊢
  linarith only [hh,hQ,he,hn]

end ListBounds
end
end ForestBCR.Poly
