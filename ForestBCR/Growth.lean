import ForestBCR.Degree
import Mathlib.Tactic.Ring

/-!
# Growth and reverse deletion on finite labelled networks
A local-ratio proof. We do not assume integrality, connectedness, positive
costs, or simplicity. A set of free purchases is part of the input.
-/
noncomputable section
namespace ForestBCR
open scoped Classical
open Finset

variable {V E D : Type} {c : E → ℝ} {S R : Finset E}

theorem price_mono (hc : ∀ e, 0 ≤ c e) (h : S ⊆ R) :
    price c S ≤ price c R := sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hc e)

theorem price_union (hc : ∀ e, 0 ≤ c e) (S R : Finset E) :
    price c (S ∪ R) ≤ price c S + price c R := by
  have h : 0 ≤ ∑ e ∈ S ∩ R, c e := sum_nonneg fun e _ => hc e
  unfold price
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right h

def debit (c q : E → ℝ) (t : ℝ) (e : E) := c e - t * q e

theorem price_debit (c q : E → ℝ) (t : ℝ) (R : Finset E) :
    price (debit c q t) R = price c R - t * price q R := by
  simp [price,debit,sum_sub_distrib,mul_sum]

theorem budget_debit [Fintype E] (c x q : E → ℝ) (t : ℝ) :
    budget (debit c q t) x = budget c x - t * budget q x := by
  simp [budget,debit,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

/-- At the first event some edge with positive rate has just become free. -/
theorem first_event [Fintype E] (hc : ∀ e, 0 ≤ c e) {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e) (pos : ∃ e, 0 < q e) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ e, 0 ≤ debit c q t e) ∧ ∃ e, 0 < q e ∧ debit c q t e = 0 := by
  obtain ⟨e,he⟩ := pos
  obtain ⟨f,hf,hmin⟩ := exists_min_image (univ.filter (fun i => 0 < q i))
    (fun i => c i / q i) ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hp := (mem_filter.mp hf).2
  refine ⟨_,div_nonneg (hc f) hp.le,?_,f,hp,?_⟩
  · intro j
    apply sub_nonneg.mpr
    by_cases hj : 0 < q j
    · exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · rw [le_antisymm (not_lt.mp hj) (hq j),mul_zero]
      exact hc j
  · simp [debit,div_mul_cancel₀ _ hp.ne']

namespace Network
variable {G : Network V E D}

def extend (G : Network V E D) (S : Finset E) (c : E → ℝ) (b : ℝ) :=
  ∃ R, G.feasible (S ∪ R) ∧ price c R ≤ b

theorem extend.buy {b : ℝ} (h : G.extend S c b) (hc : ∀ e, 0 ≤ c e) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ price c S + b := by
  obtain ⟨R,hf,hb⟩ := h
  obtain ⟨F,hF,ht,hp⟩ := prune_cost hc hf
  exact ⟨F,hF,ht,hp.trans ((price_union hc S R).trans (by gcongr))⟩

theorem extend.free {b : ℝ} {e : E} (h : G.extend (insert e S) c b)
    (hc : ∀ j, 0 ≤ c j) (he : c e = 0) : G.extend S c b := by
  obtain ⟨R,hf,hb⟩ := h
  refine ⟨{e} ∪ R,?_,(price_union hc _ _).trans ?_⟩
  · simpa [union_left_comm,union_assoc] using hf
  · simpa [price,he] using hb

variable [Fintype V] {A : Finset (Finset V)}

theorem extend.charge {b r t : ℝ} (h : G.extend S (debit c (G.rate A) t) b)
    (hc : ∀ e, 0 ≤ debit c (G.rate A) t e) (ht : 0 ≤ t)
    (ha : A ⊆ G.parts S) (hs : G.act S ⊆ A)
    (hr : 0 ≤ r) (hk : 2 * (A.card:ℝ) - 2 ≤ r) :
    G.extend S c (b + t * r) := by
  obtain ⟨R,hf,hb⟩ := h
  obtain ⟨T,hts,hf',he⟩ := prune hf
  have hp := (price_mono hc hts).trans hb
  rw [price_debit] at hp
  have hi : price (G.rate A) T ≤ r := by
    rcases T.eq_empty_or_nonempty with h0|hne
    · simpa [price,h0] using hr
    · linarith [degree_bound hf' he ha hs hne]
  exact ⟨T,hf',by linarith [mul_le_mul_of_nonneg_left hi ht]⟩

theorem act_exists (h : ¬G.feasible S) : (G.act S).Nonempty := by
  rw [feasible_iff] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨_,mem_filter.mpr ⟨G.mem_parts S (G.first i),i,fun he =>
    hi (mem_part.mp (he.mp (G.self_part S _)))⟩⟩

variable [Fintype E] {x : E → ℝ}
omit [Fintype V] in
theorem rate_budget (G : Network V E D) (A : Finset (Finset V)) (x : E → ℝ) :
    budget (G.rate A) x = ∑ U ∈ A, G.load x U := by
  simp only [budget,rate,sum_mul,ite_mul,one_mul,zero_mul,load]
  rw [sum_comm]

omit [Fintype V] in
theorem covers.mono (h : G.covers S x) (hsub : S ⊆ R) : G.covers R x :=
  fun U hu => h U fun e he => hu e (hsub he)

theorem covers.pos (h : G.covers S x) (ha : A ⊆ G.parts S)
    (hs : G.act S ⊆ A) (hn : ¬G.feasible S) : ∃ e, 0 < G.rate A e := by
  obtain ⟨U,hu⟩ := act_exists hn
  have hl := h U (closed_of_part (ha (hs hu))) (mem_filter.mp hu).2
  by_contra! hzero
  have h0 : G.load x U = 0 := by
    refine sum_eq_zero fun e _ => ite_eq_right ?_
    exact fun hc => (not_lt_of_ge (hzero e)) (rate_pos (hs hu) hc)
  linarith

theorem covers.budget (h : G.covers S x) :
    ((G.act S).card:ℝ) ≤ ForestBCR.budget (G.rate (G.act S)) x := by
  rw [rate_budget]
  calc
    _ = ∑ _U ∈ G.act S, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun U hu =>
      h U (closed_of_part (mem_filter.mp hu).1) (mem_filter.mp hu).2

/-- Ordinary growth after any purchases. The active-count hypothesis
allows recording the finite-terminal correction in the same proof. -/
theorem ordinary {c : E → ℝ} {S : Finset E} {r : ℝ} (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e)
    (h : G.covers S x) (hr : 0 ≤ r)
    (cap : ∀ T : Finset E, S ⊆ T → 2 * ((G.act T).card : ℝ) - 2 ≤ r * (G.act T).card) :
    G.extend S c (r * budget c x) := by
  by_cases hn : G.feasible S
  · exact ⟨∅,by simpa,by
      simpa [price] using mul_nonneg hr
        (show 0 ≤ budget c x from sum_nonneg fun e _ => mul_nonneg (hc e) (hx e))⟩
  let A := G.act S
  have ha : A ⊆ G.parts S := filter_subset _ _
  obtain ⟨t,ht,hd,e,he,hfree⟩ := first_event hc (G.rate_nonneg A) (h.pos ha Subset.rfl hn)
  have heS : e ∉ S := fun hmem => he.ne' (rate_zero ha hmem)
  have sub : S ⊆ insert e S := subset_insert _ _
  have ih := ordinary hd hx (h.mono sub) hr (fun T hs => cap T (sub.trans hs))
  have hi := (ih.free hd hfree).charge hd ht ha Subset.rfl
    (mul_nonneg hr (Nat.cast_nonneg _)) (cap S Subset.rfl)
  obtain ⟨T,hT,hb⟩ := hi
  refine ⟨T,hT,hb.trans ?_⟩
  rw [budget_debit]
  change r * (budget c x - t * budget (G.rate (G.act S)) x) + t * (r * _) ≤ _
  linarith [mul_le_mul_of_nonneg_left h.budget (mul_nonneg hr ht)]
termination_by Fintype.card E - S.card
decreasing_by
  have hle := card_le_univ (insert e S)
  rw [card_insert_of_notMem heS] at hle ⊢
  omega

/-- The factor two guarantee includes the residual cut completion used
in the isolated-pair algorithm. -/
theorem ordinary_two (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e)
    (h : G.covers S x) : G.extend S c (2 * budget c x) :=
  ordinary hc hx h (by norm_num) fun T _ => by linarith
end Network
end ForestBCR
