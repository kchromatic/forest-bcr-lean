import ForestBCR.Growth

/-! # The finite-terminal correction and the residual completion theorem -/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D}

def terminals [Fintype D] (G : Network V E D) :=
  univ.image G.first ∪ univ.image G.second

omit [Fintype E] in
theorem act_terminals [Fintype D] (G : Network V E D) (S : Finset E) :
    (G.act S).card ≤ G.terminals.card := by
  apply le_trans _ (card_image_le (s:=G.terminals) (f:=G.part S))
  apply card_le_card
  intro U hu
  obtain ⟨hp,i,hi⟩ := mem_filter.mp hu
  by_cases h : G.first i ∈ U
  · exact mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem G.first (mem_univ i)),
      (mem_part_iff_eq hp _).mp h⟩
  · have hs : G.second i ∈ U := by
      by_contra ht
      exact hi (iff_of_false h ht)
    exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem G.second (mem_univ i)),
      (mem_part_iff_eq hp _).mp hs⟩

omit [Fintype V] [Fintype E] in
theorem terminals_le [Fintype D] (G : Network V E D) :
    G.terminals.card ≤ 2 * Fintype.card D := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (card_univ.le))
    (card_image_le.trans (card_univ.le))

variable {c : E → ℝ} {S : Finset E} {x : E → ℝ}

theorem completion (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e)
    (h : G.covers S x) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ price c S + 2 * budget c x :=
  (ordinary_two hc hx h).buy hc

variable [Fintype R] {root : R → V} {p : Point E D R}

theorem Valid.two (h : G.Valid root p) (hc : ∀ e, 0 ≤ c e) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ 2 * budget c p.total := by
  simpa [price] using completion hc h.total_nonneg (h.project ∅)

/-- A sufficient regime for the manuscript's numerical constant, with arbitrary
real capacities and costs. This uses only the undirected relaxation. -/
theorem Valid.finite_terminals [Fintype D] (h : G.Valid root p) (hc : ∀ e, 0 ≤ c e)
    {k : ℝ} (hk : 1 ≤ k) (ht : G.terminals.card ≤ 2 * k) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ (2 - 1 / k) * budget c p.total := by
  have hp : 0 < k := by linarith
  have hr : 0 ≤ 2 - 1 / k := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hp]
    linarith
  have cap (T : Finset E) (_ : ∅ ⊆ T) :
      2 * ((G.act T).card : ℝ) - 2 ≤ (2 - 1 / k) * (G.act T).card := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (G.act_terminals T)
    have h' : (G.act T).card / k ≤ (2:ℝ) := (div_le_iff₀ hp).mpr (hh.trans ht)
    rw [sub_mul,div_mul_eq_mul_div,one_mul]
    linarith
  simpa [price] using (ordinary hc h.total_nonneg (h.project ∅) hr cap).buy hc

theorem Valid.small [Fintype D] (h : G.Valid root p) (hc : ∀ e, 0 ≤ c e)
    (ht : G.terminals.card ≤ 230000) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ (2 - 1 / 115000) * budget c p.total :=
  h.finite_terminals hc (by norm_num) (by norm_num; exact_mod_cast ht)

end ForestBCR.Network
