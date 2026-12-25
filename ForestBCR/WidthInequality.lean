import ForestBCR.WidthContact

/-!
# Width inequality in a row

Summation over each probe's nested locations and then over probes
is justified by finite distributivity. The only deficit left is the
time integral of forward slack relative to the primary share.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Width Routing
open scoped Classical
variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]
    {H : Run V E D R} {r : R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}

def rowGap (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (r : R) := integrate L (fun A => ∑ U ∈ H.G.act A, H.directedGap (k A) r U)

lemma gap_integral (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (hs : H.Sync L) :
    ∑ r, H.rowGap k L r = integrate L (H.G.fCharge H.root H.x) := by
  unfold rowGap
  rw [← integrated_sum]
  apply integrate_on
  intro p hp
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he]
  exact H.directed_total t _

namespace Probes
variable {d : H.Probes k L r I J}

namespace Five
variable (f : d.Five c)

def At (f : d.Five c) (A : Finset E) (U : Finset V) (δ : I → ℝ) :=
  (∀ i, 0 ≤ δ i) ∧ (∑ i, δ i) ≤ H.directedGap (k A) r U ∧
  ∀ i ∈ d.served A U, ∀ y, y ≤ H.usableTotal k L r (d.name (d.idx i)) (d.v i) →
    (∀ z ∈ away (H.root r) U, y ≤ H.G.phi L (H.root r) z) →
    (d.baseLength i + y)*d.amt i ≤ d.target c i * d.amt i + f.paid i + d.len i * δ i

include f in
lemma all_locations (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) :
    ∃ δ : Finset E → Finset V → I → ℝ,
      ∀ t, ∀ U ∈ H.parts t, f.At (H.edges t) U (δ (H.edges t) U) := by
  have hex (A : Finset E) (U : Finset V) :
      ∃ δ, (∃ t, H.edges t = A ∧ U ∈ H.parts t) → f.At A U δ := by
    by_cases h : ∃ t, H.edges t = A ∧ U ∈ H.parts t
    · obtain ⟨t,rfl,hU⟩ := h
      obtain ⟨δ,hδ⟩ := f.shared hist hs ho hk hU
      exact ⟨δ,fun _ => hδ⟩
    exact ⟨fun _ => 0,fun h' => (h h').elim⟩
  choose δ hδ using hex
  exact ⟨δ,fun t U hU => hδ _ _ ⟨t,rfl,hU⟩⟩

def toll (d : H.Probes k L r I J) (δ : Finset E → Finset V → I → ℝ) (i : I) :=
  ∑ y ∈ d.slots i, observed L y.1 * δ y.1 y.2 i

lemma bill (hist : H.G.History x P c L) (hs : H.Sync L)
    {δ : Finset E → Finset V → I → ℝ}
    (hδ : ∀ t, ∀ U ∈ H.parts t, f.At (H.edges t) U (δ (H.edges t) U)) :
    ∑ i, toll d δ i ≤ H.rowGap k L r := by
  have he (i : I) : toll d δ i =
      integrate L (fun A => ∑ U, if (A,U) ∈ d.slots i then δ A U i else 0) :=
    H.location_sum k L r _ _ (fun A U => δ A U i)
  simp_rw [he]
  rw [← integrated_sum]
  apply hist.on_phases
  intro p hp
  obtain ⟨t,ht⟩ := hs.covers p hp
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_subset (subset_univ (H.G.act p.prior)) ?_).symm) ?_
  · intro U _ hn
    simp [slots,location_iff hs hp,hn]
  rw [← ht]
  apply sum_le_sum
  intro U hU
  have hh := hδ t U hU
  refine le_trans (sum_le_sum fun i _ => ?_) hh.2.1
  split
  · exact le_rfl
  · exact hh.1 i

lemma average (hist : H.G.History x P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    {δ : Finset E → Finset V → I → ℝ}
    (hδ : ∀ t, ∀ U ∈ H.parts t, f.At (H.edges t) U (δ (H.edges t) U)) (i) :
    (1-Params.h/2)*d.len i*d.amt i ≤ d.target c i * d.amt i + f.paid i +
      toll d δ i / Params.h := by
  refine location_window (i:=d.name (d.idx i)) (v:=d.v i)
    hist hs (fun A U => δ A U i) ?_ (d.live i) (d.amt_nn i)
    (f.root_end hist hs ho hk i) ?_
  · rintro ⟨A,U⟩ hU
    obtain ⟨t,ht,hu,_⟩ := at_location hU
    change H.edges t = A at ht
    subst A
    exact (hδ t U hu).1 i
  · rintro ⟨A,U⟩ hU
    obtain ⟨t,ht,hu,_⟩ := at_location hU
    change H.edges t = A at ht
    subst A
    exact (hδ t U hu).2.2 i (mem_filter.mpr ⟨mem_univ _,hU⟩)

end Five

variable (d : H.Probes k L r I J)

def work := ∑ i, d.level i * d.len i
def penalty := ∑ i, d.level i * d.err i
def reward (c : E → ℝ) := ∑ i, d.amt i * d.price c i

theorem inequality (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) :
    3/5*(1-Params.h/2)*d.work ≤ d.reward c + 5*H.rowBudget L r c + H.rowGap k L r / Params.h +
      3*(3/5)*d.penalty := by
  obtain ⟨f⟩ := d.five hist
  obtain ⟨δ,hδ⟩ := f.all_locations hist hs ho hk
  have he := sum_le_sum (s:=univ) (fun i _ => f.average hist hs ho hk hδ i)
  have he₁ (i) : (1-Params.h/2)*d.len i*d.amt i =
      3/5*(1-Params.h/2)*(d.level i*d.len i) := by unfold amt; ring
  have he₂ (i) : d.target c i * d.amt i =
      d.amt i * d.price c i + 3*(3/5)*(d.level i*d.err i) := by unfold target amt; ring
  simp only [he₁,he₂] at he
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at he
  have hbill := div_le_div_of_nonneg_right (f.bill hist hs hδ)
    (show 0 ≤ Params.h by norm_num [Params.h])
  unfold work reward penalty
  simp only [div_eq_mul_inv] at hbill ⊢
  linarith only [he,hbill,f.paid_total]

end Probes
end ForestBCR.Pruning.Run
end
