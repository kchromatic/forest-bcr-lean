import ForestBCR.PruningMarked
import ForestBCR.Owners

/-!
Directed minimum cut with one injection per light part. Its value pays
for covering the light parts, up to directed forward slack. The proof
uses only submodularity and the feasible row, not a flow decomposition.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i j : D} {t : ℕ} {r : R}
    {U W S : Finset V} {k : Finset V → D} {P : Finset E}

def directedGap (H : Run V E D R) (k : Finset V → D) (r : R) (U : Finset V) :=
  H.G.toward H.root H.x U r - H.x.p (k U) r

def low (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (U : Finset V) :=
  H.root r ∉ U ∧ H.x.p (k U) r ≤ a

def injection (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (S U : Finset V) :=
  if H.low k r a U ∧ ¬∃ b, H.tip (k U) b ∈ U ∩ S then H.x.p (k U) r else 0

def sourceValue (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (P : Finset E)
    (S : Finset V) :=
  outgoing H.tail H.head (H.arc r) S + ∑ U ∈ H.G.act P, H.injection k r a S U

def validShores (H : Run V E D R) (r : R) := univ.filter fun S : Finset V => H.root r ∉ S

omit [Fintype D] [LinearOrder D] in
lemma shores_nonempty (H : Run V E D R) (r : R) : (H.validShores r).Nonempty :=
  ⟨∅,by simp [validShores]⟩

def sourceCut (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (P : Finset E) :=
  ((H.validShores r).exists_min_image (H.sourceValue k r a P) (H.shores_nonempty r)).choose

def g (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (P : Finset E) :=
  H.sourceValue k r a P (H.sourceCut k r a P)

omit [Fintype D] [LinearOrder D] in
lemma g_min (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (P : Finset E) :
    H.root r ∉ H.sourceCut k r a P ∧ ∀ S, H.root r ∉ S →
      H.g k r a P ≤ H.sourceValue k r a P S := by
  obtain ⟨hh,he⟩ :=
    ((H.validShores r).exists_min_image (H.sourceValue k r a P) (H.shores_nonempty r)).choose_spec
  exact ⟨(mem_filter.mp hh).2,fun S h => he S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

omit [Fintype D] in
lemma Primary.directedGap (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    0 ≤ H.directedGap k r U :=
  sub_nonneg.mpr (H.valid.fwd_opposite
    (Network.split_opposite ((hk.live U hu).split (hk.arm U hu)) _))

omit [Fintype D] [LinearOrder D] in
lemma injection_nn (H : Run V E D R) (k : Finset V → D) (r : R) (a : ℝ) (S U : Finset V) :
    0 ≤ H.injection k r a S U := by
  unfold injection
  split
  · exact H.valid.p _ _
  · exact le_rfl

omit [Fintype D] [LinearOrder D] in
lemma augment_light {a : ℝ} (hl : H.low k r a U) (hs : S ⊆ W) (hw : H.root r ∉ W) :
    outgoing H.tail H.head (H.arc r) (W ∪ U) ≤ outgoing H.tail H.head (H.arc r) W +
      (H.injection k r a S U + H.directedGap k r U) := by
  have hh := outgoing_submodular (H.arc_nonneg r) H.tail H.head W U
  have he : H.G.toward H.root H.x U r = outgoing H.tail H.head (H.arc r) U := by
    rw [exit_eq,Network.toward,ite_eq_right hl.1]
  rw [directedGap,he]
  by_cases h : ∃ b, H.tip (k U) b ∈ U ∩ S
  · obtain ⟨b,hb⟩ := h
    have hdir := directed (H:=H) (S:=W ∩ U) r
      (fun hr => hw (mem_inter.mp hr).1)
      (mem_inter.mpr ⟨hs (mem_inter.mp hb).2,(mem_inter.mp hb).1⟩)
    linarith only [hh,hdir,H.injection_nn k r a S U]
  rw [injection,ite_eq_left ⟨hl,h⟩]
  linarith only [hh,outgoing_nonneg (H.arc_nonneg r) H.tail H.head (W ∩ U)]

omit [Fintype D] in
lemma cover_low (hk : H.Primary t k) (a : ℝ) (hs : H.root r ∉ S)
    (F : Finset (Finset V)) (hf : F ⊆ H.parts t) :
    ∃ W, H.root r ∉ W ∧ S ⊆ W ∧ (∀ U ∈ F, H.low k r a U → U ⊆ W) ∧
      outgoing H.tail H.head (H.arc r) W ≤ outgoing H.tail H.head (H.arc r) S +
        ∑ U ∈ F, (H.injection k r a S U + H.directedGap k r U) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨S,hs,Subset.rfl,by simp,by simp⟩
  | @insert U F hu ih =>
    obtain ⟨hu',hf'⟩ := insert_subset_iff.mp hf
    obtain ⟨W,hw,hm,hc,hb⟩ := ih hf'
    rw [sum_insert hu]
    by_cases h : H.low k r a U
    · refine ⟨W ∪ U,by simp [hw,h.1],hm.trans subset_union_left,?_,?_⟩
      · intro B hB hL
        rcases mem_insert.mp hB with he|he
        · subst B; exact subset_union_right
        exact (hc _ he hL).trans subset_union_left
      linarith only [hb,augment_light h hm hw]
    refine ⟨W,hw,hm,?_,?_⟩
    · intro B hB hL
      exact hc _ ((mem_insert.mp hB).resolve_left (fun he => h (he ▸ hL))) hL
    linarith only [hb,H.injection_nn k r a S U,hk.directedGap hu' r]

omit [Fintype D] [LinearOrder D] in
lemma cover_extra (hs : H.root r ∉ S) (F : Finset (Finset V)) :
    ∃ W, H.root r ∉ W ∧ S ⊆ W ∧ (∀ U ∈ F, H.root r ∉ U → U ⊆ W) ∧
      outgoing H.tail H.head (H.arc r) W ≤ outgoing H.tail H.head (H.arc r) S +
        ∑ U ∈ F, H.q r U := by
  induction F using Finset.induction_on with
  | empty => exact ⟨S,hs,Subset.rfl,by simp,by simp⟩
  | @insert U F hu ih =>
    obtain ⟨W,hw,hm,hc,hb⟩ := ih
    rw [sum_insert hu]
    by_cases h : H.root r ∉ U
    · refine ⟨W ∪ U,by simp [hw,h],hm.trans subset_union_left,?_,?_⟩
      · intro B hB hL
        rcases mem_insert.mp hB with he|he
        · subst B; exact subset_union_right
        exact (hc _ he hL).trans subset_union_left
      rw [← boundary_eq_q, boundary_eq]
      linarith only [hb,outgoing_submodular (H.arc_nonneg r) H.tail H.head W U,
        outgoing_nonneg (H.arc_nonneg r) H.tail H.head (W ∩ U),
        outgoing_nonneg (H.arc_nonneg r) H.head H.tail U]
    refine ⟨W,hw,hm,?_,?_⟩
    · intro B hB hL
      exact hc _ ((mem_insert.mp hB).resolve_left (fun he => h (he ▸ hL))) hL
    linarith only [hb,H.q_nonneg r U]

def growing (H : Run V E D R) : Prop :=
  ∀ t U, H.active t U → U ∈ H.G.growing H.x.total (H.edges t)

/-- The light-shore estimate using the actual minimum value of a
source cut. Summing the last two terms gives F and K + Dn. -/
theorem light (hk : H.Primary t k) (hg : H.growing) (r) :
    ∃ Y, H.LightCover t k r Y ∧
    outgoing H.tail H.head (H.arc r) Y ≤ H.g k r (H.width t k r) (H.edges t) +
      (∑ U ∈ H.parts t, H.directedGap k r U) +
      ∑ U ∈ H.G.extra H.x (H.edges t), H.q r U := by
  let a := H.width t k r
  let P := H.edges t
  obtain ⟨S,hs,_,hc,hb⟩ := cover_low hk a (H.g_min k r a P).1 (H.parts t) Subset.rfl
  obtain ⟨W,hw,hm,hf,he⟩ := cover_extra hs (H.G.extra H.x P)
  refine ⟨W,⟨hw,?_⟩,?_⟩
  · intro v hv hact hh
    by_cases h : H.block t v ∈ H.parts t
    · exact hm (hc _ h ⟨hv,hh h⟩ (H.self _ _))
    exact hf _ (mem_sdiff.mpr ⟨hg t _ hact,h⟩) hv (H.self _ _)
  rw [sum_add_distrib] at hb
  change _ ≤ H.g k r a P + (∑ U ∈ H.parts t, H.directedGap k r U) +
      ∑ U ∈ H.G.extra H.x P, H.q r U
  unfold g sourceValue
  unfold parts at hb ⊢
  unfold P at *
  linarith only [hb,he]

def phaseP (H : Run V E D R) (k : Finset V → D) (P : Finset E) :=
  ∑ r, peak (fun U => base (Network.share H.x r) (k U)) (H.G.act P)

def phaseG (H : Run V E D R) (k : Finset V → D) (P : Finset E) :=
  ∑ r, H.g k r (peak (fun U => base (Network.share H.x r) (k U)) (H.G.act P)) P

def unbought (H : Run V E D R) (k : Finset V → D) (P : Finset E) :=
  ∑ U ∈ H.G.act P, H.free (k U)

omit [Fintype D] [LinearOrder D] in
lemma slack_total (H : Run V E D R) (t) :
    (∑ U ∈ H.parts t, H.slack U) =
      H.G.fCharge H.root H.x (H.edges t) + H.G.wCharge H.root H.x (H.edges t) := by
  have he (U) : ∑ r, H.q r U = H.G.load H.x.total U := Network.rows H.G H.x U
  simp only [parts,slack,he, Network.fCharge,
    Network.wCharge, Network.back, sum_sub_distrib]
  ring

omit [Fintype D] [LinearOrder D] in
lemma loose_total (H : Run V E D R) (t) (k : Finset V → D) :
    (∑ r, H.sumLoose t k r) = ∑ U ∈ H.parts t, H.slack U := by
  unfold sumLoose
  rw [sum_comm]
  exact sum_congr rfl fun U _ => by simp [loose,slack,sum_sub_distrib,H.valid.mass]

omit [Fintype D] [LinearOrder D] in
lemma directed_total (H : Run V E D R) (t) (k : Finset V → D) :
    (∑ r, ∑ U ∈ H.parts t, H.directedGap k r U) = H.G.fCharge H.root H.x (H.edges t) := by
  rw [sum_comm]
  exact sum_congr rfl fun U _ => by simp [directedGap,Network.forward,sum_sub_distrib,H.valid.mass]

omit [Fintype D] [LinearOrder D] in
lemma extra_total (H : Run V E D R) (P) :
    (∑ r, ∑ U ∈ H.G.extra H.x P, H.q r U) =
      H.G.kCharge H.x P + H.G.nCharge H.x P := by
  rw [sum_comm]
  have he (U) : ∑ r, H.q r U = H.G.load H.x.total U := Network.rows H.G H.x U
  simp only [he,Network.kCharge,Network.nCharge,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  ring

lemma due_total (hk : H.Primary t k) (hθ : ∀ i, H.owner i = Network.theta H.x i) :
    ∑ r, H.due t k r ≤ 5/2 * H.phaseP k (H.edges t) +
      (10+2/(3/40)) * (H.G.fCharge H.root H.x (H.edges t) + H.G.wCharge H.root H.x (H.edges t)) +
      3/20 * H.unbought k (H.edges t) := by
  have hh := sum_le_sum (s:=H.parts t) fun _ hu => hk.ticket_total hθ hu
  rw [sum_comm, sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  rw [← slack_total]
  unfold due
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,loose_total]
  change 5/2 * H.phaseP k (H.edges t) + 5 * (∑ U ∈ H.parts t, H.slack U) +
      (∑ r, ∑ U ∈ H.parts t, H.ticket t k r U) ≤ _ + 3/20 * ∑ U ∈ H.parts t, H.free (k U)
  linarith only [hh]

theorem retained_phase (hk : H.Primary t k) (hg : H.growing)
    (hθ : ∀ i, H.owner i = Network.theta H.x i) {z : R → E ⊕ E → ℝ}
    (hz : ∀ r, H.Row r (z r)) :
    budget (H.G.rate (H.G.act (H.edges t))) (kept z) ≤
      budget (H.G.rate (H.G.act (H.edges t))) H.x.total - H.G.maxCharge H.x (H.edges t) +
      5/2 * H.phaseP k (H.edges t) +
      (10+2/(3/40)) * (H.G.fCharge H.root H.x (H.edges t) + H.G.wCharge H.root H.x (H.edges t)) +
      H.phaseG k (H.edges t) + H.G.fCharge H.root H.x (H.edges t) +
      H.G.kCharge H.x (H.edges t) + H.G.nCharge H.x (H.edges t) +
      3/20 * H.unbought k (H.edges t) := by
  choose Y hc hy using fun r => light hk hg r
  have hh := sum_le_sum (s:=univ) fun r _ => row_price hk hθ (hz r) (hc r)
  have he := sum_le_sum (s:=univ) fun r _ => hy r
  rw [sum_add_distrib,sum_add_distrib,directed_total,extra_total] at he
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at hh
  rw [Network.rate_budget,Network.rate_budget]
  have h1 : (∑ U ∈ H.parts t, H.G.load (kept z) U) =
      ∑ r, ∑ U ∈ H.parts t, boundary H.tail H.head (z r) U := by
    simp_rw [H.load_kept]; rw [sum_comm]
  have h2 : (∑ U ∈ H.parts t, H.G.load H.x.total U) =
      ∑ r, ∑ U ∈ H.parts t, H.q r U := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (Network.rows _ _ _).symm
  have hs := due_total hk hθ
  unfold phaseG Network.maxCharge
  unfold width parts at *
  linarith only [hh,he,hs,h1,h2]

end ForestBCR.Pruning.Run
