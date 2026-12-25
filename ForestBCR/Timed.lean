import ForestBCR.Terminals
/-!
# Timed completion without a second continuous clock

Take a growth history and an arbitrary set of purchases S. Read the
history backwards. In each phase, prune relative to the union of the
purchases and all preceding merger edges. On a retained edge the
original rate is at most the rate of the coarser active family. This
suffices for charging; the algorithm need not realize a second time line.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {S R P : Finset E}
    {A : Finset (Finset V)}

/-- Count only parts of the contracted graph containing active vertices. -/
def blocks (G : Network V E D) (S : Finset E) (A : Finset (Finset V)) :=
  (A.biUnion id).image (G.part S)

theorem blocks_parts (G : Network V E D) (S : Finset E) (A : Finset (Finset V)) :
    G.blocks S A ⊆ G.parts S := image_mono _ (subset_univ _)

theorem block_mem {U : Finset V} {v : V} (hu : U ∈ A) (hv : v ∈ U) :
    G.part S v ∈ G.blocks S A :=
  mem_image_of_mem _ (mem_biUnion.mpr ⟨U,hu,hv⟩)

theorem block_active (hs : P ⊆ S) (ha : G.act P ⊆ A) :
    G.act S ⊆ G.blocks S A := by
  intro U hu
  obtain ⟨hp,i,hi⟩ := mem_filter.mp hu
  have aux (v w : V) (hv : v ∈ U) (hw : w ∉ U)
      (hd : splits (G.part P v) v w → G.separates (G.part P v)) :
      U ∈ G.blocks S A := by
    have hh := (mem_part_iff_eq hp v).mp hv
    have sub : G.part P v ⊆ U := hh ▸ part_grow (G:=G) hs v
    have hpa := ha (mem_filter.mpr ⟨G.mem_parts P v,hd (fun h => hw
      (sub (h.mp (G.self_part P v))))⟩)
    exact hh ▸ block_mem (G:=G) (S:=S) hpa (G.self_part P v)
  by_cases h : G.first i ∈ U
  · exact aux _ _ h (fun h' => hi (iff_of_true h h')) (fun hh => ⟨i,hh⟩)
  · have h' : G.second i ∈ U := by by_contra hb; exact hi (iff_of_false h hb)
    exact aux _ _ h' h (fun hh => ⟨i, fun he => hh he.symm⟩)

theorem block_count (hs : P ⊆ S) (ha : A ⊆ G.parts P) :
    (G.blocks S A).card ≤ A.card := by
  have hh (U) (hu : U ∈ A) : ∃ W, ∀ v ∈ U, G.part S v = W := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp (ha hu)
    exact ⟨G.part S v,fun _ hv => part_eq (part_grow hs v hv)⟩
  choose! f hf using hh
  apply le_trans _ (card_image_le (s:=A) (f:=f))
  apply card_le_card
  intro W hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨U,hu,hm⟩ := mem_biUnion.mp hv
  exact mem_image.mpr ⟨U,hu,(hf U hu v hm).symm⟩

theorem block_rate (ha : A ⊆ G.parts P) (hR : G.essential S R)
    {e : E} (he : e ∈ R) :
    G.rate A e ≤ G.rate (G.blocks S A) e := by
  obtain ⟨T,_,hc,hx,_⟩ := hR e he
  have hne : G.part S (G.left e) ≠ G.part S (G.right e) := by
    intro heq
    apply hx
    rw [← part_cut hc, ← part_cut hc (G.right e), heq]
  let B := G.blocks S A
  let pick (U : Finset V) := if G.left e ∈ U then G.left e else G.right e
  have pick_mem (U) (hu : U ∈ A.filter fun W => G.crosses W e) : pick U ∈ U := by
    have h := (mem_filter.mp hu).2
    unfold pick
    split
    · assumption
    · by_contra h'
      exact h (iff_of_false (by assumption) h')
  rw [rate_eq,rate_eq]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun U => G.part S (pick U))
  · intro U hu
    have hm := block_mem (G:=G) (S:=S) (mem_filter.mp hu).1 (pick_mem U hu)
    refine mem_filter.mpr ⟨hm,?_⟩
    have hp := G.blocks_parts S A hm
    simp only [crosses,splits,mem_part_iff_eq hp]
    unfold pick
    split <;> simp [hne,Ne.symm hne]
  · intro U hu W hw heq
    have same : pick U = pick W := by
      change G.part S (pick U) = G.part S (pick W) at heq
      unfold pick at heq ⊢
      split_ifs at heq ⊢ <;> first | rfl | exact False.elim (hne heq) | exact False.elim (hne heq.symm)
    have h1 := (mem_part_iff_eq (ha (mem_filter.mp hu).1) _).mp (pick_mem U hu)
    have h2 := (mem_part_iff_eq (ha (mem_filter.mp hw).1) _).mp (pick_mem W hw)
    exact h1.symm.trans ((congrArg (G.part P) same).trans h2)

/-- Each phase keeps its pre-merge active shores; zero durations allow ties. -/
structure Phase (V E : Type) where
  prior : Finset E
  active : Finset (Finset V)
  duration : ℝ
  edge : E

variable {c x : E → ℝ}
def growing [Fintype E] (G : Network V E D) (x : E → ℝ) (P : Finset E) :=
  (G.parts P).filter fun U => G.separates U ∨ 7/5 < G.load x U

/-- A merger history relative to an initial set P of free edges.
The edge prices in each tail are residual costs, making feasibility
of payments and tightness local. -/
inductive History [Fintype E] (G : Network V E D) (x : E → ℝ) :
    Finset E → (E → ℝ) → List (Phase V E) → Prop
  | done {P : Finset E} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (h : G.growing x P = ∅) :
      History G x P c []
  | next {P : Finset E} {c : E → ℝ} {t : ℝ} {e : E} {L : List (Phase V E)} (ht : 0 ≤ t) (hpos : 0 < G.rate (G.growing x P) e)
      (hz : debit c (G.rate (G.growing x P)) t e = 0)
      (tail : History G x (insert e P) (debit c (G.rate (G.growing x P)) t) L) :
      History G x P c (⟨P,G.growing x P,t,e⟩ :: L)

variable [Fintype E] {L : List (Phase V E)}
theorem growth_sub (G : Network V E D) (P : Finset E) (x : E → ℝ) :
    G.act P ⊆ G.growing x P :=
  fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,Or.inl (mem_filter.mp hu).2⟩

theorem growth_load (h : G.covers P x) {U : Finset V} (hu : U ∈ G.growing x P) :
    1 ≤ G.load x U := by
  obtain ⟨hp,hs|hs⟩ := mem_filter.mp hu
  · exact h U (closed_of_part hp) hs
  · linarith

theorem history_exists {P : Finset E} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (h : G.covers P x) : ∃ L, G.History x P c L ∧ L.length + P.card ≤ Fintype.card E := by
  rcases (G.growing x P).eq_empty_or_nonempty with h0|⟨U,hu⟩
  · exact ⟨[],.done hc h0,by simpa using card_le_univ P⟩
  have pos : ∃ e, 0 < G.rate (G.growing x P) e := by
    by_contra! hzero
    have h0 : G.load x U = 0 := by
      refine sum_eq_zero fun e _ => ite_eq_right ?_
      exact fun he => (not_lt_of_ge (hzero e)) (rate_pos hu he)
    linarith [growth_load h hu]
  obtain ⟨t,ht,hd,e,he,hfree⟩ := first_event hc (G.rate_nonneg _) pos
  have heP : e ∉ P := fun hp => he.ne' (rate_zero (filter_subset _ _) hp)
  obtain ⟨L,hL,hcard⟩ := history_exists hd (h.mono (subset_insert e P))
  exact ⟨_,.next ht he hfree hL,by
    rw [card_insert_of_notMem heP] at hcard
    simp only [List.length_cons]; omega⟩
termination_by Fintype.card E - P.card
decreasing_by
  have hle := card_le_univ (insert e P)
  rw [card_insert_of_notMem heP] at hle ⊢
  omega

theorem History.cost_nonneg (h : G.History x P c L) : ∀ e, 0 ≤ c e := by
  induction h with
  | done hc => exact hc
  | @next P c t e L ht _ _ _ ih =>
    intro i
    have hi := ih i
    unfold debit at hi
    linarith [mul_nonneg ht (G.rate_nonneg (G.growing x P) i)]

def chargeBlocks (G : Network V E D) (S : Finset E) (p : Phase V E) :=
  p.duration * (G.blocks (S ∪ p.prior) p.active).card

def charged (L : List (Phase V E)) := (L.map fun p => p.duration * (p.active.card : ℝ)).sum

def savedRank (G : Network V E D) (S : Finset E) (L : List (Phase V E)) :=
  (L.map fun p => p.duration * (p.active.card : ℝ) - G.chargeBlocks S p).sum

/-- Backwards charging. A retained edge cannot already be internal to
a purchased component, so merging active parts preserves both charges
on an edge that previously had two. -/
theorem History.extends_purchases (h : G.History x P c L) (S : Finset E) :
    G.extend (S ∪ P) c (2 * charged L - 2 * G.savedRank S L) := by
  induction h with
  | @done P c _ hdone =>
    have hp : G.feasible P := by
      by_contra hn
      obtain ⟨U,hu⟩ := act_exists hn
      have hh := G.growth_sub P x hu
      simp [hdone] at hh
    exact ⟨∅,by simpa using hp.mono (show P ⊆ S ∪ P from subset_union_right),
      by simp [price,charged,savedRank]⟩
  | @next P c t e L ht _ hz tail ih =>
    let A := G.growing x P
    let B := G.blocks (S ∪ P) A
    have hsub : P ⊆ S ∪ P := subset_union_right
    have ha : A ⊆ G.parts P := filter_subset _ _
    have hc := tail.cost_nonneg
    rw [union_insert] at ih
    obtain ⟨R,hR,hr⟩ := ih.free hc hz
    obtain ⟨T,hts,hT,hte⟩ := prune hR
    have hd := (price_mono hc hts).trans hr
    rw [price_debit] at hd
    have hq : price (G.rate A) T ≤ 2 * B.card := by
      rcases T.eq_empty_or_nonempty with h0 | hne
      · simp [price,h0]
      have h1 : price (G.rate A) T ≤ price (G.rate B) T :=
        sum_le_sum fun _ hf => block_rate ha hte hf
      have h2 := degree_bound hT hte (G.blocks_parts (S ∪ P) A)
        (block_active hsub (G.growth_sub P x)) hne
      change price (G.rate B) T + 2 ≤ 2 * B.card at h2
      linarith
    refine ⟨T,hT,?_⟩
    change price c T - t * price (G.rate A) T ≤ _ at hd
    simp only [charged,savedRank,chargeBlocks,List.map_cons,List.sum_cons] at hd ⊢
    unfold B A at *
    linarith [mul_le_mul_of_nonneg_left hq ht]

theorem History.timed (h : G.History x ∅ c L) (S : Finset E) :
    ∃ F, G.feasible F ∧ G.forest F ∧
      price c F ≤ price c S + 2 * charged L - 2 * G.savedRank S L := by
  simpa only [union_empty,← add_sub_assoc] using (h.extends_purchases S).buy h.cost_nonneg

theorem History.nonneg_rank (h : G.History x P c L) (S : Finset E) :
    0 ≤ G.savedRank S L := by
  induction h with
  | done => simp [savedRank]
  | @next P c t e L ht _ _ _ ih =>
    have hb := block_count (G:=G) (P:=P) (S:=S ∪ P) (A:=G.growing x P)
      subset_union_right (filter_subset _ _)
    simp only [savedRank,chargeBlocks,List.map_cons,List.sum_cons] at ih ⊢
    exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) ht)) ih

theorem History.search (h : G.History x ∅ c L) (C : Finset (Finset E)) :
    ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ 2 * charged L ∧
      ∀ S ∈ C, 2 * G.savedRank S L - price c S ≤ 2 * charged L - price c F := by
  choose out hf hfor hb using h.timed
  obtain ⟨S,_,hm⟩ := exists_min_image (insert ∅ C) (fun T => price c (out T))
    ⟨_,mem_insert_self _ _⟩
  refine ⟨_,hf S,hfor S,?_,?_⟩
  · have h0 := hb ∅
    rw [show price c ∅ = 0 by simp [price]] at h0
    linarith [h.nonneg_rank ∅, hm ∅ (mem_insert_self _ _)]
  · intro T ht
    linarith [hb T,hm T (mem_insert_of_mem ht)]
end ForestBCR.Network
