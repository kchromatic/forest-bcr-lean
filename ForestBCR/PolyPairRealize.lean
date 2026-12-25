import ForestBCR.PolyPairActive

/-!
# Physical realization of the measured paired score

This strengthens the argument in Original.valid_score by using the cables
computed by the machine instead of chosen realizations. It charges the
actual union of previously paid masks and these extra cables.
-/
noncomputable section
namespace ForestBCR.Pruning.Run.Original
open Finset Network Selection CenterTrials
open scoped Classical
variable {V E D R X : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c x : E → ℝ}
    [Fintype X] (d : H.Original X) {s : D → Option X}

theorem realized_purchase [Nonempty D] (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (B : D × Bool → Finset E)
    (hB : ∀ u, d.best k L c s u ≠ 0 →
      ∃ i, s u.1 = none ∧ i ∈ selected s ∧
        H.G.part (d.bundle s i ∪ B u) (H.loc u) = H.G.part (d.bundle s i ∪ B u) (H.G.first i) ∧
        d.best k L c s u = 2 * H.together k L i u - price c (B u))
    (h₀ : ∀ u, d.best k L c s u = 0 → B u = ∅)
    (F : Finset E)
    (hF : ∀ e, e ∈ F ↔ (∃ i ∈ selected s, e ∈ d.bundle s i) ∨ ∃ u, e ∈ B u)
    (hw : ∀ i, 0 < d.centers.choose.wt i (s i)) :
    Centers.score (d.trial k L c).centerScore (d.trial k L c).attach (d.trial k L c).gain s ≤
      2 * H.G.savedRank F L - price c F := by
  let J := selected s
  let I := d.claimed k L c s
  have hex (u) (hu : u ∈ I) := hB u (mem_filter.mp hu).2
  choose! f hg using hex
  let T i := I.filter fun u => f u = i
  let M i := pairSet i ∪ T i
  let Q i := d.bundle s i ∪ (T i).biUnion B
  have hn (i) (hi : i ∈ J) : s i ≠ none := (mem_filter.mp hi).2
  have ha (u) (hu : u ∈ I) (i) (hi : i ∈ J) : u.1 ≠ i := by
    rintro rfl
    exact hn _ hi (hg _ hu).1
  have hown (i) (hi : i ∈ J) (u) (hu : u ∈ M i) :
      u.1 = i ∨ (u ∈ I ∧ f u = i) := by
    rcases mem_union.mp hu with hm|hm
    · simp [pairSet] at hm
      rcases hm with rfl|rfl <;> exact .inl rfl
    · exact .inr (mem_filter.mp hm)
  have hdis : (↑J : Set D).PairwiseDisjoint M := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro u hu hv
    rcases hown i hi u hu with h₁|⟨h₁,h₂⟩ <;> rcases hown j hj u hv with h₃|⟨h₃,h₄⟩
    · exact hij (h₁.symm.trans h₃)
    · exact ha u h₃ i hi h₁
    · exact ha u h₁ j hj h₃
    · exact hij (h₂.symm.trans h₄)
  have hh (i) (hi : i ∈ J) (u) (hu : u ∈ M i) :
      H.holder (Q i) u = H.G.part (Q i) (H.G.first i) := by
    rcases mem_union.mp hu with hm|hm
    · obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (hn i hi)
      have hd : d.path i y ⊆ Q i := by simp [Q,bundle,hy]
      simp [pairSet] at hm
      rcases hm with rfl|rfl
      · rfl
      · exact part_lift hd (d.pair i y (d.positive hw hy))
    obtain ⟨hui,he⟩ := mem_filter.mp hm
    subst i
    exact part_lift (union_subset_union_right (subset_biUnion_of_mem B hm)) (hg _ hui).2.2.1
  have hconn (i) (hi : i ∈ J) : H.connects (Q i) (M i) :=
    fun u hu v hv => (hh _ hi u hu).trans (hh _ hi v hv).symm
  have hsum : ∑ i ∈ J, ∑ u ∈ T i, d.best k L c s u = ∑ u ∈ I, d.best k L c s u :=
    sum_fiberwise_of_maps_to (fun u hu => (hg _ hu).2.1) _
  have heq : F = J.biUnion Q := by
    ext e
    rw [hF]
    constructor
    · rintro (⟨i,hi,he⟩|⟨u,he⟩)
      · exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ he⟩
      have hu : u ∈ I := mem_filter.mpr ⟨mem_univ _,fun h =>
        notMem_empty _ (h₀ u h ▸ he)⟩
      exact mem_biUnion.mpr ⟨f u,(hg _ hu).2.1,mem_union_right _
        (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩,he⟩)⟩
    · intro he
      obtain ⟨i,hi,hh⟩ := mem_biUnion.mp he
      rcases mem_union.mp hh with h|h
      · exact .inl ⟨i,hi,h⟩
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
      exact .inr ⟨u,hu⟩
  rw [heq,d.score]
  change ∑ i ∈ J, d.credit L c s i + ∑ u ∈ I, d.best k L c s u ≤ _
  rw [← hsum,← sum_add_distrib]
  refine le_trans ?_ (integrated_group_gain hist hs.covers hk hdis Q hconn)
  apply sum_le_sum
  intro i hi
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (hn i hi)
  have he : d.credit L c s i = H.ownerPart L i (H.root (d.row y)) - price c (d.bundle s i) := by
    simp [credit,hy,bundle,Centers.fixed]
  have hb : ∑ u ∈ T i, d.best k L c s u =
      ∑ u ∈ T i, (2 * H.together k L i u - price c (B u)) := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hu,hf⟩ := mem_filter.mp hu
    exact hf ▸ (hg _ hu).2.2.2
  have hgr : H.ownerPart L i (H.root (d.row y)) + (∑ u ∈ T i, 2 * H.together k L i u) ≤
      H.groupCredit k L (M i) :=
    attach_credit hist hs.covers hk _ fun u hu => ha u (mem_filter.mp hu).1 i hi
  have hQ : price c (Q i) ≤ price c (d.bundle s i) + ∑ u ∈ T i, price c (B u) :=
    (price_union hist.cost_nonneg _ _).trans
      (add_le_add le_rfl (union_many hist.cost_nonneg _ _))
  rw [he,hb,sum_sub_distrib]
  linarith only [hgr,hQ]

end ForestBCR.Pruning.Run.Original
