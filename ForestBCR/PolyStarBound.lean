import ForestBCR.PolyStarProof

/-!
# One set of deletion tests works for every truncation

For a target set I consider the largest spoke cost b of a label with
positive shortfall. In the prefix through b, give every surviving label
its full lifetime capped by the maximum target duration in I. Every extra
spoke in this prefix is paid for by the assigned lifetime. The other
spokes leave at least their prescribed shortfalls. Packing bounds the
sum of all the differences by A times the maximum target duration.
-/
namespace ForestBCR.Poly.Deletion
open Network Finset Pruning
open Params (A)
open scoped Classical
noncomputable section

theorem prefix_bound {U : Type} {I : Finset U} {f L l z : U → ℝ} {J : U → Finset U}
    (hl : ∀ i ∈ I, l i ≤ L i)
    (ht : ∀ t i, i ∈ J t → f i ≤ A * L i ∧ f i ≤ f t)
    (hz : ∀ i ∈ I, 0 < z i → f i ≤ A * l i - z i ∧ ∀ t, f i ≤ f t → i ∈ J t)
    (hp : ∀ t, ∀ q : U → ℝ, (∀ i ∈ J t, q i ≤ L i) →
      A * ((∑ i ∈ J t, q i) - peak q (J t)) ≤ ∑ i ∈ J t, f i) :
    ∑ i ∈ I, z i ≤ A * peak l I := by
  let T := I.filter fun i => 0 < z i
  have ha : 0 ≤ A := by norm_num [A]
  have hi : ∑ i ∈ I, z i ≤ ∑ i ∈ T, z i := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact not_lt.mp ‹_›
  refine hi.trans ?_
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    exact mul_nonneg ha (peak_nonneg ..)
  obtain ⟨t,ht',hmax⟩ := T.exists_max_image f h
  let q i := min (L i) (peak l I)
  have he : T ⊆ J t := fun i h => (hz i (mem_filter.mp h).1 (mem_filter.mp h).2).2 _ (hmax _ h)
  have hb : f t ≤ A * peak l I := by
    obtain ⟨ht₀,hz₀⟩ := mem_filter.mp ht'
    exact (hz _ ht₀ hz₀).1.trans ((sub_le_self _ hz₀.le).trans (mul_le_mul_of_nonneg_left
      (le_peak ht₀) ha))
  have hl' : ∑ i ∈ T, z i ≤ ∑ i ∈ T, (A*q i - f i) := by
    refine sum_le_sum fun i h => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hc := mul_le_mul_of_nonneg_left (le_min (hl i h₁) (le_peak h₁)) ha
    unfold q
    linarith only [hc,(hz i h₁ h₂).1]
  refine hl'.trans ((sum_le_sum_of_subset_of_nonneg he ?_).trans ?_)
  · intro i h _
    apply sub_nonneg.mpr
    obtain ⟨hL,hf⟩ := ht t i h
    unfold q
    rcases le_total (L i) (peak l I) with h|h
    · rw [min_eq_left h]; exact hL
    · rw [min_eq_right h]; exact hf.trans hb
  · have hh : peak q (J t) ≤ peak l I := by
      rcases peak_mem q (J t) with h|⟨i,_,h⟩
      · rw [h];exact peak_nonneg ..
      · rw [← h]; exact min_le_right ..
    have hc := hp t q (fun _ _ => min_le_left ..)
    rw [sum_sub_distrib,← mul_sum]
    linarith only [hc,mul_le_mul_of_nonneg_left hh ha]

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

theorem stars_shortfall {T : Tests} {s : Slot} (hg : H.G = G) (hr : H.root = id)
    (hc : ∀ i, 0 ≤ c i) (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    Packs (addStars T) (request G c p) s H k L (realWeights c) →
    ∀ (I : Finset (Fin d × Bool)), I ⊆ survivors d s →
    ∀ l : Fin d × Bool → ℝ, (∀ i ∈ I, l i ≤ H.lifetime k L i) → ∀ v,
      ∑ i ∈ I, H.shortfall (realWeights c) v l i ≤ A * peak l I := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk hp I hi l hl v
  let a := request G c p
  let J := fun t : Fin d × Bool => prefixSet a s v t
  let B := spokeSet m (d:=d) a v
  let f := fun u => price (realWeights c) (B u)
  have h (t u) := prefixSet_eq G c p hg hw s v t u hs hk
  refine prefix_bound (f:=f) (J:=J) hl (fun t u hu => ((h t u).mp hu).2) ?_ ?_
  · intro u hu hz
    obtain ⟨hconn,hcost⟩ := spoke_shortfall G c p hg hr hc hz
    refine ⟨hcost,fun t ht => (h t u).mpr ⟨⟨hi hu,hconn⟩,?_,ht⟩⟩
    exact hcost.trans ((sub_le_self _ hz.le).trans
      (mul_le_mul_of_nonneg_left (hl _ hu) (by norm_num [A])))
  · intro t q hq
    have hconn (u) (hu : u ∈ J t) :
        H.G.part ((J t).biUnion B) (H.loc u) = H.G.part ((J t).biUnion B) v :=
      Run.part_lift (subset_biUnion_of_mem B hu) ((h t u).mp hu).1.2
    have he := hp (J t) (fun u hu => ((h t u).mp hu).1.1) ((J t).biUnion B)
      (listed_star G c p s v t) (fun u hu w hw => (hconn u hu).trans (hconn w hw).symm) q hq
    have hn (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
    refine he.trans (le_trans ?_ (Run.Original.union_many hn (J t) B))
    apply le_of_eq; congr 1; ext; simp only [mem_biUnion]

end
end ForestBCR.Poly.Deletion
