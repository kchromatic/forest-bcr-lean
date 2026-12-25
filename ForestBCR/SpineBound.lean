import ForestBCR.SpineProof

/-!
# One list of tests certifies every set of branches on a network

To compare with an arbitrary set of attachments, retain only the
strictly profitable ones. Use the prefix ending at the largest additional
cost among these attachments. For extra labels in that prefix, their
full lifetimes capped at the peak of the target durations pay for all
additional costs. The base network is charged once.
-/
namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning
open Params (A)
open scoped Classical
noncomputable section



theorem compare {U : Type} {I : Finset U} {f L l : U → ℝ} {J : U → Finset U}
    {b : ℝ} (hb : 0 ≤ b) (hl : ∀ i ∈ I, l i ≤ L i)
    (ht : ∀ t i, i ∈ J t → f i ≤ A * L i ∧ f i ≤ f t)
    (hz : ∀ i ∈ I, f i < A * l i → ∀ t, f i ≤ f t → i ∈ J t)
    (hp : ∀ t, ∀ q : U → ℝ, (∀ i ∈ J t, q i ≤ L i) →
      A * ((∑ i ∈ J t, q i) - peak q (J t)) ≤ b + ∑ i ∈ J t, f i) :
    A * ((∑ i ∈ I, l i) - peak l I) ≤ b + ∑ i ∈ I, f i := by
  let T := I.filter fun i => f i < A * l i
  have ha : 0 ≤ A := by norm_num [A]
  have hi : ∑ i ∈ I, (A*l i - f i) ≤ ∑ i ∈ T, (A*l i - f i) := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact sub_nonpos.mpr (not_lt.mp ‹_›)
  rw [sum_sub_distrib,← mul_sum] at hi
  suffices ∑ i ∈ T, (A*l i - f i) ≤ b + A*peak l I by linarith only [hi,this]
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    exact add_nonneg hb (mul_nonneg ha (peak_nonneg ..))
  obtain ⟨t,ht',hmax⟩ := T.exists_max_image f h
  let q i := min (L i) (peak l I)
  have he : T ⊆ J t := fun i h => hz i (mem_filter.mp h).1 (mem_filter.mp h).2 _ (hmax _ h)
  have hb' : f t ≤ A * peak l I :=
    (mem_filter.mp ht').2.le.trans (mul_le_mul_of_nonneg_left (le_peak (mem_filter.mp ht').1) ha)
  have hl' : ∑ i ∈ T, (A*l i - f i) ≤ ∑ i ∈ J t, (A*q i - f i) := by
    refine le_trans (sum_le_sum (g:=fun i => A*q i - f i) fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg he ?_)
    · obtain ⟨hi,_⟩ := mem_filter.mp hi
      exact sub_le_sub (mul_le_mul_of_nonneg_left (le_min (hl _ hi) (le_peak hi)) ha) le_rfl
    intro i hi _
    apply sub_nonneg.mpr
    obtain ⟨hL,hf⟩ := ht t i hi
    unfold q
    rcases le_total (L i) (peak l I) with h|h
    · rw [min_eq_left h]; exact hL
    · rw [min_eq_right h]; exact hf.trans hb'
  have hh : peak q (J t) ≤ peak l I := by
    rcases peak_mem q (J t) with h|⟨i,_,h⟩
    · rw [h];exact peak_nonneg ..
    · rw [← h]; exact min_le_right ..
  have hc := hp t q (fun _ _ => min_le_left ..)
  apply hl'.trans
  rw [sum_sub_distrib,← mul_sum]
  linarith only [hc,mul_le_mul_of_nonneg_left hh ha]



attribute [local instance 5000] klassSpine

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
def Cover {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R] [LinearOrder D]
    (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (S : Finset (D × Bool)) (B : Finset E) :=
  ∀ (I : Finset (D × Bool)), I ⊆ S → ∀ (v : V) (N : D × Bool → Finset E),
    (∀ i ∈ I, H.holder (B ∪ N i) i = H.G.part (B ∪ N i) v) →
    ∀ l : D × Bool → ℝ, (∀ i ∈ I, l i ≤ H.lifetime k L i) →
      A * ((∑ i ∈ I, l i) - peak l I) ≤ price c B + ∑ i ∈ I, price c (N i)

theorem certifies {Q : Catalog} {s : Slot} {b : Mask} (hb : b ∈ Q (request G c p,s))
    (hg : H.G = G) (hc : ∀ i, 0 ≤ c i) (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    Packs (tests Q) (request G c p) s H k L (realWeights c) →
    Cover H k L (realWeights c) (survivors d s) (edges m b) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk hp I hi v N hN l hl
  let a := request G c p
  let J := fun t : Fin d × Bool => line a s b v t
  let B := branch m (d:=d) a b v
  let f := fun u => price (realWeights c) (B u)
  have h (t u) := mem_line G c p hg hw s b v t u hs hk
  have ht (u) (hu : u ∈ I) := branch_correct G c p hg hc (hN u hu)
  have hn (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun u hu => (ht _ hu).2))
  refine compare (f:=f) (J:=J) (sum_nonneg (fun e _ => hn e)) hl
    (fun t u hu => ((h t u).mp hu).2) ?_ ?_
  · intro u hu hz t he
    exact (h t u).mpr ⟨⟨hi hu,(ht u hu).1⟩,hz.le.trans
      (mul_le_mul_of_nonneg_left (hl _ hu) (by norm_num [A])),he⟩
  intro t q hq
  let M := edges m b ∪ (J t).biUnion B
  have hconn (u) (hu : u ∈ J t) : H.G.part M (H.loc u) = H.G.part M v := by
    exact Run.part_lift (union_subset_union Subset.rfl (subset_biUnion_of_mem B hu)) ((h t u).mp hu).1.2
  have he := hp (J t) (fun u hu => ((h t u).mp hu).1.1) M (listed G c p hb v t)
    (fun u hu w hw => (hconn u hu).trans (hconn w hw).symm) q hq
  refine he.trans ((price_union hn _ _).trans (add_le_add le_rfl
    (le_trans ?_ (Run.Original.union_many hn (J t) B))))
  apply le_of_eq; congr 1

end
end ForestBCR.Poly.Deletion.Spine
