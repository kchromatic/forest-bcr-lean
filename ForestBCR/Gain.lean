import ForestBCR.Rank
import ForestBCR.Centers

/-!
# Realizing the center trial by actual edge sets

An attachment may use an arbitrary network of already paid edges for free.
The comparison with the best purchase uses all subsets, so this version of
the argument concerns existence only.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open scoped Classical
open Network Finset Selection Params
variable {V E D R X : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {L : List (Phase V E)} {c : E → ℝ} {S T : Finset E}

def offers (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (i : D) (S : Finset E) :=
  (univ.filter fun p : V × Finset E => reaches G (S ∪ p.2) i p.1).image
    (fun p => rootCredit G L i p.1 - price c p.2)

def bid (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (i : D) (S : Finset E) :=
  Levels.highest (offers G c L i S)

theorem bid_nn (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (i : D) (S : Finset E) :
    0 ≤ bid G c L i S := Levels.highest_nn _

theorem bid_offer {i : D} {v : V} (hr : reaches G (S ∪ T) i v) :
    rootCredit G L i v - price c T ≤ bid G c L i S :=
  by
    unfold bid Levels.highest
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨(v,T),mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩)

theorem bid_realized {i : D} (h : bid G c L i S ≠ 0) :
    ∃ v T, reaches G (S ∪ T) i v ∧ bid G c L i S = rootCredit G L i v - price c T := by
  have hm : bid G c L i S ∈ insert 0 (offers G c L i S) := max'_mem _ (insert_nonempty _ _)
  obtain ⟨⟨v,T⟩,hT,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h)
  exact ⟨v,T,(mem_filter.mp hT).2,he.symm⟩

omit [Fintype D] [Fintype E] [LinearOrder D] in
theorem reaches.mono {i : D} {v : V} (hr : reaches G S i v) (hst : S ⊆ T) :
    reaches G T i v := by
  have hh (u) (hu : G.part S u = G.part S v) : G.part T u = G.part T v :=
    part_eq (part_grow hst v ((mem_part_iff_eq (G.mem_parts S v) u).mpr hu))
  exact ⟨hh _ hr.1,hh _ hr.2⟩

theorem bid_mono (i : D) (hst : S ⊆ T) : bid G c L i S ≤ bid G c L i T := by
  by_cases hh : bid G c L i S = 0
  · rw [hh]; exact bid_nn .. 
  obtain ⟨v,U,hr,he⟩ := bid_realized hh
  rw [he]
  exact bid_offer (hr.mono (union_subset_union_left hst))

variable [Fintype R] [Nonempty D] {H : Run V E D R} {t : ℝ}

theorem paid_bids (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t) (B : Finset E) :
    (∑ i, bid H.G c L i B) - price c B ≤ t := by
  have he (i) : ∃ v T, bid H.G c L i B ≠ 0 →
      reaches H.G (B ∪ T) i v ∧ bid H.G c L i B = rootCredit H.G L i v - price c T := by
    by_cases h : bid H.G c L i B = 0
    · exact ⟨H.G.first i,∅,fun hn => (hn h).elim⟩
    obtain ⟨v,T,hr,ha⟩ := bid_realized h
    exact ⟨v,T,fun _ => ⟨hr,ha⟩⟩
  choose v T ha using he
  let J := univ.filter fun i => bid H.G c L i B ≠ 0
  let S := B ∪ J.biUnion T
  have hJ (i) (hi : i ∈ J) := ha i (mem_filter.mp hi).2
  have h1 := integrated_rank (H:=H) (S:=S) hist hs.covers v J fun i hi =>
    (hJ i hi).1.mono (union_subset_union_right (subset_biUnion_of_mem T hi))
  have h2 := (price_union hist.cost_nonneg B (J.biUnion T)).trans
    (add_le_add le_rfl (union_price (A:=T) hist.cost_nonneg J))
  have h3 : ∑ i, bid H.G c L i B = ∑ i ∈ J, (rootCredit H.G L i (v i) - price c (T i)) := by
    apply Eq.trans (sum_subset (filter_subset _ _) (fun i hi hn => by
      by_contra hn'; exact hn (mem_filter.mpr ⟨hi,hn'⟩))).symm
    exact sum_congr rfl fun i hi => (hJ i hi).2
  rw [h3,sum_sub_distrib]
  change price c S ≤ _ at h2
  linarith only [h1,h2,ht S]


def paid (a : X → Finset E) : Option X → Finset E
  | none => ∅
  | some x => a x

def centerValue (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (a : X → Finset E) (i : D) (x : X) := bid G c L i (a x) - price c (a x)

def linkValue (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (a : X → Finset E) (i _ : D) (x : X) := bid G c L i (a x)

variable [Fintype X]

omit [Fintype X] in
theorem center_score (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t) (a : X → Finset E) (s : D → Option X) :
    Centers.score (centerValue H.G c L a) id (linkValue H.G c L a) s ≤ t := by
  let T (i) := paid a (s i)
  let B := univ.biUnion T
  have hb (j) : T j ⊆ B := subset_biUnion_of_mem T (mem_univ j)
  have he (i) : Centers.fixed (centerValue H.G c L a) i (s i) +
      Attach.best i (linkValue H.G c L a i) s ≤ bid H.G c L i B - price c (T i) := by
    have hu := bid_mono (G:=H.G) (c:=c) (L:=L) i (hb i)
    unfold T at hu ⊢
    cases h : s i with
    | some x =>
      rw [h] at hu
      simp only [Attach.best,h,reduceCtorEq,↓reduceIte,add_zero,Centers.fixed,paid,centerValue]
      exact sub_le_sub hu le_rfl
    | none =>
      simp only [Attach.best,h,↓reduceIte,Centers.fixed,paid,price,sum_empty,sub_zero,zero_add]
      apply Levels.highest_le (bid_nn ..)
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have hh := bid_mono (G:=H.G) (c:=c) (L:=L) i (hb j)
      unfold T at hh
      cases hj : s j with
      | none => exact bid_nn ..
      | some x =>
        rw [hj] at hh
        exact max_le hh (bid_nn ..)
  have hu := union_price (A:=T) hist.cost_nonneg univ
  unfold Centers.score
  rw [← sum_add_distrib]
  apply le_trans (sum_le_sum fun i _ => he i)
  rw [sum_sub_distrib]
  apply le_trans _ (paid_bids hist hs ht B)
  exact sub_le_sub le_rfl hu

theorem center_trial (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t) (a : X → Finset E)
    (d : Centers D X) (w : ∀ i, Attach.Witness d i) :
    p * (∑ i, ∑ x, d.wt i x * (bid H.G c L i (a x) - price c (a x))) +
    Params.q * (∑ i, ∑ j ∈ univ.erase i, ∑ x, (w i).m j x * bid H.G c L i (a x)) ≤ t := by
  obtain ⟨s,_,_,hp⟩ := Centers.select (centerValue H.G c L a) id (linkValue H.G c L a) d
  have hl := (hp w).trans (center_score hist hs ht a s)
  simpa only [centerValue,linkValue,id_eq,max_eq_left (bid_nn ..),mul_sum,mul_assoc] using hl
end ForestBCR.Pruning.Run

