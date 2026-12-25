import ForestBCR.Rank
import ForestBCR.Rays

/-!
# Rank credit of arbitrary purchases connecting disjoint groups of labels

A group can earn one unit for all but one live member. The bound is valid
even when separate groups meet in the purchased graph, or several of the
group's initial vertices agree. The proof counts the paid parts of each
group, omitting a single sink in every purchased block.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical

variable {V E D R I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {A : I → Finset (D × Bool)}
    {t : ℕ} {S P : Finset E} {k : Finset E → Finset V → D} {J : Finset I}
    {L : List (Phase V E)} {c x : E → ℝ}

/-- The member vertices of the group belong to a common purchased component. -/
def connects (H : Run V E D R) (S : Finset E) (M : Finset (D × Bool)) :=
  ∀ u ∈ M, ∀ v ∈ M, H.holder S u = H.holder S v

omit [Fintype D] [LinearOrder D] in
lemma connects.mono {M : Finset (D × Bool)} (h : H.connects S M) (hs : S ⊆ P) :
    H.connects P M := by
  intro u hu v hv
  apply part_eq
  apply part_grow hs
  change _ ∈ H.holder S v
  rw [← h u hu v hv]
  exact H.G.self_part _ _

def members (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E)
    (M : Finset (D × Bool)) := M ∩ H.labels k P

def groupUnits (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E)
    (M : Finset (D × Bool)) := max (((H.members k P M).card:ℝ) - 1) 0

def groupCredit (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (M : Finset (D × Bool)) := 2 * integrate L (fun P => H.groupUnits k P M)

theorem group_phase (hk : H.Primary t (k (H.edges t)))
    (ha : (↑J : Set I).PairwiseDisjoint A)
    (hconn : ∀ i ∈ J, H.connects S (A i)) (x : E → ℝ) :
    ∑ i ∈ J, H.groupUnits k (H.edges t) (A i) ≤
      ((H.G.growing x (H.edges t)).card:ℝ) -
        (H.G.blocks (S ∪ H.edges t) (H.G.growing x (H.edges t))).card := by
  let G := H.G.growing x (H.edges t)
  let B i := (H.members k (H.edges t) (A i)).image (H.holder (H.edges t))
  obtain ⟨T,ht⟩ := sinks (G:=H.G) (P:=H.edges t) (S:=S ∪ H.edges t)
    (A:=G) subset_union_right (filter_subset _ _) (k (H.edges t))
  have hs (i : I) : B i ⊆ G := by
    intro U hu
    obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
    exact H.G.growth_sub _ _ ((label_bijective hk).1 (mem_inter.mp hum).2)
  have he (i : I) : (B i).card = (H.members k (H.edges t) (A i)).card :=
    card_image_of_injOn (fun _ hu _ hv => (label_bijective hk).2.1 (mem_inter.mp hu).2
      (mem_inter.mp hv).2)
  have harm (u) : H.holder (H.edges t) u ⊆ H.holder (S ∪ H.edges t) u :=
    part_grow subset_union_right _
  have hone (i : I) (hi : i ∈ J) : (B i ∩ T).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro U hu W hw
    obtain ⟨hu,hu'⟩ := mem_inter.mp hu
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hwm,rfl⟩ := mem_image.mp hw
    have hh := (hconn i hi).mono (show S ⊆ S ∪ H.edges t from subset_union_left)
      w (mem_inter.mp hwm).1 u (mem_inter.mp hum).1
    have hb : H.holder (S ∪ H.edges t) u ∈ H.G.blocks (S ∪ H.edges t) G :=
      block_mem (ht.sub hu') (H.G.self_part _ _)
    exact ht.unique _ hb _ hu' (harm _) _ hw' (hh ▸ harm w)
  have hp : (↑J : Set I).PairwiseDisjoint (fun i => B i \ T) := by
    intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro U hu hu'
    obtain ⟨u,hu,huU⟩ := mem_image.mp (mem_sdiff.mp hu).1
    obtain ⟨v,hv,hvU⟩ := mem_image.mp (mem_sdiff.mp hu').1
    obtain ⟨hu,hu'⟩ := mem_inter.mp hu
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    have hh := (label_bijective hk).2.1 hu' hv' (huU.trans hvU.symm)
    exact disjoint_left.mp (ha hi hj hne) hu (hh.symm ▸ hv)
  have hsub : J.biUnion (fun i => B i \ T) ⊆ G \ T := by
    intro U hu
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hu
    exact sdiff_subset_sdiff (hs i) Subset.rfl h
  have hcard : (∑ i ∈ J, ((B i \ T).card:ℝ)) ≤ ((G \ T).card:ℝ) := by
    have h := card_le_card hsub
    rw [card_biUnion hp] at h
    exact_mod_cast h
  rw [card_sdiff_of_subset ht.sub,Nat.cast_sub (card_le_card ht.sub),ht.size] at hcard
  refine le_trans (sum_le_sum fun i hi => ?_) hcard
  rw [groupUnits,← he i]
  refine max_le ?_ (Nat.cast_nonneg _)
  have h : (B i).card ≤ (B i \ T).card + 1 := by
    rw [← card_sdiff_add_card_inter (B i) T]
    exact Nat.add_le_add_left (hone i hi) _
  exact sub_le_iff_le_add.mpr (by exact_mod_cast h)

theorem integrated_group_rank (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (ha : (↑J : Set I).PairwiseDisjoint A) (hconn : ∀ i ∈ J, H.connects S (A i)) :
    ∑ i ∈ J, H.groupCredit k L (A i) ≤ 2 * H.G.savedRank S L := by
  induction hist with
  | done => simp [groupCredit,integrate,savedRank]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    have hh := group_phase (hk t) ha hconn x
    rw [ht] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    simp only [groupCredit,integrate,savedRank,chargeBlocks,List.map_cons,List.sum_cons,
      mul_add,sum_add_distrib,← mul_sum] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

/-- Accounting for actual physical purchases, one per disjoint group. -/
theorem integrated_group_gain [LinearOrder I] (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (ha : (↑J : Set I).PairwiseDisjoint A)
    (Q : I → Finset E) (hconn : ∀ i ∈ J, H.connects (Q i) (A i)) :
    ∑ i ∈ J, (H.groupCredit k L (A i) - price c (Q i)) ≤
      2 * H.G.savedRank (J.biUnion Q) L - price c (J.biUnion Q) := by
  rw [sum_sub_distrib]
  exact sub_le_sub (integrated_group_rank hist hs hk ha (fun i hi =>
    (hconn i hi).mono (fun e he => mem_biUnion.mpr ⟨i,hi,he⟩))) (union_price hist.cost_nonneg J)

end ForestBCR.Pruning.Run
end
