import ForestBCR.PruningSources
import ForestBCR.Purchases
import ForestBCR.Numerics

/-!
Packing after deletion. For the existential argument we can minimize
the price of the purchased network plus A times the remaining lifetime
over all feasible pairs. This simultaneously enforces every network
test, with no subdivision or ordering of the tests needed.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset Network
open Params (A)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {u v : D × Bool} {k : Finset E → Finset V → D} {P N : Finset E}
    {c : E → ℝ} {S I : Finset (D × Bool)}

def present (H : Run V E D R) (k : Finset E → Finset V → D) (t : ℕ) (u : D × Bool) :=
  H.block t (H.loc u) ∈ H.parts t ∧ k (H.edges t) (H.block t (H.loc u)) = u.1

omit [Fintype D] in
lemma present_inj (hk : H.Primary t (k (H.edges t))) (hu : H.present k t u)
    (hv : H.present k t v) (he : H.block t (H.loc u) = H.block t (H.loc v)) : u = v := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  have hij : i = j := hu.2.symm.trans ((congrArg (k (H.edges t)) he).trans hv.2)
  subst j
  have hl : H.live t (i,a).1 := hu.2 ▸ hk.live _ hu.1
  have hab := live_tip (i:=i) (a:=a) (b:=b) hl (H.self _ _)
      (((H.part_block _ _).mem _).mpr he.symm) (H.part_block _ _)
  rw [hab]

lemma last_present (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hi : I.Nonempty) :
    ∃ v ∈ I, ∀ u ∈ I, ∀ t, H.present k t u → H.present k t v := by
  have bef (s t) (u) (hle : s ≤ t) (hu : H.present k t u) : H.present k s u :=
    primary_earlier (u:=u) hk (prefix_all hs ho _) hle hu.1 hu.2
  induction I using Finset.induction_on with
  | empty => exact (not_nonempty_empty hi).elim
  | @insert u I hu ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨v,hv,hl⟩ := ih h
    by_cases hn : ∀ t, H.present k t u → H.present k t v
    · refine ⟨v,mem_insert_of_mem hv,fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl|hw
      · exact hn
      · exact hl _ hw
    push Not at hn
    obtain ⟨s,hs',hs''⟩ := hn
    refine ⟨u,mem_insert_self _ _,fun w hw t ht => ?_⟩
    rcases mem_insert.mp hw with rfl|hw
    · exact ht
    · exact bef _ _ _ (le_of_not_ge (fun he => hs'' (bef s t v he (hl _ hw _ ht)))) hs'

def Represents (H : Run V E D R) (k : Finset E → Finset V → D) (S : Finset (D × Bool))
    (N : Finset E) :=
  ∀ t u, H.present k t u → ∃ v ∈ S, H.present k t v ∧ H.G.part N (H.loc v) = H.G.part N (H.loc u)

omit [Fintype E] [Fintype D] [LinearOrder D] in
lemma part_lift {G : Network V E D} {a b : V} (hp : P ⊆ N)
    (he : G.part P a = G.part P b) : G.part N a = G.part N b :=
  part_eq (part_grow hp b (by rw [← he]; exact G.self_part _ _))

lemma Represents.card (hr : H.Represents k S N) (hk : H.Primary t (k (H.edges t))) :
    let B := H.G.growing H.x.total (H.edges t)
    (Sᶜ.filter (H.present k t)).card + (H.G.blocks (N ∪ H.edges t) B).card ≤ B.card := by
  intro B
  let T := Sᶜ.filter (H.present k t)
  let U := T.image fun u => H.block t (H.loc u)
  have hc : U.card = T.card := by
    refine card_image_iff.mpr fun u hu v hv he => ?_
    exact present_inj hk (mem_filter.mp hu).2 (mem_filter.mp hv).2 he
  have hs : U ⊆ B := by
    intro W hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact H.G.growth_sub _ _ (mem_filter.mp hu).2.1
  let X := N ∪ H.edges t
  have hb : H.G.blocks X B ⊆ H.G.blocks X (B \ U) := by
    intro W hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨Y,hy,h⟩ := mem_biUnion.mp ha
    by_cases hn : Y ∈ U
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
      obtain ⟨v,hv,hv',he⟩ := hr _ _ (mem_filter.mp hu).2
      have hh : H.G.part X a = H.G.part X (H.loc v) :=
        (part_eq (part_grow (S:=H.edges t) subset_union_right _ h)).trans
          (part_lift subset_union_left he.symm)
      rw [hh]
      refine block_mem (U:=H.block t (H.loc v)) (mem_sdiff.mpr
        ⟨H.G.growth_sub _ _ hv'.1,?_⟩) (H.self _ _)
      intro he'
      obtain ⟨w,hw,heq⟩ := mem_image.mp he'
      have h' := present_inj hk (mem_filter.mp hw).2 hv' heq
      exact mem_compl.mp (mem_filter.mp hw).1 (h'.symm ▸ hv)
    · exact block_mem (mem_sdiff.mpr ⟨hy,hn⟩) h
  have hb' : (H.G.blocks X B).card ≤ (B \ U).card :=
    (card_le_card hb).trans (block_count (P:=H.edges t) subset_union_right
      (fun _ hw => (mem_filter.mp (mem_sdiff.mp hw).1).1))
  change T.card + (H.G.blocks X B).card ≤ _
  rw [← hc]
  exact (Nat.add_le_add_left hb' _).trans_eq (by rw [add_comm,card_sdiff_add_card_eq_card hs])

lemma Represents.rank (hr : H.Represents k S N)
    (h : H.G.History H.x.total P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    ∑ u ∈ Sᶜ, H.lifetime k L u ≤ H.G.savedRank N L := by
  induction h with
  | done => simp [lifetime,integrate,savedRank]
  | @next P c d e L hd _ _ _ ih =>
    have hh := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    obtain ⟨t,he⟩ := hs _ List.mem_cons_self
    change H.edges t = P at he
    subst P
    simp only [lifetime,integrate,savedRank,chargeBlocks,List.map_cons,List.sum_cons,
      sum_add_distrib] at hh ⊢
    refine add_le_add ?_ hh
    rw [← mul_sum, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hd
    have hc := hr.card (hk t)
    have he : (∑ u ∈ Sᶜ, if H.present k t u then (1:ℝ) else 0) ≤
        (H.G.growing H.x.total (H.edges t)).card -
        ((H.G.blocks (N ∪ H.edges t) (H.G.growing H.x.total (H.edges t))).card:ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_sub_iff_add_le]
      exact_mod_cast hc
    refine le_trans (sum_le_sum fun u _ => ?_) he
    split
    · next hu => rw [ite_eq_left (show H.present k t u from hu)]
    · split <;> simp


def Packed (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (S : Finset (D × Bool)) :=
  ∀ (I : Finset (D × Bool)), I ⊆ S → ∀ N : Finset E,
    (∀ u ∈ I, ∀ v ∈ I, H.G.part N (H.loc u) = H.G.part N (H.loc v)) →
    ∀ l : D × Bool → ℝ, (∀ u ∈ I, l u ≤ H.lifetime k L u) →
      A * ((∑ u ∈ I, l u) - peak l I) ≤ price c N

theorem deletion (h : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) {t₀ : ℝ}
    (ht : ∀ N, 2 * H.G.savedRank N L - price c N ≤ t₀) :
    ∃ S, H.Packed k L c S ∧ ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t₀ / (2-A) := by
  let M := univ.filter fun p : Finset (D × Bool) × Finset E => H.Represents k p.1 p.2
  have hfull : (univ,∅) ∈ M :=
    mem_filter.mpr ⟨mem_univ _, fun _ u hu => ⟨u,mem_univ _,hu,rfl⟩⟩
  let f (p : Finset (D × Bool) × Finset E) :=
    price c p.2 + A * ∑ u ∈ p.1, H.lifetime k L u
  obtain ⟨⟨S,N⟩,hm,hmin⟩ := M.exists_min_image f ⟨_,hfull⟩
  have hr : H.Represents k S N := (mem_filter.mp hm).2
  refine ⟨S,?_,?_⟩
  · intro I hi X hX l hl
    rcases I.eq_empty_or_nonempty with h0|hne
    · have hnn : 0 ≤ price c X := sum_nonneg fun e _ => h.cost_nonneg e
      rw [h0,sum_empty]
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [A])
        (sub_nonpos.mpr (peak_nonneg ..))).trans hnn
    obtain ⟨v,hv,hv'⟩ := last_present hs ho hk hne
    let T := I.erase v
    have hsub : T ⊆ S := (erase_subset ..).trans hi
    have hnew : (S \ T,N ∪ X) ∈ M := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro t u hu
      obtain ⟨w,hw,hw',he⟩ := hr _ _ hu
      by_cases hw'' : w ∈ T
      · have hwI := (mem_erase.mp hw'').2
        exact ⟨v,mem_sdiff.mpr ⟨hi hv,notMem_erase _ _⟩,hv' w hwI t hw',
          (part_lift subset_union_right (hX v hv w hwI)).trans (part_lift subset_union_left he)⟩
      exact ⟨w,mem_sdiff.mpr ⟨hw,hw''⟩,hw',part_lift subset_union_left he⟩
    have hh := hmin _ hnew
    change price c N + A * ∑ u ∈ S, H.lifetime k L u ≤
      price c (N ∪ X) + A * ∑ u ∈ S \ T, H.lifetime k L u at hh
    rw [← sum_sdiff hsub,mul_add] at hh
    have hle : (∑ u ∈ I, l u) - peak l I ≤ ∑ u ∈ T, H.lifetime k L u := by
      rw [← add_sum_erase _ _ hv]
      have hterm : l v ≤ peak l I := le_peak hv
      have hh' : ∑ u ∈ T, l u ≤ ∑ u ∈ T, H.lifetime k L u :=
        sum_le_sum fun u hu => hl _ (mem_erase.mp hu).2
      unfold T at hh' ⊢
      linarith only [hterm,hh']
    exact (mul_le_mul_of_nonneg_left hle (by norm_num [A] : 0 ≤ A)).trans
      (by linarith only [hh,price_union h.cost_nonneg N X])
  · have hh := hmin _ hfull
    change price c N + A * ∑ u ∈ S, H.lifetime k L u ≤
      price c ∅ + A * ∑ u, H.lifetime k L u at hh
    rw [← sum_add_sum_compl S,show price c ∅ = 0 by simp [price]] at hh
    have hrank := hr.rank h hs.covers hk
    rw [le_div_iff₀ (by norm_num [A] : 0 < 2 - A)]
    linarith only [ht N,hh,hrank]

end ForestBCR.Pruning.Run
