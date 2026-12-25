import ForestBCR.Purchases

/-!
# Rank credit of purchases connecting demand pairs to roots

Within each contracted block choose a sink with latest primary demand.
All primary arms other than the sink can contribute one unit of rank.
If the pair receives the additional credit from the root part then that
part has later primary, so neither of the pair's arms was lost as a sink.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {P S : Finset E}
    {A : Finset (Finset V)} {U W : Finset V}

theorem maps_block (hs : P ⊆ S) (hu : U ∈ G.parts P) {v : V} (hv : v ∈ U) :
    U ⊆ G.part S v := by
  rw [← (mem_part_iff_eq hu v).mp hv]
  exact part_grow hs v

theorem has_block (hs : P ⊆ S) (ha : A ⊆ G.parts P) (hU : U ∈ A) :
    ∃ B ∈ G.blocks S A, U ⊆ B := by
  obtain ⟨v,_,he⟩ := mem_image.mp (ha hU)
  have hv := he ▸ G.self_part P v
  exact ⟨_,block_mem hU hv,maps_block hs (ha hU) hv⟩

theorem unique_block (ha : A ⊆ G.parts P) (hu : U ∈ A)
    {B B' : Finset V} (hb : B ∈ G.blocks S A) (hb' : B' ∈ G.blocks S A)
    (h : U ⊆ B) (h' : U ⊆ B') : B = B' := by
  obtain ⟨v,_,he⟩ := mem_image.mp (ha hu)
  have hv := he ▸ G.self_part P v
  exact ((mem_part_iff_eq (G.blocks_parts _ _ hb) v).mp (h hv)).symm.trans
    ((mem_part_iff_eq (G.blocks_parts _ _ hb') v).mp (h' hv))

variable [LinearOrder D]
structure Sinks (G : Network V E D) (A : Finset (Finset V)) (S : Finset E)
    (k : Finset V → D) (T : Finset (Finset V)) : Prop where
  sub : T ⊆ A
  size : T.card = (G.blocks S A).card
  unique : ∀ B ∈ G.blocks S A, ∀ U ∈ T, U ⊆ B → ∀ W ∈ T, W ⊆ B → U = W
  top : ∀ B ∈ G.blocks S A, ∀ U ∈ T, U ⊆ B → ∀ W ∈ A, W ⊆ B → k W ≤ k U

theorem sinks (hs : P ⊆ S) (ha : A ⊆ G.parts P) (k : Finset V → D) :
    ∃ T, G.Sinks A S k T := by
  have hex (B) (hb : B ∈ G.blocks S A) : ∃ U ∈ A, U ⊆ B ∧ ∀ W ∈ A, W ⊆ B → k W ≤ k U := by
    have hh : (A.filter fun U => U ⊆ B).Nonempty := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨U,hu,h⟩ := mem_biUnion.mp hv
      exact ⟨U,mem_filter.mpr ⟨hu,maps_block hs (ha hu) h⟩⟩
    obtain ⟨U,hu,hm⟩ := exists_max_image _ k hh
    exact ⟨U,(mem_filter.mp hu).1,(mem_filter.mp hu).2,fun W hw h => hm _ (mem_filter.mpr ⟨hw,h⟩)⟩
  choose! f hf hf' ht using hex
  have fixed (B) (hb : B ∈ G.blocks S A) (U) (hu : U ∈ (G.blocks S A).image f)
      (h : U ⊆ B) : U = f B := by
    obtain ⟨B',hb',rfl⟩ := mem_image.mp hu
    exact congrArg f (unique_block ha (hf _ hb') hb' hb (hf' _ hb') h)
  refine ⟨(G.blocks S A).image f,?_,?_,?_,?_⟩
  · intro U hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    exact hf _ hb
  · apply card_image_iff.mpr
    intro B hb B' hb' heq
    exact unique_block ha (hf _ hb) hb hb' (hf' _ hb) (heq.symm ▸ hf' _ hb')
  · intro B hb U hu h W hw hw'
    exact (fixed B hb U hu h).trans (fixed B hb W hw hw').symm
  · intro B hb U hu h W hw hw'
    rw [fixed B hb U hu h]
    exact ht _ hb _ hw hw'
end ForestBCR.Network

namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i : D} {t : ℕ} {S : Finset E}
    {U W : Finset V} {k : Finset V → D} {T : Finset (Finset V)}

def pay (T : Finset (Finset V)) (k : Finset V → D) (i : D) (U : Finset V) : ℝ :=
  if U ∉ T ∧ k U = i then 1 else 0
def omitUnit (k : Finset V → D) (i : D) (U : Finset V) : ℝ :=
  if k U ≠ i then 1 else 0
def rootUnit (H : Run V E D R) (k : Finset V → D) (t : ℕ) (i : D) (v : V) : ℝ :=
  if H.block t v ∈ H.parts t ∧ ¬H.arm t i (H.block t v) ∧ k (H.block t v) < i then 1 else 0

def earned (G : Network V E D) (P : Finset E) (i : D) (v : V) :=
  G.delay P i + G.third P i v - G.missed P i v

omit [Fintype D] in
theorem Primary.one_arm (hk : H.Primary t k) (hi : H.live t i) (ha : H.arm t i U) (v : V) :
    omitUnit k i U ≤ H.G.lost v U i := by
  by_cases hn : k U = i
  · simp [omitUnit,hn,lost]; split <;> simp
  have hh := (hk.live U (hi.mem ha)).split (hk.arm U (hi.mem ha))
  have hs : H.G.secondary U i :=
    ⟨k U,lt_of_le_of_ne (hk.first _ (hi.mem ha) i hi ha) hn,hh⟩
  simp [omitUnit,hn,lost,hs,Network.split_opposite (hi.split ha) v]

theorem Primary.omit_count (hk : H.Primary t k) (hi : H.live t i) (v : V) :
    omitUnit k i (H.block t (H.G.first i)) + omitUnit k i (H.block t (H.G.second i)) +
      H.rootUnit k t i v ≤ H.G.missed (H.edges t) i v := by
  let A := H.block t (H.G.first i)
  let B := H.block t (H.G.second i)
  let W := H.block t v
  have ha : H.arm t i A := ⟨false,rfl⟩
  have hb : H.arm t i B := ⟨true,rfl⟩
  have hne : A ≠ B := hi
  have hsub : ({A,B} : Finset (Finset V)) ⊆ H.parts t := by
    simpa [insert_subset_iff] using And.intro (hi.mem ha) (hi.mem hb)
  have hn : i ∈ H.G.separated (H.edges t) := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [missed,ite_eq_left hn,lostPhase]
  have nn (U) : 0 ≤ H.G.lost v U i := by unfold lost; split <;> simp
  have h1 := hk.one_arm hi ha v
  have h2 := hk.one_arm hi hb v
  unfold rootUnit
  split
  next h =>
    obtain ⟨hw,hout,hl⟩ := h
    have hwn : W ∉ ({A,B} : Finset (Finset V)) := by
      intro hh
      rcases mem_insert.mp hh with he|he
      · exact hout ⟨false,he.symm⟩
      · exact hout ⟨true,(mem_singleton.mp he).symm⟩
    have hsec : H.G.secondary W i := ⟨_,hl,(hk.live _ hw).split (hk.arm _ hw)⟩
    have hop : H.G.opposite v W i := by
      refine Or.inl (fun he => hout ⟨false,?_⟩)
      exact (H.part_block _ _).mem _ |>.mp (he.mpr (H.self _ _))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (insert_subset hw hsub) (fun U _ _ => nn U))
    rw [sum_insert hwn,sum_pair hne,lost,ite_eq_left (And.intro hsec hop)]
    rw [add_comm 1]
    exact add_le_add (add_le_add h1 h2) le_rfl
  next =>
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => nn U))
    rw [sum_pair hne,add_zero]
    exact add_le_add h1 h2

def reaches (G : Network V E D) (S : Finset E) (i : D) (v : V) :=
  G.part S (G.first i) = G.part S v ∧ G.part S (G.second i) = G.part S v

omit [Fintype V] [Fintype D] [Fintype E] [Fintype R] in
lemma pay_primary (U) (hU : U ∉ T) : pay T k i U + omitUnit k i U = 1 := by
  by_cases hh : k U = i <;> simp [pay,omitUnit,hU,hh]

omit [Fintype V] [Fintype D] [Fintype E] [Fintype R] in
lemma pay_nonneg (T) (k : Finset V → D) (i U) : 0 ≤ pay T k i U :=
  by unfold pay; split <;> simp

/-- Single selected representative, with an arbitrary choice of root. -/
theorem Primary.charge_one (hk : H.Primary t k)
    (hj : H.G.Sinks (H.parts t) (S ∪ H.edges t) k T)
    {v : V} (hr : reaches H.G (S ∪ H.edges t) i v) :
    earned H.G (H.edges t) i v ≤ ∑ U ∈ H.parts t, pay T k i U := by
  by_cases h : i ∈ H.G.separated (H.edges t)
  case neg =>
    simpa [earned,delay,third,missed,h] using
      sum_nonneg (s:=H.parts t) (fun U _ => pay_nonneg T k i U)
  have hi : H.live t i := (mem_filter.mp h).2
  let A := H.block t (H.G.first i)
  let B := H.block t (H.G.second i)
  let W := H.block t v
  let Z := H.G.part (S ∪ H.edges t) v
  have ha : H.arm t i A := ⟨false,rfl⟩
  have hb : H.arm t i B := ⟨true,rfl⟩
  have hne : A ≠ B := hi
  have hsub : ({A,B} : Finset (Finset V)) ⊆ H.parts t := by
    simpa [insert_subset_iff] using And.intro (hi.mem ha) (hi.mem hb)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => pay_nonneg T k i U))
  rw [sum_pair hne,earned,delay,ite_eq_left h]
  have sub : H.edges t ⊆ S ∪ H.edges t := subset_union_right
  have haZ : A ⊆ Z := by
    unfold Z; rw [← hr.1]; exact part_grow sub _
  have hbZ : B ⊆ Z := by
    unfold Z; rw [← hr.2]; exact part_grow sub _
  have hWZ : W ⊆ Z := part_grow sub _
  have hz : Z ∈ H.G.blocks (S ∪ H.edges t) (H.parts t) := by
    unfold Z; rw [← hr.1]; exact block_mem (hi.mem ha) (H.self _ _)
  have hsep : A ∈ T → B ∉ T := fun ha' hb' => hne (hj.unique Z hz _ ha' haZ _ hb' hbZ)
  have hmi : omitUnit k i A + omitUnit k i B + H.rootUnit k t i v ≤
      H.G.missed (H.edges t) i v := hk.omit_count hi v
  let p U := pay T k i U + omitUnit k i U
  have hn (U) : 0 ≤ p U := add_nonneg (pay_nonneg _ _ _ _)
    (by unfold omitUnit; split <;> simp)
  have hone : 1 ≤ p A + p B := by
    by_cases hA : A ∈ T
    · exact le_add_of_nonneg_of_le (hn A) (pay_primary _ (hsep hA)).ge
    · exact le_add_of_le_of_nonneg (pay_primary _ hA).ge (hn B)
  suffices hh : 1 + H.G.third (H.edges t) i v ≤ p A + p B + H.rootUnit k t i v by
    unfold p at hh; linarith
  by_cases ht : W ∈ H.parts t ∧ W ≠ A ∧ W ≠ B
  · have hnot : ¬ H.arm t i W := by
      rintro ⟨b,hb'⟩
      cases b
      · exact ht.2.1 hb'.symm
      · exact ht.2.2 hb'.symm
    have hu : H.G.third (H.edges t) i v = 1 := ite_eq_left ⟨h,ht⟩
    rw [hu]
    rcases lt_or_ge (k W) i with hl|hl
    · have hR : H.rootUnit k t i v = 1 := ite_eq_left ⟨ht.1,hnot,hl⟩
      linarith
    have hgt : i < k W := lt_of_le_of_ne hl (fun he => hnot (he.symm ▸ hk.arm W ht.1))
    have full (U) (hU : U ⊆ Z) : p U = 1 := by
      by_cases hh : U ∈ T
      · have h' := (hgt.trans_le (hj.top Z hz _ hh hU W ht.1 hWZ)).ne'
        simp [p,pay,omitUnit,h']
      exact pay_primary U hh
    have hnn : 0 ≤ H.rootUnit k t i v := by unfold rootUnit; split <;> simp
    rw [full _ haZ,full _ hbZ]
    exact le_add_of_nonneg_right hnn
  · have hu : H.G.third (H.edges t) i v = 0 := ite_eq_right (fun he => ht he.2)
    have hnn : 0 ≤ H.rootUnit k t i v := by unfold rootUnit; split <;> simp
    linarith

theorem Primary.rank (hk : H.Primary t k) (v : D → V) (J : Finset D)
    (hr : ∀ i ∈ J, reaches H.G (S ∪ H.edges t) i (v i)) :
    ∑ i ∈ J, earned H.G (H.edges t) i (v i) ≤
      ((H.parts t).card:ℝ) - (H.G.blocks (S ∪ H.edges t) (H.parts t)).card := by
  obtain ⟨T,ht⟩ := sinks (G:=H.G) (P:=H.edges t) (S:=S ∪ H.edges t)
    (A:=H.parts t) subset_union_right (filter_subset _ _) k
  apply le_trans (sum_le_sum fun i hi => hk.charge_one ht (hr i hi))
  rw [sum_comm]
  have hx (U) : ∑ i ∈ J, pay T k i U ≤ if U ∉ T then (1:ℝ) else 0 := by
    by_cases h : U ∈ T
    · simp [pay,h]
    · simp [pay,h]; split <;> norm_num
  apply le_trans (sum_le_sum fun U _ => hx U)
  rw [sum_boole]
  have he : {U ∈ H.parts t | U ∉ T} = H.parts t \ T := by ext; simp
  rw [he,card_sdiff_of_subset ht.sub,Nat.cast_sub (card_le_card ht.sub),ht.size]

omit [Fintype D] [LinearOrder D] in
theorem blocks_mono {A B : Finset (Finset V)} {P : Finset E}
    (ha : A ⊆ B) (hb : B ⊆ H.G.parts P) :
    (H.G.blocks (S ∪ P) B).card + A.card ≤
      (H.G.blocks (S ∪ P) A).card + B.card := by
  have hh : H.G.blocks (S ∪ P) B = H.G.blocks (S ∪ P) A ∪ H.G.blocks (S ∪ P) (B \ A) := by
    conv_lhs => rw [← sdiff_union_of_subset ha]
    rw [blocks,union_biUnion,image_union,union_comm]
    rfl
  have hsmall := block_count (G:=H.G) (S:=S ∪ P) (P:=P)
    subset_union_right ((sdiff_subset (s:=B) (t:=A)).trans hb)
  rw [hh]
  have he := card_union_le (H.G.blocks (S ∪ P) A) (H.G.blocks (S ∪ P) (B \ A))
  rw [card_sdiff_of_subset ha] at hsmall
  have h := card_le_card ha
  omega

omit [Fintype D] [LinearOrder D] in
theorem reach_more {P : Finset E} {v : V} (hr : reaches H.G S i v) :
    reaches H.G (S ∪ P) i v := by
  have hh (u) (hu : H.G.part S u = H.G.part S v) : H.G.part (S ∪ P) u = H.G.part (S ∪ P) v :=
    part_eq (part_grow subset_union_left v ((mem_part_iff_eq (H.G.mem_parts S v) u).mpr hu))
  exact ⟨hh _ hr.1,hh _ hr.2⟩

def rootCredit (G : Network V E D) (L : List (Phase V E)) (i : D) (v : V) :=
  2 * integrate L (fun P => earned G P i v)

theorem integrated_rank [Nonempty D] {P : Finset E} {L : List (Phase V E)} {c x : E → ℝ}
    (hist : H.G.History x P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (v : D → V) (J : Finset D) (hr : ∀ i ∈ J, reaches H.G S i (v i)) :
    ∑ i ∈ J, rootCredit H.G L i (v i) ≤ 2 * H.G.savedRank S L := by
  induction hist with
  | done => simp [rootCredit,integrate,savedRank]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    obtain ⟨k,hk⟩ := H.primary_exists t
    have hh := hk.rank v J (fun i hi => reach_more (H:=H) (hr i hi))
    unfold parts at hh
    rw [ht] at hh
    have hb := blocks_mono (H:=H) (S:=S) (H.G.growth_sub P x) (filter_subset _ _)
    have hl : ((H.G.blocks (S ∪ P) (H.G.growing x P)).card:ℝ) + (H.G.act P).card ≤
        (H.G.blocks (S ∪ P) (H.G.act P)).card + ((H.G.growing x P).card:ℝ) :=
      by exact_mod_cast hb
    have hrank : (∑ i ∈ J, earned H.G P i (v i)) ≤ (H.G.growing x P).card -
        ((H.G.blocks (S ∪ P) (H.G.growing x P)).card:ℝ) := by linarith
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    simp only [rootCredit,integrate,savedRank,chargeBlocks,List.map_cons,List.sum_cons,
      mul_add,sum_add_distrib,← mul_sum] at hi ⊢
    linarith [mul_le_mul_of_nonneg_left hrank hd]
end ForestBCR.Pruning.Run
