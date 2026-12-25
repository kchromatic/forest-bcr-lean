import ForestBCR.PruningPieces
import ForestBCR.BundleRank
import ForestBCR.WidthProfiles
import ForestBCR.Suffix

/-!
Physical centers for the exterior estimate. Attachment credit can be
computed directly as twice the joint active time of the label and the
owner. This works unchanged when several rows use the same label.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset Network Selection CenterTrials
open scoped Classical
variable {V E D R X : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t : ℕ} {u : D × Bool} {k : Finset E → Finset V → D} {P N : Finset E}
    {c x : E → ℝ} {S : Finset (D × Bool)} {i : D} {v : V}

def joint (H : Run V E D R) (k : Finset E → Finset V → D)
    (P : Finset E) (i : D) (u : D × Bool) : ℝ :=
  if i ∈ H.G.separated P ∧ u ∈ H.labels k P then 1 else 0

def together (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (i : D) (u : D × Bool) :=
  integrate L (fun P => H.joint k P i u)

lemma min_le_together (h : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (r i u) :
    min (H.duration k L r u) (H.G.meetTime L i) ≤ H.together k L i u := by
  by_cases he : ∀ t, u ∈ H.sources k r (H.edges t) → H.live t i
  · apply (min_le_left ..).trans
    apply h.on_phases
    intro a ha
    obtain ⟨t,ht⟩ := hs.covers a ha
    rw [← ht,joint]
    split
    · next hu =>
        obtain ⟨hp,he',_⟩ := mem_sources.mp hu
        rw [ite_eq_left ⟨mem_filter.mpr ⟨mem_univ _,he t hu⟩,label_iff.mpr ⟨hp,he'⟩⟩]
    · split <;> simp
  push Not at he
  obtain ⟨t,hu,hd⟩ := he
  apply (min_le_right ..).trans
  apply h.on_phases
  intro a ha
  obtain ⟨s,hp⟩ := hs.covers a ha
  rw [← hp,joint,delay]
  split
  · next hi =>
      have hl : H.live s i := (mem_filter.mp hi).2
      have hle : s ≤ t := le_of_not_ge (fun h => hd (hl.earlier h))
      obtain ⟨hm,he',_⟩ := mem_sources.mp (sources_earlier hk (prefix_all hs ho t) hle r hu)
      rw [ite_eq_left ⟨hi,label_iff.mpr ⟨hm,he'⟩⟩]
  · split <;> simp

def pairSet (i : D) : Finset (D × Bool) := {(i,false),(i,true)}

def ownerPart (H : Run V E D R) (L : List (Phase V E)) (i : D) (v : V) :=
  2 * integrate L fun P => H.G.delay P i - H.G.missed P i v

lemma attach_phase (hk : H.Primary t (k (H.edges t))) (v : V)
    (hn : ∀ u ∈ S, u.1 ≠ i) :
    H.G.delay (H.edges t) i - H.G.missed (H.edges t) i v +
      (∑ u ∈ S, H.joint k (H.edges t) i u) ≤
      H.groupUnits k (H.edges t) (pairSet i ∪ S) := by
  let P := H.edges t
  by_cases hi : i ∈ H.G.separated P
  · have hl : H.live t i := (mem_filter.mp hi).2
    have hh (b) : (if (i,b) ∈ H.labels k P then (1:ℝ) else 0) +
        omitUnit (k P) i (H.block t (H.tip i b)) = 1 := by
      have hm : (i,b) ∈ H.labels k P ↔ k P (H.block t (H.tip i b)) = i :=
        label_iff.trans (and_iff_right (hl.mem (U:=H.block t (H.tip i b)) ⟨b,rfl⟩))
      by_cases he : k P (H.block t (H.tip i b)) = i <;> simp [hm,omitUnit,he]
    have hgap := hk.omit_count hl v
    have hn' : 0 ≤ H.rootUnit (k P) t i v := by unfold rootUnit; split <;> simp
    have hdis : Disjoint (pairSet i) S := by
      refine disjoint_left.mpr fun u hu hs => hn u hs ?_
      simp [pairSet] at hu
      rcases hu with rfl|rfl <;> rfl
    have hc : ((H.members k P (pairSet i ∪ S)).card:ℝ) =
        ∑ u ∈ pairSet i ∪ S, if u ∈ H.labels k P then (1:ℝ) else 0 := by
      rw [sum_boole,filter_mem_eq_inter]; rfl
    rw [sum_union hdis,pairSet,sum_pair (by simp)] at hc
    change H.G.delay P i - H.G.missed P i v + (∑ u ∈ S, H.joint k P i u) ≤ H.groupUnits k P _
    rw [groupUnits,pairSet,hc]
    apply le_max_of_le_left
    have h1 := hh false
    have h2 := hh true
    simp only [joint,delay,hi,true_and]
    simp only [P,tip,Bool.false_eq_true,ite_false,ite_true] at hgap h1 h2 hn' ⊢
    linarith only [hgap,h1,h2,hn']
  · apply le_max_of_le_right
    change i ∉ H.G.separated (H.edges t) at hi
    simp [joint,delay,missed,hi]

lemma attach_credit (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (v : V) (hn : ∀ u ∈ S, u.1 ≠ i) :
    H.ownerPart L i v + (∑ u ∈ S, 2 * H.together k L i u) ≤
      H.groupCredit k L (pairSet i ∪ S) := by
  induction hist with
  | done => simp [ownerPart,together,groupCredit,integrate]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    have hh := attach_phase (hk t) v hn
    rw [ht] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    simp only [ownerPart,together,groupCredit,integrate,List.map_cons,List.sum_cons,
      mul_add,sum_add_distrib,← mul_sum] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

def extOffers (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (u : D × Bool) (i : D) (N : Finset E) :=
  (univ.filter fun T => H.G.part (N ∪ T) (H.loc u) = H.G.part (N ∪ T) (H.G.first i)).image
      fun T => 2 * H.together k L i u - price c T

def extBid (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (u : D × Bool) (i : D) (N : Finset E) :=
  Levels.highest (H.extOffers k L c u i N)

lemma extBid_nn (H : Run V E D R) (k L c u i N) : 0 ≤ H.extBid k L c u i N :=
  Levels.highest_nn _

lemma extBid_offer (he : H.G.part (N ∪ P) (H.loc u) = H.G.part (N ∪ P) (H.G.first i)) :
    2 * H.together k L i u - price c P ≤ H.extBid k L c u i N :=
  by
    unfold extBid Levels.highest
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)

lemma extBid_realized (he : H.extBid k L c u i N ≠ 0) :
    ∃ T, H.G.part (N ∪ T) (H.loc u) = H.G.part (N ∪ T) (H.G.first i) ∧
      H.extBid k L c u i N = 2 * H.together k L i u - price c T := by
  have hh : H.extBid k L c u i N ∈ insert 0 (H.extOffers k L c u i N) := max'_mem _ (insert_nonempty _ _)
  obtain ⟨T,ht,hb⟩ := mem_image.mp ((mem_insert.mp hh).resolve_left he)
  exact ⟨T,(mem_filter.mp ht).2,hb.symm⟩

variable [Fintype X]

structure Original (H : Run V E D R) (X : Type) [Fintype X] where
  centers : Centers D X
  row : X → R
  path : D → X → Finset E
  pair : ∀ i x, 0 < centers.wt i x →
    H.G.part (path i x) (H.G.second i) = H.G.part (path i x) (H.G.first i)

namespace Original
variable (d : H.Original X)

def trial (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ) :
    Trial D X (D × Bool) where
  centers := d.centers
  centerScore i y := H.ownerPart L i (H.root (d.row y)) - price c (d.path i y)
  attach := Prod.fst
  gain u i y := H.extBid k L c u i (d.path i y)

def bundle (s : D → Option X) (i : D) :=
  match s i with
  | none => ∅
  | some y => d.path i y

def selected (s : D → Option X) := univ.filter fun i => s i ≠ none

def best (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ)
    (s : D → Option X) (u : D × Bool) :=
  Attach.best u.1 ((d.trial k L c).gain u) s

variable {s : D → Option X}

lemma best_realized (he : d.best k L c s u ≠ 0) :
    ∃ i T, s u.1 = none ∧ i ∈ selected s ∧
    H.G.part (d.bundle s i ∪ T) (H.loc u) = H.G.part (d.bundle s i ∪ T) (H.G.first i) ∧
    d.best k L c s u = 2 * H.together k L i u - price c T := by
  have hh : d.best k L c s u ∈ insert 0
      (univ.image fun i => Attach.value ((d.trial k L c).gain u) i (s i)) := by
    unfold best Attach.best
    split
    · exact max'_mem _ _
    · exact mem_insert_self _ _
  obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_insert.mp hh).resolve_left he)
  have hn : s u.1 = none := by
    by_contra hn
    simp [best,Attach.best,hn] at he
  cases h : s i with
  | none =>
    rw [h] at hi
    exact (he hi.symm).elim
  | some y =>
    rw [h,Attach.value] at hi
    change max (H.extBid k L c u i (d.path i y)) 0 = d.best k L c s u at hi
    rw [max_eq_left (H.extBid_nn ..)] at hi
    obtain ⟨T,hT,hb⟩ := extBid_realized (hi.trans_ne he)
    exact ⟨i,T,hn,by simp [selected,h],by simpa [bundle,h] using hT,hi.symm.trans hb⟩

def claimed (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ)
    (s : D → Option X) := univ.filter fun u => d.best k L c s u ≠ 0

def credit (L : List (Phase V E)) (c : E → ℝ) (s : D → Option X) (i : D) :=
  Centers.fixed (fun i y => H.ownerPart L i (H.root (d.row y)) - price c (d.path i y)) i (s i)

lemma score (k L c s) :
    Centers.score (d.trial k L c).centerScore (d.trial k L c).attach (d.trial k L c).gain s =
      (∑ i ∈ selected s, d.credit L c s i) + ∑ u ∈ d.claimed k L c s, d.best k L c s u := by
  symm
  exact congrArg₂ (· + ·)
    (sum_subset (f:=d.credit L c s) (subset_univ (selected s)) fun i _ hi => by
      have hh : s i = none := by simpa [selected] using hi
      simp [credit,hh,Centers.fixed])
    (sum_subset (f:=d.best k L c s) (subset_univ (d.claimed k L c s))
      fun u _ hu => by simpa [claimed] using hu)

omit [Fintype E] [Fintype X] in
lemma union_many {I : Type} (hc : ∀ e, 0 ≤ c e) (T : Finset I) (B : I → Finset E) :
    price c (T.biUnion B) ≤ ∑ u ∈ T, price c (B u) := by
  induction T using Finset.induction_on with
  | empty => simp [price]
  | @insert u T hu ih =>
    rw [biUnion_insert,sum_insert hu]
    exact (price_union hc _ _).trans (add_le_add le_rfl ih)

omit [Fintype D] [LinearOrder D] in
lemma positive (hs : ∀ i, 0 < d.centers.choose.wt i (s i)) {y}
    (hi : s i = some y) : 0 < d.centers.wt i y := by
  have hh := hs i
  rw [hi] at hh
  change 0 < Params.p * d.centers.wt i y at hh
  exact pos_of_mul_pos_right hh (by norm_num [Params.p])

theorem valid_score [Nonempty D] (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) {t₀ : ℝ}
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀)
    (hw : ∀ i, 0 < d.centers.choose.wt i (s i)) :
    Centers.score (d.trial k L c).centerScore (d.trial k L c).attach (d.trial k L c).gain s ≤ t₀ := by
  let J := selected s
  let I := d.claimed k L c s
  have hex (u) (hu : u ∈ I) := d.best_realized (mem_filter.mp hu).2
  choose! f B hg using hex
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
  rw [d.score]
  change ∑ i ∈ J, d.credit L c s i + ∑ u ∈ I, d.best k L c s u ≤ _
  rw [← hsum,← sum_add_distrib]
  refine le_trans ?_ ((integrated_group_gain hist hs.covers hk hdis Q hconn).trans (ht _))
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

theorem predicted [Nonempty D] (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) {t₀ : ℝ}
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀) :
    (d.trial k L c).predicted ≤ t₀ := by
  obtain ⟨s,hw,he⟩ := (d.trial k L c).attain
  exact he.trans (d.valid_score hist hs hk ht hw)
end Original
end ForestBCR.Pruning.Run
