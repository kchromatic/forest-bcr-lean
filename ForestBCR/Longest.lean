import ForestBCR.TriplePurchase

/-!
# Realizing width by a third terminal

The owner of a positive level is the earliest demand whose share reaches
the level. A longest child realizes the width threshold simultaneously
in every growing phase. Comparing actual group credit with the three
lifetimes only uses that the owner's meeting dominates all of them.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {r : R} {i j : D}
    {u : ℝ} {a : D → ℝ} {v : D × Bool} {P : Finset E}
    {k : Finset E → Finset V → D} {t : ℕ} {L : List (Phase V E)} {c x : E → ℝ}

lemma owns.before_lt (hi : owns a u i) : ForestBCR.before a i < u :=
  (min_lt_iff.mp hi.1).resolve_left hi.2.not_gt

lemma owns.first (hi : owns a u i) (hj : u ≤ a j) : i ≤ j :=
  le_of_not_gt fun h => hi.before_lt.not_ge (hj.trans (before_le h))

lemma owns.unique (hi : owns a u i) (hj : owns a u j) : i = j :=
  le_antisymm (hi.first hj.2) (hj.first hi.2)

lemma owns.iff_rival (hi : owns a u i) :
    u ≤ base a j ↔ i < j ∧ u ≤ a j := by
  rw [base,le_min_iff]
  refine ⟨fun h => ⟨lt_of_le_of_ne (hi.first h.1) ?_, h.1⟩,
    fun h => ⟨h.2,hi.2.trans (before_le h.1)⟩⟩
  intro hij
  subst j
  exact hi.before_lt.not_ge h.2

lemma owner_of_share (hu : 0 < u) (hj : u ≤ a j) : ∃ i, owns a u i := by
  let S := univ.filter (fun i => u ≤ a i)
  have hn : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := S.min' hn
  have hi : i ∈ S := min'_mem _ _
  refine ⟨i,lt_of_le_of_lt (min_le_right _ _) ?_,(mem_filter.mp hi).2⟩
  unfold ForestBCR.before
  rcases peak_mem a (univ.filter fun k => k < i) with h|⟨k,hk,h⟩
  · rw [h]; exact hu
  rw [← h]
  exact lt_of_not_ge fun h' => (mem_filter.mp hk).2.not_ge
    (min'_le S k (mem_filter.mpr ⟨mem_univ _,h'⟩))

lemma label_width (hk : H.Primary t (k (H.edges t))) (hu : 0 < u) :
    u ≤ H.heightP k r (H.edges t) ↔
      ∃ v ∈ H.labels k (H.edges t), u ≤ base (share H.x r) v.1 := by
  refine ⟨?_,fun ⟨v,hv,h⟩ => h.trans (label_base hv r)⟩
  intro h
  unfold heightP at h
  rcases peak_mem (fun U => base (share H.x r) (k (H.edges t) U)) (H.G.act (H.edges t))
    with h'|⟨U,hU,h'⟩
  · exact (hu.not_ge (h.trans_eq h')).elim
  obtain ⟨v,hv,he⟩ := (label_bijective hk).2.2 hU
  have he' : k (H.edges t) U = v.1 :=
    (congrArg (k (H.edges t)) he.symm).trans (label_iff.mp hv).2
  rw [← h'] at h
  exact ⟨v,hv,he' ▸ h⟩

/-- A fixed qualifying child survives if and only if the width reaches u. -/
def Child (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (r : R) (u : ℝ) (v : D × Bool) :=
  u ≤ base (share H.x r) v.1 ∧
  ∀ p ∈ L, (u ≤ H.heightP k r p.prior ↔ v ∈ H.labels k p.prior)

lemma Child.time (hv : H.Child k L r u v) : H.longest k L r u = H.lifetime k L v := by
  apply integrate_on
  intro p hp
  simp only [hv.2 p hp,labels,mem_filter,mem_univ,true_and]

lemma Child.owner (hv : H.Child k L r u v) (hu : 0 < u) :
    ∃ i, owns (share H.x r) u i ∧ i < v.1 ∧ u ≤ H.mass r v := by
  obtain ⟨i,hi⟩ := owner_of_share hu (hv.1.trans (min_le_left _ _))
  exact ⟨i,hi,hi.iff_rival.mp hv.1⟩

theorem longest_child (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hu : 0 < u) (hl : 0 < H.longest k L r u) :
    ∃ v, H.Child k L r u v := by
  let T := L.toFinset.filter fun p => u ≤ H.heightP k r p.prior
  have hne : T.Nonempty := by
    by_contra hn
    have hz : H.longest k L r u = integrate L (fun _ => 0) := by
      apply integrate_on
      intro p hp
      exact ite_eq_right (fun h => hn ⟨p,mem_filter.mpr ⟨List.mem_toFinset.mpr hp,h⟩⟩)
    simp [hz,integrate] at hl
  let idx (p : Phase V E) := if hp : p ∈ L then (hs.covers p hp).choose else 0
  have hidx (p : Phase V E) (hp : p ∈ L) : H.edges (idx p) = p.prior := by
    rw [show idx p = _ from dite_eq_left hp]
    exact (hs.covers p hp).choose_spec
  obtain ⟨p,hp,hmax⟩ := T.exists_max_image idx hne
  obtain ⟨hp',hw⟩ := mem_filter.mp hp
  have he := hidx p (List.mem_toFinset.mp hp')
  rw [← he] at hw
  obtain ⟨v,hv,hd⟩ := (label_width (hk _) hu).mp hw
  refine ⟨v,hd,?_⟩
  intro b hb
  have heb := hidx b hb
  rw [← heb]
  refine ⟨fun h => ?_,fun h => hd.trans (label_base h r)⟩
  have hmem : b ∈ T := mem_filter.mpr ⟨List.mem_toFinset.mpr hb,heb ▸ h⟩
  have hh := label_iff.mp hv
  exact label_iff.mpr (primary_earlier hk (prefix_all hs ho _) (hmax _ hmem) hh.1 hh.2)

def labelUnit (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E)
    (v : D × Bool) : ℝ := if v ∈ H.labels k P then 1 else 0

lemma unit_time (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (v : D × Bool) :
    integrate L (fun P => H.labelUnit k P v) = H.lifetime k L v := by
  simp only [labelUnit,labels,mem_filter,mem_univ,true_and,lifetime]

lemma label_delay (hk : H.Primary t (k (H.edges t))) (ho : H.G.PrefixAt (H.edges t))
    (hi : i ≤ v.1) :
    H.labelUnit k (H.edges t) v ≤ H.G.delay (H.edges t) i := by
  unfold labelUnit delay
  split
  next h =>
    obtain ⟨hp,he⟩ := label_iff.mp h
    have hm : v.1 ∈ H.G.separated (H.edges t) :=
      mem_filter.mpr ⟨mem_univ _,he ▸ hk.live _ hp⟩
    rw [ite_eq_left (hi.eq_or_lt.elim (fun h => h.symm ▸ hm) (ho _ hm i))]
  · split <;> simp

lemma label_time_le (hist : H.G.History x P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hi : i ≤ v.1) :
    H.lifetime k L v ≤ H.G.meetTime L i := by
  rw [← unit_time]
  apply hist.on_phases
  intro p hp
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he]
  exact label_delay (hk t) (prefix_all hs ho _) hi

lemma group_count (H : Run V E D R) (k : Finset E → Finset V → D)
    (P : Finset E) (M : Finset (D × Bool)) :
    ((H.members k P M).card:ℝ) = ∑ v ∈ M, H.labelUnit k P v := by
  unfold labelUnit members
  rw [sum_boole,filter_mem_eq_inter]


lemma triple_count (H : Run V E D R) (k : Finset E → Finset V → D)
    (P : Finset E) (hne : i ≠ v.1) :
    ((H.members k P (triple (i,v))).card:ℝ) =
      H.labelUnit k P (i,false) + H.labelUnit k P (i,true) + H.labelUnit k P v := by
  have hf : (i,false) ≠ v := fun h => hne (congrArg Prod.fst h)
  have ht : (i,true) ≠ v := fun h => hne (congrArg Prod.fst h)
  rw [group_count,triple,sum_insert (by simp [hf]),sum_pair ht,add_assoc]

lemma triple_credit_phase (hk : H.Primary t (k (H.edges t)))
    (ho : H.G.PrefixAt (H.edges t)) (hi : i < v.1) :
    H.labelUnit k (H.edges t) (i,false) + H.labelUnit k (H.edges t) (i,true) +
    H.labelUnit k (H.edges t) v - H.G.delay (H.edges t) i ≤
      H.groupUnits k (H.edges t) (triple (i,v)) := by
  rw [groupUnits,triple_count H k _ hi.ne]
  by_cases h : i ∈ H.G.separated (H.edges t)
  · rw [delay,ite_eq_left h]; exact le_max_left _ _
  have h₁ := label_delay (v:=(i,false)) hk ho (show i ≤ i from le_rfl)
  have h₂ := label_delay (v:=(i,true)) hk ho (show i ≤ i from le_rfl)
  have h₃ := label_delay (v:=v) hk ho hi.le
  rw [delay,ite_eq_right h] at h₁ h₂ h₃ ⊢
  exact le_trans (by linarith only [h₁,h₂,h₃]) (le_max_right _ (0:ℝ))

theorem triple_credit (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hi : i < v.1) :
    2 * (H.lifetime k L (i,false) + H.lifetime k L (i,true) +
      H.lifetime k L v - H.G.meetTime L i) ≤ H.groupCredit k L (triple (i,v)) := by
  simp only [← unit_time,meetTime,groupCredit]
  induction hist with
  | done => simp [integrate]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    have hp := ho _ (List.mem_cons_self ..)
    change H.G.PrefixAt P at hp
    rw [← ht] at hp
    have hh := triple_credit_phase (v:=v) (hk t) hp hi
    rw [ht] at hh
    have hh' := ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))
      (fun u hu => ho u (List.mem_cons_of_mem _ hu))
    simp only [integrate,List.map_cons,List.sum_cons] at hh' ⊢
    linarith only [hh',mul_le_mul_of_nonneg_left hh hd]

end ForestBCR.Pruning.Run
end
