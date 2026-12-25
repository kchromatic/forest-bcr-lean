import ForestBCR.PruningPairs

/-!
Select the stopping part before examining any row.  The same two endpoint
labels and one earlier arm will serve as witnesses for all rows, including
when the separated demand spans both arms of an isolated pair.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R] [LinearOrder D]
    {H : Run V E D R} {s t : ℕ} {S T U A : Finset V} {i j : D} {a b : Bool} {v : V}

/-- An inspected vertex is in an active exterior part at this time. -/
def freeAt (H : Run V E D R) (t : ℕ) (v : V) :=
  H.active t (H.block t v) ∧ ∀ i, H.Good t i → ¬H.arm t i (H.block t v)

def before (H : Run V E D R) (t : ℕ) (v : V) := ∀ s < t, H.freeAt s v

def halt (H : Run V E D R) (t : ℕ) (T : Finset V) :=
  ¬H.active t T ∨ ∃ i, H.Good t i ∧ H.arm t i T

/-- Two chosen endpoints and the part that holds them. If the endpoints
are from different demands then both cross that part. -/
structure Stop (H : Run V E D R) (A : Finset V) (t : ℕ) (T : Finset V)
    (i j : D) (a b : Bool) : Prop where
  part : H.part t T
  halt : H.halt t T
  one : H.tip i a ∈ T
  two : H.tip j b ∈ T
  split : (H.tip i a ∈ A) ↔ (H.tip j b ∉ A)
  pastOne : H.before t (H.tip i a)
  pastTwo : H.before t (H.tip j b)
  live : i = j ∨ H.live t i ∧ H.live t j

lemma first_free_failure (H : Run V E D R) (i : D) :
    ∃ t, (∀ a, H.before t (H.tip i a)) ∧ ∃ a, H.halt t (H.block t (H.tip i a)) := by
  let L : ℕ → Prop := fun t => ∃ a, ¬H.freeAt t (H.tip i a)
  have he : ∃ t, L t := by
    obtain ⟨t,ht⟩ := H.ends
    exact ⟨t,false,fun hf => ht _ (H.part_block _ _) hf.1⟩
  let t := Nat.find he
  refine ⟨t,fun a s hs => ?_,?_⟩
  · by_contra hn
    exact Nat.find_min he hs ⟨a,hn⟩
  obtain ⟨a,ha⟩ := Nat.find_spec he
  refine ⟨a,or_iff_not_imp_left.mpr fun h => ?_⟩
  by_contra hh
  exact ha ⟨not_not.mp h, fun j hj hja => hh ⟨j,hj,hja⟩⟩

lemma rep_free (hj : H.Good t j) (hi : H.live t i) (hmeet : ¬ H.outside t j i)
    (hp : ∀ a, H.before t (H.tip i a)) (b) : H.before t (H.tip j b) := by
  intro s hs
  refine ⟨(hj.live.earlier hs.le).acts b,?_⟩
  intro k hk hk'
  have hjk : ¬ H.outside s k j := fun ho => ho _ hk' ⟨b,rfl⟩
  have htj : ¬ H.outside t j j := fun ho => ho _ ⟨true,rfl⟩ ⟨true,rfl⟩
  have hki := ((hk.signatures hj hs.le hj.live hjk htj i).mpr ⟨hi,hmeet⟩).2
  apply hki
  rintro _ he ⟨a,rfl⟩
  exact (hp a s hs).2 k hk he

lemma stop_exists (H : Run V E D R) (A : Finset V)
    (hclosed : ∀ t j, H.Good t j → (H.G.first j ∈ A ↔ H.G.second j ∈ A))
    (hsep : H.G.separates A) : ∃ t T i j a b, H.Stop A t T i j a b := by
  obtain ⟨i,hi⟩ := hsep
  obtain ⟨t,hp,a,ha⟩ := H.first_free_failure i
  by_cases hl : H.live t i
  · obtain ⟨j,hj,hw⟩ := ha.resolve_left (not_not.mpr (hl.acts a))
    have hm : ¬H.outside t j i := fun ho => ho _ hw ⟨a,rfl⟩
    have hc := (hj.isolated i hl hm).1
    have hex : ∃ d : Bool, (H.tip i d ∈ A ↔ H.G.first j ∉ A) := by
      by_cases hh : H.G.first i ∈ A ↔ H.G.first j ∈ A
      · refine ⟨true,?_⟩
        change H.G.second i ∈ A ↔ H.G.first j ∉ A
        exact ⟨fun h2 h1 => hi (iff_of_true (hh.mpr h1) h2), fun hn => by
          by_contra h2
          exact hi (iff_of_false (mt hh.mp hn) h2)⟩
      · refine ⟨false,?_⟩
        change H.G.first i ∈ A ↔ H.G.first j ∉ A
        exact ⟨fun h1 h2 => hh (iff_of_true h1 h2), fun h2 => by
          by_contra h1
          exact hh (iff_of_false h1 h2)⟩
    obtain ⟨d,hd⟩ := hex
    have hm' := hc _ ⟨d,rfl⟩
    obtain ⟨b,hb⟩ := hm'
    refine ⟨t,_,i,j,d,b,H.part_block _ _,.inr ⟨j,hj,⟨b,hb⟩⟩,H.self _ _,
      ((H.part_block _ _).mem _).mpr hb,?_,hp d,rep_free hj hl hm hp b,.inr ⟨hl,hj.live⟩⟩
    have hh : H.tip j b ∈ A ↔ H.G.first j ∈ A := by
      cases b
      · exact Iff.rfl
      · exact (hclosed _ _ hj).symm
    exact hd.trans (not_congr hh.symm)
  · refine ⟨t,_,i,i,false,true,H.part_block _ _,ha,
      ((H.part_block _ _).mem _).mpr (dead hl _ _),
      ((H.part_block _ _).mem _).mpr (dead hl _ _),?_,hp _,hp _,.inl rfl⟩
    exact ⟨fun h1 h2 => hi (iff_of_true h1 h2), fun h2 => by
      by_contra h1
      exact hi (iff_of_false h1 h2)⟩

/-- Earlier arms whose representative still crosses T at the stopping time. -/
def Earlier (H : Run V E D R) (t : ℕ) (T U : Finset V) :=
  ∃ s < t, ∃ d, H.Good s d ∧ H.arm s d U ∧ H.live t d ∧ ∃ v ∈ U, v ∈ T

lemma Earlier.sub (hu : H.Earlier t T U) (hp : H.part t T) : U ⊆ T := by
  obtain ⟨_,hs,_,_,ha,_,_,hv,hw⟩ := hu
  exact ha.part.grow hp hs.le hv hw

lemma Earlier.miss (hu : H.Earlier t T U) (hv : H.before t v) : v ∉ U := by
  obtain ⟨s,hs,d,hd,ha,_⟩ := hu
  intro h
  have he := (ha.part.mem v).mp h
  exact (hv s hs).2 d hd (he.symm ▸ ha)

lemma Earlier.choose (hu : H.Earlier t T U) (hp : H.part t T) (hh : H.halt t T) :
    ∃ d, H.Good t d ∧ H.arm t d T := by
  have hsub := hu.sub hp
  obtain ⟨_,_,d,_,ha,hl,_⟩ := hu
  obtain ⟨b,hb⟩ := ha.block_tip
  have he := (hp.mem _).mp (hsub hb)
  exact hh.resolve_left (not_not.mpr (he ▸ hl.acts b))

lemma Earlier.aligned (hu : H.Earlier t T U) (hi : H.Good t i) (ha : H.arm t i T)
    (hb : H.tip i b ∈ T) : ∃ s < t, H.Good s i ∧ H.block s (H.tip i b) = U := by
  have hsub := hu.sub ha.part
  obtain ⟨s,hs,d,hd,he,hl,_⟩ := hu
  obtain ⟨c,hc⟩ := he
  have hct := (ha.part.mem _).mp (hsub (show H.tip d c ∈ U by rw [← hc]; exact H.self _ _))
  have hdi := hd.agree hi hs.le hl (fun ho => ho _ ha ⟨c,hct⟩)
  subst d
  have hcb : c = b := by
    have hh := hct.trans ((ha.part.mem _).mp hb).symm
    cases b <;> cases c
    · rfl
    · exact (hl hh.symm).elim
    · exact (hl hh).elim
    · rfl
  subst c
  exact ⟨s,hs,hd,hc⟩

lemma Earlier.nested (hu : H.Earlier t T U) (hs : H.Earlier t T S)
    (hp : H.part t T) (hh : H.halt t T) : S ⊆ U ∨ U ⊆ S := by
  obtain ⟨_,hi,ha⟩ := hu.choose hp hh
  obtain ⟨b,hb⟩ := ha.block_tip
  obtain ⟨su,_,_,h1⟩ := hu.aligned hi ha hb
  obtain ⟨ss,_,_,h2⟩ := hs.aligned hi ha hb
  rw [← h1, ← h2]
  rcases le_total ss su with h|h
  · exact .inl (Network.part_grow (H.grow h) _)
  · exact .inr (Network.part_grow (H.grow h) _)

/-- Common exception set used when comparing the cuts of all rows. -/
structure Exception (H : Run V E D R) (t : ℕ) (T U : Finset V) (w : R → ℝ) : Prop where
  sub : U ⊆ T
  misses : ∀ v, H.before t v → v ∉ U
  contains : ∀ S, H.Earlier t T S → S ⊆ U
  nn : ∀ r, 0 ≤ w r
  enters : ∀ r, H.root r ∉ T → outgoing H.head H.tail (H.arc r) U ≤ w r
  bound : ∑ r, (H.q r T + w r) ≤ 7/5

theorem exception_exists (hp : H.part t T) (hh : H.halt t T) :
    ∃ U w, H.Exception t T U w := by
  let L := univ.filter (H.Earlier t T)
  have he (S) : S ∈ L ↔ H.Earlier t T S := by simp [L]
  rcases L.eq_empty_or_nonempty with h|h
  · refine ⟨∅,fun _ => 0,empty_subset _,by simp,fun S hs => ?_,fun _ => le_rfl,?_,?_⟩
    · have h' := (he S).mpr hs
      simp [h] at h'
    · intro r _
      simp [outgoing,leaves]
    · simp only [add_zero]
      rcases hh with hi|⟨d,hd,ha⟩
      · exact H.inactive t T hp hi
      · linarith only [hd.slack _ ha]
  · obtain ⟨U,hu,hmax⟩ := L.exists_max_image Finset.card h
    have heU := (he _).mp hu
    obtain ⟨d,hd,ha⟩ := heU.choose hp hh
    obtain ⟨b,hb⟩ := ha.block_tip
    obtain ⟨s,_,hds,hb'⟩ := heU.aligned hd ha hb
    have hu' : H.arm s d U := ⟨b,hb'⟩
    refine ⟨U,fun r => H.q r U - H.x.p d r,heU.sub hp,fun _ hv => heU.miss hv,
      fun S hs => ?_,fun r => sub_nonneg.mpr (hds.live.q hu' r),?_,?_⟩
    · rcases heU.nested hs hp hh with h|h
      · exact h
      · exact (eq_of_subset_of_card_le h (hmax _ ((he _).mpr hs))).symm.subset
    · intro r hr
      have hru : H.root r ∉ U := fun hmem => hr (heU.sub hp hmem)
      have hout := directed r hru ((hu'.part.mem _).mpr hb')
      rw [← boundary_eq_q, boundary_eq]
      linarith
    · rw [sum_add_distrib, sum_sub_distrib, H.valid.mass]
      linarith only [hds.slack _ hu', hd.slack _ ha]

end ForestBCR.Pruning.Run
