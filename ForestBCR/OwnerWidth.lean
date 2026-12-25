import ForestBCR.Longest

/-!
# Width: nonprimary locations are paid by the bad-location profile

For an owner at level u, all separating cuts with an earlier primary
and an endpoint opposite the root are bad. The actual pair potential
therefore admits a bound expressed using just the two lifetimes, third
time, and bad time. No separate post-meeting clock is needed.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {r : R} {i j : D}
    {u : ℝ} {a : D → ℝ} {v : D × Bool} {P : Finset E} {U : Finset V}
    {k : Finset E → Finset V → D} {t : ℕ} {L : List (Phase V E)} {c x : E → ℝ}

omit [Fintype D] in
lemma Primary.le_of_split (hk : H.Primary t (k (H.edges t))) (hU : U ∈ H.parts t)
    (hi : splits U (H.G.first i) (H.G.second i)) : k (H.edges t) U ≤ i := by
  have hp := (mem_filter.mp hU).1
  rw [splits,mem_part_iff_eq hp,mem_part_iff_eq hp] at hi
  refine hk.first _ hU _ (fun h => hi (by rw [show H.G.part (H.edges t) (H.G.first i) =
    H.G.part (H.edges t) (H.G.second i) from h])) ?_
  by_cases h : H.G.part (H.edges t) (H.G.first i) = U
  · exact ⟨false,h⟩
  exact ⟨true,by by_contra h'; exact hi (iff_of_false h h')⟩

def badUnit (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (u : ℝ)
    (P : Finset E) (U : Finset V) : ℝ :=
  if H.x.p (k P U) r < u ∧ u ≤ H.G.toward H.root H.x U r then 1 else 0

def badPhase (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (u : ℝ)
    (P : Finset E) := ∑ U ∈ H.G.act P, H.badUnit k r u P U

lemma lost_is_bad (hk : H.Primary t (k (H.edges t))) (hi : owns (share H.x r) u i)
    (hU : U ∈ H.parts t) :
    H.G.lost (H.root r) U i ≤ H.badUnit k r u (H.edges t) U := by
  unfold lost badUnit
  split
  next h =>
    obtain ⟨⟨j,hj,hj'⟩,ho⟩ := h
    have hu := (before_le (p:=share H.x r) ((hk.le_of_split hU hj').trans_lt hj)).trans_lt
      hi.before_lt
    rw [ite_eq_left ⟨hu,hi.2.trans (H.valid.fwd_opposite ho)⟩]
  · split <;> simp

lemma Primary.endpoint (_hk : H.Primary t (k (H.edges t))) (hl : H.live t i) (b : Bool) :
    H.labelUnit k (H.edges t) (i,b) + omitUnit (k (H.edges t)) i
      (H.block t (H.tip i b)) = 1 := by
  have hp := hl.mem (U:=H.block t (H.tip i b)) ⟨b,rfl⟩
  simp only [labelUnit,label_iff,loc,hp,true_and,omitUnit]
  split <;> simp_all

lemma pair_lost (hk : H.Primary t (k (H.edges t))) (i : D) (v : V) :
    2 * H.G.delay (H.edges t) i ≤
      H.labelUnit k (H.edges t) (i,false) + H.labelUnit k (H.edges t) (i,true) +
      H.G.missed (H.edges t) i v := by
  by_cases h : i ∈ H.G.separated (H.edges t)
  · have hl : H.live t i := (mem_filter.mp h).2
    have he := hk.omit_count hl v
    have h₀ := hk.endpoint hl false
    have h₁ := hk.endpoint hl true
    simp only [tip, Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
    have hn : 0 ≤ H.rootUnit (k (H.edges t)) t i v := by unfold rootUnit; split <;> simp
    rw [delay,ite_eq_left h]
    linarith only [hn,he,h₀,h₁]
  · simp only [missed,delay,h,ite_false,mul_zero,add_zero]
    exact add_nonneg (by unfold labelUnit; split <;> simp) (by unfold labelUnit; split <;> simp)

lemma owner_pair_phase (hk : H.Primary t (k (H.edges t))) (ho : H.G.PrefixAt (H.edges t))
    (hi : owns (share H.x r) u i) :
    let P := H.edges t
    H.G.cutDist P (H.root r) (H.G.first i) + H.G.cutDist P (H.root r) (H.G.second i) ≤
      2 * (H.labelUnit k P (i,false) + H.labelUnit k P (i,true) - H.G.delay P i +
        H.G.third P i (H.root r) + H.badPhase k r u P) := by
  have hbad : H.G.lostPhase (H.edges t) i (H.root r) ≤ H.badPhase k r u (H.edges t) :=
    sum_le_sum fun U hU => lost_is_bad hk hi hU
  dsimp only
  linarith only [hbad,pair_lost hk i (H.root r), pair_formula ho i (H.root r)]

theorem owner_pair (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hi : owns (share H.x r) u i) :
    H.G.phi L (H.root r) (H.G.first i) + H.G.phi L (H.root r) (H.G.second i) ≤
      2 * (H.lifetime k L (i,false) + H.lifetime k L (i,true) - H.G.meetTime L i +
        H.thirdTime L r i + H.badTime k L r u) := by
  have hb : H.badTime k L r u = integrate L (H.badPhase k r u) := rfl
  rw [hb,← unit_time,← unit_time]
  induction hist with
  | done => simp [phi,meetTime,thirdTime,integrate]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    have hp := ho _ (List.mem_cons_self ..)
    change H.G.PrefixAt P at hp
    rw [← ht] at hp
    have hh := owner_pair_phase (hk t) hp hi
    rw [ht] at hh
    have hh' := ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))
      (fun u hu => ho u (List.mem_cons_of_mem _ hu)) rfl
    simp only [phi,meetTime,thirdTime,integrate,List.map_cons,List.sum_cons] at hh' ⊢
    linarith only [hh',mul_le_mul_of_nonneg_left hh hd]


def usable (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (i : D)
    (v : D × Bool) (P : Finset E) (U : Finset V) : ℝ :=
  if k P U = i then side U (H.root r) (H.loc v) else 0

def usePhase (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (i : D)
    (v : D × Bool) (P : Finset E) := ∑ U ∈ H.G.act P, H.usable k r i v P U

def widthUnit (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (u : ℝ)
    (P : Finset E) : ℝ := if u ≤ H.heightP k r P then 1 else 0

/-- At each time only one nonroot part can need the width charge.
The other discarded parts are bad, or are the third (root) part. -/
lemma discarded (hk : H.Primary t (k (H.edges t))) (ho : H.G.PrefixAt (H.edges t))
    (hi : owns (share H.x r) u i) (hv : u ≤ H.mass r v) (hU : U ∈ H.parts t) :
    let P := H.edges t
    side U (H.root r) (H.loc v) ≤ H.usable k r i v P U + H.badUnit k r u P U +
      (if H.block t (H.root r) = U then H.G.third P i (H.root r) else 0) +
      (if H.block t (H.loc v) = U then H.widthUnit k r u P else 0) := by
  dsimp only
  have hn : 0 ≤ H.badUnit k r u (H.edges t) U := by unfold badUnit; split <;> simp
  have ht : 0 ≤ H.G.third (H.edges t) i (H.root r) := by unfold third; split <;> simp
  have hw : 0 ≤ H.widthUnit k r u (H.edges t) := by unfold widthUnit; split <;> simp
  have ht' : 0 ≤ (if H.block t (H.root r) = U then H.G.third (H.edges t) i (H.root r) else 0) :=
    by split <;> simp [ht]
  have hw' : 0 ≤ (if H.block t (H.loc v) = U then H.widthUnit k r u (H.edges t) else 0) :=
    by split <;> simp [hw]
  by_cases he : k (H.edges t) U = i
  · rw [usable,ite_eq_left he]
    linarith only [hn,ht',hw']
  rw [usable,ite_eq_right he,side]
  split
  next hs =>
    have hop : H.G.opposite (H.root r) U v.1 := by
      unfold loc tip at hs
      split at hs
      · exact Or.inr hs
      · exact Or.inl hs
    by_cases h : H.x.p (k (H.edges t) U) r < u
    · have h' : H.badUnit k r u (H.edges t) U = 1 :=
        ite_eq_left ⟨h,hv.trans (H.valid.fwd_opposite hop)⟩
      linarith only [h',ht',hw']
    have hlt : i < k (H.edges t) U := lt_of_le_of_ne (hi.first (not_lt.mp h)) (Ne.symm he)
    have hsep := ho _ (mem_filter.mpr ⟨mem_univ _,hk.live U hU⟩) i hlt
    have hl : H.live t i := (mem_filter.mp hsep).2
    have hnot (b : Bool) : H.block t (H.tip i b) ≠ U :=
      fun hb => hlt.not_ge (hk.first _ hU _ hl ⟨b,hb⟩)
    by_cases hr : H.root r ∈ U
    · have heq : H.block t (H.root r) = U := (mem_part_iff_eq (mem_filter.mp hU).1 _).mp hr
      have hh : H.G.third (H.edges t) i (H.root r) = 1 := by
        refine ite_eq_left ⟨hsep,(show H.block t (H.root r) ∈ H.parts t by rw [heq]; exact hU),?_,?_⟩
        · exact fun h => hnot false (h.symm.trans heq)
        · exact fun h => hnot true (h.symm.trans heq)
      rw [ite_eq_left heq,hh]
      linarith only [hw',hn]
    · have hmem : H.loc v ∈ U := by by_contra hn'; exact hs (iff_of_false hn' hr)
      have heq : H.block t (H.loc v) = U := (mem_part_iff_eq (mem_filter.mp hU).1 _).mp hmem
      have hw₁ : H.widthUnit k r u (H.edges t) = 1 := ite_eq_left
        ((hi.iff_rival.mpr ⟨hlt,not_lt.mp h⟩).trans (width_base hU _ _))
      rw [ite_eq_left heq,hw₁]
      linarith only [ht',hn]
  · linarith only [hn,ht',hw']

lemma child_phase (hk : H.Primary t (k (H.edges t))) (ho : H.G.PrefixAt (H.edges t))
    (hi : owns (share H.x r) u i) (hv : u ≤ H.mass r v) :
    let P := H.edges t
    H.G.cutDist P (H.root r) (H.loc v) ≤ H.usePhase k r i v P + H.badPhase k r u P +
      H.G.third P i (H.root r) + H.widthUnit k r u P := by
  dsimp only
  have h := sum_le_sum (s:=H.parts t) (fun U hU => discarded hk ho hi hv hU)
  simp only [sum_add_distrib,sum_ite_eq] at h
  refine h.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · split
    · exact le_rfl
    · unfold third; split <;> simp
  · split
    · exact le_rfl
    · unfold widthUnit; split <;> simp

/-- Total child potential minus all usable owner locations. -/
theorem child_route (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hi : owns (share H.x r) u i)
    (hv : u ≤ H.mass r v) :
    H.G.phi L (H.root r) (H.loc v) ≤ integrate L (H.usePhase k r i v) +
      H.badTime k L r u + H.thirdTime L r i + H.longest k L r u := by
  change _ ≤ _ + integrate L (H.badPhase k r u) + _ + integrate L (H.widthUnit k r u)
  induction hist with
  | done => simp [phi,thirdTime,integrate]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,ht⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at ht
    have hp := ho _ (List.mem_cons_self ..)
    change H.G.PrefixAt P at hp
    rw [← ht] at hp
    have hh := child_phase (hk t) hp hi hv
    rw [ht] at hh
    have hh' := ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))
      (fun u hu => ho u (List.mem_cons_of_mem _ hu))
    simp only [phi,thirdTime,integrate,List.map_cons,List.sum_cons] at hh' ⊢
    linarith only [hh',mul_le_mul_of_nonneg_left hh hd]

end ForestBCR.Pruning.Run
end
