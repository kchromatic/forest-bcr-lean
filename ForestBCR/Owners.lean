import ForestBCR.Potential
/-! # Charging owner intervals at a separating shore -/
noncomputable section
namespace ForestBCR.Network
open scoped Classical
open Finset
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    [LinearOrder D] {G : Network V E D} {x : Point E D R} {root : R → V}

def opposite (G : Network V E D) (v : V) (U : Finset V) (i : D) : Prop :=
  splits U (G.first i) v ∨ splits U (G.second i) v
def secondary (G : Network V E D) (U : Finset V) (i : D) : Prop :=
  ∃ k, k < i ∧ splits U (G.first k) (G.second k)
def lost (G : Network V E D) (v : V) (U : Finset V) (i : D) : ℝ :=
  if G.secondary U i ∧ G.opposite v U i then 1 else 0

omit [Fintype D] [LinearOrder D] in
theorem Valid.fwd_opposite (h : G.Valid root x) {r : R} {U : Finset V} {i : D}
    (ho : G.opposite (root r) U i) : x.p i r ≤ G.toward root x U r := by
  unfold toward
  split
  next hr =>
    apply h.cut _ _ _ (by simpa)
    simpa [meet,opposite,splits,hr] using ho
  next hr =>
    apply h.cut _ _ _ hr
    simpa [meet,opposite,splits,hr] using ho

omit [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] in
theorem split_opposite {i : D} {U : Finset V} (hs : splits U (G.first i) (G.second i)) (v : V) :
    G.opposite v U i := by
  unfold opposite splits
  exact or_iff_not_imp_left.mpr fun h h' => hs ((not_not.mp h).trans h'.symm)

theorem Valid.nonprimary (h : G.Valid root x) (U : Finset V) (hs : G.separates U) :
    (∑ r, ∑ i, G.lost (root r) U i * increment (share x r) i) ≤ G.forward root x U - 1 := by
  let S := univ.filter (fun i => splits U (G.first i) (G.second i))
  have hs' : S.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := S.min' hs'
  have hk : k ∈ S := min'_mem S hs'
  rw [← h.mass k,forward,← sum_sub_distrib]
  apply sum_le_sum
  intro r _
  let T := univ.filter fun i =>
    (G.secondary U i ∧ G.opposite (root r) U i) ∧ 0 < increment (share x r) i
  have heq : ∑ i, G.lost (root r) U i * increment (share x r) i =
      ∑ i ∈ T, (share x r i - base (share x r) i) := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    change _ = if _ then increment (share x r) i else 0
    by_cases h0 : 0 < increment (share x r) i
    · simp [lost,h0]
    have hz := le_antisymm (not_lt.mp h0) (increment_nonneg (share x r) i)
    simp [hz]
  rw [heq]
  apply (disjoint_owners _).bound _ (h.fwd_opposite (split_opposite (mem_filter.mp hk).2 _))
    _ _ (fun i _ => min_le_left _ _)
  · intro i hi
    obtain ⟨⟨⟨j,hj,hsep⟩,_⟩,hp⟩ := (mem_filter.mp hi).2
    have hki : k < i := lt_of_le_of_lt (min'_le S j (mem_filter.mpr ⟨mem_univ _,hsep⟩)) hj
    have base_eq : base (share x r) i = before (share x r) i := by
      by_cases hw : share x r i ≤ before (share x r) i
      · simp [increment,base,min_eq_left hw] at hp
      exact min_eq_right (not_le.mp hw).le
    rw [base_eq]
    exact before_le (p:=share x r) hki
  · intro i hi
    exact h.fwd_opposite (mem_filter.mp hi).2.1.2

/-- In a phase the still separated demands form an initial segment. -/
def PrefixAt (G : Network V E D) (P : Finset E) :=
  ∀ i ∈ G.separated P, ∀ j, j < i → j ∈ G.separated P

def delay (G : Network V E D) (P : Finset E) (i : D) : ℝ :=
  if i ∈ G.separated P then 1 else 0
def third (G : Network V E D) (P : Finset E) (i : D) (v : V) : ℝ :=
  if i ∈ G.separated P ∧ G.part P v ∈ G.act P ∧ G.part P v ≠ G.part P (G.first i)
     ∧ G.part P v ≠ G.part P (G.second i) then 1 else 0

def lostPhase (G : Network V E D) (P : Finset E) (i : D) (v : V) :=
  ∑ U ∈ G.act P, G.lost v U i

def missed (G : Network V E D) (P : Finset E) (i : D) (v : V) :=
  if i ∈ G.separated P then G.lostPhase P i v else 0

variable {P : Finset E}
omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem cutDist_eq (G : Network V E D) (P : Finset E) (r v : V)
    (hne : G.part P r ≠ G.part P v) :
    G.cutDist P r v = (if G.part P r ∈ G.act P then (1:ℝ) else 0) +
      (if G.part P v ∈ G.act P then 1 else 0) := by
  calc
    _ = ∑ U ∈ G.act P, ((if G.part P r = U then (1:ℝ) else 0) +
                       (if G.part P v = U then 1 else 0)) := by
      apply sum_congr rfl
      intro U hu
      have hh := mem_part_iff_eq (mem_filter.mp hu).1
      simp only [side,splits,hh]
      by_cases h : G.part P r = U
      · simp [h,show G.part P v ≠ U from fun he => hne (h.trans he.symm)]
      · by_cases h' : G.part P v = U <;> simp [h,h']
    _ = _ := by rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]

omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem cutDist_zero (G : Network V E D) (P : Finset E) (r v : V)
    (he : G.part P r = G.part P v) : G.cutDist P r v = 0 := by
  apply sum_eq_zero
  intro U hu
  simp [side,splits,mem_part_iff_eq (mem_filter.mp hu).1,he]

omit [Fintype E] in
theorem live_price {i : D} (hi : i ∈ G.separated P) (r : V) :
    G.cutDist P r (G.first i) + G.cutDist P r (G.second i) =
      2 * G.delay P i + 2 * G.third P i r := by
  have hn := (mem_filter.mp hi).2
  have hx : G.part P (G.first i) ∈ G.act P := by
    have hh := G.mem_parts P (G.first i)
    exact mem_filter.mpr ⟨hh,i,by simp [splits,mem_part_iff_eq hh,Ne.symm hn]⟩
  have hy : G.part P (G.second i) ∈ G.act P := by
    have hh := G.mem_parts P (G.second i)
    exact mem_filter.mpr ⟨hh,i,by simp [splits,mem_part_iff_eq hh,hn]⟩
  by_cases h1 : G.part P r = G.part P (G.first i)
  · rw [cutDist_zero _ _ _ _ h1,cutDist_eq _ _ _ _ (h1.symm ▸ hn)]
    norm_num [delay,third,hi,h1,hx,hy]
  by_cases h2 : G.part P r = G.part P (G.second i)
  · rw [cutDist_zero _ _ _ _ h2,cutDist_eq _ _ _ _ h1]
    norm_num [delay,third,hi,h2,hx,hy]
  rw [cutDist_eq _ _ _ _ h1,cutDist_eq _ _ _ _ h2]
  by_cases h : G.part P r ∈ G.act P <;> norm_num [delay,third,hi,h,h1,h2,hx,hy]

omit [Fintype E] in
theorem pair_formula (hp : G.PrefixAt P) (i : D) (v : V) :
    G.cutDist P v (G.first i) + G.cutDist P v (G.second i) + 2 * G.missed P i v =
      (2 * G.delay P i + 2 * G.third P i v) + 2 * G.lostPhase P i v := by
  by_cases hi : i ∈ G.separated P
  · rw [live_price hi,missed,ite_eq_left hi]
  have hi' : G.part P (G.first i) = G.part P (G.second i) := by
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  simp only [delay,third,missed,hi,false_and,ite_false,mul_zero,add_zero,zero_add]
  rw [cutDist,cutDist,← sum_add_distrib,lostPhase,mul_sum]
  apply sum_congr rfl
  intro U hu
  obtain ⟨hu',k,hk⟩ := mem_filter.mp hu
  have hk' : k ∈ G.separated P := by
    refine mem_filter.mpr ⟨mem_univ _,fun he => hk ?_⟩
    rw [mem_part_iff_eq hu',mem_part_iff_eq hu',he]
  have hki : k < i := by
    rcases lt_trichotomy k i with h|h|h
    · exact h
    · exact (hi (h ▸ hk')).elim
    · exact (hi (hp k hk' i h)).elim
  have hl : G.secondary U i := ⟨k,hki,hk⟩
  have hiff : G.first i ∈ U ↔ G.second i ∈ U := by
    rw [mem_part_iff_eq hu',mem_part_iff_eq hu',hi']
  by_cases hf : G.second i ∈ U <;> by_cases hv : v ∈ U <;>
    norm_num [side,lost,opposite,splits,hl,hiff,hf,hv]

theorem Valid.lost_le (h : G.Valid root x) (P : Finset E) :
    (∑ r, ∑ i, G.lostPhase P i (root r) * increment (share x r) i) ≤ G.fCharge root x P := by
  calc
    _ = ∑ U ∈ G.act P, ∑ r, ∑ i, G.lost (root r) U i * increment (share x r) i := by
      simp only [lostPhase,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun U hu => h.nonprimary U (mem_filter.mp hu).2

def ownerSum (x : Point E D R) (f : R → D → ℝ) :=
  ∑ r, ∑ i, f r i * increment (share x r) i

omit [Fintype V] [Fintype E] in
theorem ownerSum_add (x : Point E D R) (a b : R → D → ℝ) :
    ownerSum x (fun r i => a r i + b r i) = ownerSum x a + ownerSum x b := by
  simp [ownerSum,add_mul,sum_add_distrib]

omit [Fintype V] [Fintype E] in
theorem ownerSum_mul (x : Point E D R) (c : ℝ) (a : R → D → ℝ) :
    ownerSum x (fun r i => c * a r i) = c * ownerSum x a := by
  simp [ownerSum,mul_assoc,mul_sum]

def Dphase (G : Network V E D) (root : R → V) (x : Point E D R) (P : Finset E) :=
  ownerSum x (fun r i => G.third P i (root r))
def NEphase (G : Network V E D) (root : R → V) (x : Point E D R) (P : Finset E) :=
  ownerSum x (fun r i => G.missed P i (root r))

theorem Valid.owner_max (h : G.Valid root x) (hp : G.PrefixAt P) :
    2 * ownerSum x (fun _ i => G.delay P i) = G.maxCharge x P := by
  rw [ownerSum,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [← sum_increment (p:=share x r) (fun i => h.p i r) hp]
  simp [delay,ite_mul]

theorem Valid.phase_pair (h : G.Valid root x) (hp : G.PrefixAt P) :
    ownerSum x (fun r i => G.cutDist P (root r) (G.first i) + G.cutDist P (root r) (G.second i)) +
      2 * G.NEphase root x P ≤ G.maxCharge x P + 2 * G.Dphase root x P + 2 * G.fCharge root x P := by
  rw [NEphase,Dphase,← h.owner_max hp,← ownerSum_mul,← ownerSum_add,← ownerSum_mul,
    ← ownerSum_mul,← ownerSum_add]
  simp_rw [pair_formula hp]
  rw [ownerSum_add,ownerSum_mul x 2 (fun r i => G.lostPhase P i (root r))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.lost_le P) (by norm_num))

variable {L : List (Phase V E)} {c : E → ℝ}
def Ordered (G : Network V E D) (L : List (Phase V E)) := ∀ p ∈ L, G.PrefixAt p.prior

/-- All charges here use the same path endpoints and same history. -/
theorem History.sum_pair (H : G.History x.total P c L) (h : G.Valid root x) (ho : G.Ordered L) :
    ownerSum x (fun r i => G.phi L (root r) (G.first i) + G.phi L (root r) (G.second i)) +
      2 * integrate L (G.NEphase root x) ≤ integrate L (G.maxCharge x) +
        2 * integrate L (G.Dphase root x) + 2 * integrate L (G.fCharge root x) := by
  induction H with
  | done => simp [ownerSum,phi,integrate]
  | @next P c t e L ht _ _ _ ih =>
    let p : Phase V E := ⟨P,G.growing x.total P,t,e⟩
    have hh := mul_le_mul_of_nonneg_left (h.phase_pair (ho p (List.mem_cons_self ..))) ht
    have hi := ih fun u hu => ho u (List.mem_cons_of_mem _ hu)
    have hsplit (r) (i) :
        G.phi (p::L) (root r) (G.first i) + G.phi (p::L) (root r) (G.second i) =
        t * (G.cutDist P (root r) (G.first i) + G.cutDist P (root r) (G.second i)) +
        (G.phi L (root r) (G.first i) + G.phi L (root r) (G.second i)) := by
      simp only [p,phi,integrate,List.map_cons,List.sum_cons]; ring
    change ownerSum x (fun r i => G.phi (p::L) (root r) (G.first i) +
      G.phi (p::L) (root r) (G.second i)) + _ ≤ _
    simp_rw [hsplit]
    rw [ownerSum_add,ownerSum_mul]
    simp only [integrate,List.map_cons,List.sum_cons] at hi ⊢
    linarith

open Routing
def bill (c : E → ℝ) (w : R → D → Finset (E ⊕ E) → ℝ) :=
  ∑ r, ∑ i, ∑ T, price (arcCost c) T * w r i T

/-- One complete list pays at most one copy of the directed excess. -/
theorem History.route_bill (H : G.History x.total P c L)
    {s : R → D → V} {w : R → D → Finset (E ⊕ E) → ℝ}
    (hw : ∀ r, Packing G.src G.dst (arcs x r) (root r) (s r)
      (increment (share x r)) (w r)) :
    bill c w ≤ (G.stats root x c L).excess + ownerSum x (fun r i => G.phi L (root r) (s r i)) := by
  rw [← H.excess root,ownerSum,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  apply le_trans _ (add_le_add_left ((hw r).cost (H.toll_nn (root r))) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← (hw r).amount i,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  by_cases hh : w r i T = 0
  · simp [hh]
  have ht := ((hw r).support i T hh).telescope (G.phi L (root r))
  rw [phi_root,sub_zero] at ht
  simp only [price,toll,sum_sub_distrib,ht]
  exact le_of_eq (by ring)

/-- Γ + 2(N+E) ≤ 2F + 2 excess. Written with the total cost
before subtracting the base charge M + 2D. -/
theorem History.owner_cost (H : G.History x.total P c L)
    (h : G.Valid root x) (ho : G.Ordered L)
    {u w : R → D → Finset (E ⊕ E) → ℝ}
    (hu : ∀ r, Packing G.src G.dst (arcs x r) (root r) G.first (increment (share x r)) (u r))
    (hw : ∀ r, Packing G.src G.dst (arcs x r) (root r) G.second (increment (share x r)) (w r)) :
    bill c u + bill c w + 2 * integrate L (G.NEphase root x) ≤
      integrate L (G.maxCharge x) + 2 * integrate L (G.Dphase root x) +
      2 * integrate L (G.fCharge root x) + 2 * (G.stats root x c L).excess := by
  have hh := H.sum_pair h ho
  rw [ownerSum_add] at hh
  linarith [H.route_bill (s:=fun _ => G.first) hu,H.route_bill (s:=fun _ => G.second) hw]
end ForestBCR.Network
