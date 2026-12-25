import ForestBCR.Distance
import ForestBCR.PruningHistory
/-!
# Paying for representative paths

A representative is purchased once even if its isolated pair occurs
repeatedly. For a live representative, each endpoint either is primary
or contributes to the missed mass in the two-list estimate.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i : D} {t : ℕ}
    {U : Finset V} {k : Finset V → D} {L : List (Phase V E)} {c : E → ℝ}

def purchased (H : Run V E D R) := univ.filter fun i => ∃ t, H.Good t i
theorem buys : i ∈ H.purchased ↔ ∃ t, H.Good t i := by simp [purchased]

def credit (H : Run V E D R) (k : Finset V → D) (P : Finset E) (i : D) : ℝ :=
  ∑ U ∈ H.G.act P, if k U = i then 1 else 0
def owed (H : Run V E D R) (P : Finset E) (i : D) :=
  ∑ r, H.G.missed P i (H.root r) * increment (share H.x r) i

theorem credit_total (H : Run V E D R) (P : Finset E) (k : Finset V → D) :
    ∑ i ∈ H.purchased, H.credit k P i =
      H.G.sepCharge P - H.unbought k P := by
  unfold credit unbought
  rw [sum_comm]
  have hcard : H.G.sepCharge P = ∑ _U ∈ H.G.act P, (1:ℝ) := by simp [sepCharge]
  rw [hcard, ← sum_sub_distrib]
  apply sum_congr rfl
  intro U _
  rw [sum_ite_eq]
  by_cases hh : ∃ t, H.Good t (k U) <;> simp [buys,free,hh]

theorem owed_nn (H : Run V E D R) (P : Finset E) (i : D) : 0 ≤ H.owed P i := by
  refine sum_nonneg fun r _ => mul_nonneg ?_ (increment_nonneg _ _)
  unfold missed
  split
  · exact sum_nonneg fun U _ => by unfold lost; split <;> simp
  · exact le_rfl

omit [Fintype D] in
theorem Primary.miss (hk : H.Primary t k) (hi : H.live t i)
    (hu : U ∈ H.parts t) (ha : H.arm t i U) (hne : k U ≠ i) (r : R) :
    H.G.lost (H.root r) U i = 1 := by
  have hh := (hk.live U hu).split (hk.arm U hu)
  exact ite_eq_left ⟨⟨k U,lt_of_le_of_ne (hk.first _ hu i hi ha) hne,hh⟩,
    split_opposite (hi.split ha) _⟩

theorem Primary.credit_incidence (hk : H.Primary t k) (hi : H.live t i) (r : R) :
    2 ≤ H.credit k (H.edges t) i + H.G.missed (H.edges t) i (H.root r) := by
  let U := H.block t (H.G.first i)
  let W := H.block t (H.G.second i)
  have hu : H.arm t i U := ⟨false,rfl⟩
  have hw : H.arm t i W := ⟨true,rfl⟩
  let f (A : Finset V) := (if k A = i then (1:ℝ) else 0) + H.G.lost (H.root r) A i
  have hon (A) (ha : H.arm t i A) : 1 ≤ f A := by
    by_cases hn : k A = i
    · simp [f,hn,lost]; split <;> simp
    · simp [f,hn,hk.miss hi (hi.mem ha) ha hn]
  have sub : ({U,W} : Finset (Finset V)) ⊆ H.parts t := by
    simpa [insert_subset_iff] using And.intro (hi.mem hu) (hi.mem hw)
  have hs : i ∈ H.G.separated (H.edges t) := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [credit,missed,ite_eq_left hs,lostPhase,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun A _ _ => by
    unfold f lost; split_ifs <;> norm_num))
  rw [sum_pair (show U ≠ W from hi)]
  linarith [hon _ hu,hon _ hw]

theorem Primary.charged_rep (hk : H.Primary t k) (hθ : ∀ i, H.owner i = theta H.x i)
    (hi : i ∈ H.purchased) :
    2 * H.G.delay (H.edges t) i ≤ H.credit k (H.edges t) i + (20/3) * H.owed (H.edges t) i := by
  have hn := H.owed_nn (H.edges t) i
  have hc : 0 ≤ H.credit k (H.edges t) i := sum_nonneg fun U _ => by split <;> simp
  by_cases hs : i ∈ H.G.separated (H.edges t)
  · have hl : H.live t i := (mem_filter.mp hs).2
    rw [delay,ite_eq_left hs]
    obtain ⟨s,hg⟩ := buys.mp hi
    have th : 3/20 ≤ theta H.x i := hg.threshold.trans_eq (hθ i)
    have hsum := sum_le_sum (s:=univ) fun r _ =>
      mul_le_mul_of_nonneg_right (hk.credit_incidence hl r) (increment_nonneg (share H.x r) i)
    simp only [add_mul,sum_add_distrib,← mul_sum] at hsum
    change 2 * theta H.x i ≤ H.credit k (H.edges t) i * theta H.x i + H.owed (H.edges t) i at hsum
    rcases le_total 2 (H.credit k (H.edges t) i) with h|h
    · linarith
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr th)]
  · rw [delay,ite_eq_right hs]; linarith

theorem Primary.charged_all (hk : H.Primary t k) (hθ : ∀ i, H.owner i = theta H.x i) :
    (∑ i ∈ H.purchased, 2 * H.G.delay (H.edges t) i) ≤ H.G.sepCharge (H.edges t) -
    H.unbought k (H.edges t) + 20/3 * H.G.NEphase H.root H.x (H.edges t) := by
  apply le_trans (sum_le_sum fun i hi => hk.charged_rep hθ hi)
  rw [sum_add_distrib,credit_total,← mul_sum,NEphase,ownerSum,sum_comm (s:=univ) (t:=univ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => H.owed_nn _ _)) (by norm_num))

variable {K : Finset E → Finset V → D} {P : Finset E}
def freeSum (H : Run V E D R) (K : Finset E → Finset V → D) (L : List (Phase V E)) :=
  integrate L (fun P => H.unbought (K P) P)

theorem integrated_purchases (h : H.G.History H.x.total P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (hθ : ∀ i, H.owner i = theta H.x i)
    (hk : ∀ t, H.Primary t (K (H.edges t))) :
    (∑ i ∈ H.purchased, 2 * H.G.meetTime L i) ≤ integrate L H.G.sepCharge - H.freeSum K L +
      20/3 * integrate L (H.G.NEphase H.root H.x) := by
  induction h with
  | done => simp [meetTime,freeSum,integrate]
  | @next P c t e L ht _ _ _ ih =>
    obtain ⟨j,hj⟩ := hs _ (List.mem_cons_self ..)
    have h1 := (hk j).charged_all hθ
    change H.edges j = P at hj
    rw [hj] at h1
    have h2 := ih (fun p hp => hs _ (List.mem_cons_of_mem _ hp))
    simp only [meetTime,freeSum,integrate,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at h2 ⊢
    conv_lhs => lhs; simp only [← mul_sum]
    rw [← mul_sum] at h1
    rw [← mul_sum] at h2
    rw [← mul_sum (s:=H.purchased) (a:=(2:ℝ))]
    linarith [mul_le_mul_of_nonneg_left h1 ht]

omit [Fintype E] [Fintype D] in
theorem union_price {A : D → Finset E} (hc : ∀ e, 0 ≤ c e) (I : Finset D) :
    price c (I.biUnion A) ≤ ∑ i ∈ I, price c (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [price]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (price_union hc _ _).trans (add_le_add le_rfl ih)

theorem buy_representatives (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t))) :
    ∃ B, (∀ t i, H.Good t i → H.G.Path B (H.G.first i) (H.G.second i)) ∧
      price c B ≤ integrate L H.G.sepCharge - H.freeSum K L +
      20/3 * (2 * integrate L (H.G.Dphase H.root H.x) + 2 * integrate L (H.G.fCharge H.root H.x)
        + 2 * (H.G.stats H.root H.x c L).excess) := by
  choose A ha using H.valid.shortest c
  refine ⟨H.purchased.biUnion A,?_,?_⟩
  · intro j i hi
    have sub : A i ⊆ H.purchased.biUnion A :=
      fun _ he => mem_biUnion.mpr ⟨i,buys.mpr ⟨j,hi⟩,he⟩
    exact mem_part.mp (part_grow sub _ (mem_part.mpr (ha i).1))
  let cost i := (price c (A i) - 2 * H.G.meetTime L i) * theta H.x i
  have hn i := sub_nonneg.mpr (h.distance (ha i).1)
  have hc : ∑ i ∈ H.purchased, cost i ≤ ∑ i, cost i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (hn i) (H.valid.theta_bounds i).1)
  have hsub : ∑ i ∈ H.purchased, price c (A i) ≤
      ∑ i ∈ H.purchased, (2 * H.G.meetTime L i + 20/3 * cost i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨s,hg⟩ := buys.mp hi
    have th : 3/20 ≤ theta H.x i := hg.threshold.trans_eq (hs.hθ i)
    unfold cost
    linarith [mul_nonneg (hn i) (sub_nonneg.mpr th)]
  rw [sum_add_distrib,← mul_sum] at hsub
  have he := h.spread H.valid ho ha
  have hit := integrated_purchases h hs.covers hs.hθ hk
  have hx : 0 ≤ integrate L (H.G.NEphase H.root H.x) := by
    have hh : ∀ P, 0 ≤ H.G.NEphase H.root H.x P := by
      intro P
      unfold NEphase ownerSum
      rw [sum_comm]
      exact sum_nonneg fun i _ => H.owed_nn _ _
    have hi := h.monotone hh
    simpa [integrate] using hi
  apply (union_price h.cost_nonneg H.purchased).trans
  unfold cost at hsub hc
  rw [← mul_sum] at hsub hit
  linarith


def widthTotal (H : Run V E D R) (K : Finset E → Finset V → D) (L : List (Phase V E)) :=
  integrate L (fun P => H.phaseP (K P) P)
def exteriorTotal (H : Run V E D R) (K : Finset E → Finset V → D) (L : List (Phase V E)) :=
  integrate L (fun P => H.phaseG (K P) P)
def thirdTotal (H : Run V E D R) (L : List (Phase V E)) :=
  integrate L (H.G.Dphase H.root H.x)

/-- Proposition on completion by isolated pairs. Both the purchase bound
and the retained-capacity estimate use the given LP point. -/
theorem isolated (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t))) :
    let s := H.G.stats H.root H.x c L
    ∃ F, H.G.feasible F ∧ H.G.forest F ∧ price c F ≤ s.B - s.J - s.Ds + 20/3 *
      (2 * H.thirdTotal L + 3 * s.F + 2 * s.excess + s.Z + 5/2 * H.widthTotal K L +
        H.exteriorTotal K L + (4 * (20/3) + 10) * s.Ds + 2 * s.J) := by
  obtain ⟨B,hbuy,hprice⟩ := buy_representatives h hs ho hk
  obtain ⟨F,hF,hg,hc⟩ := final_completion h hs hk hbuy
  refine ⟨F,hF,hg,?_⟩
  have ha := h.accounting H.valid
  obtain ⟨_,_,_,_,h0,_,_,hy,_⟩ := ha
  unfold freeSum at hprice
  simp only [widthTotal,exteriorTotal,thirdTotal,Stats.Ds,Stats.Ys,Stats.excess,Stats.J,
    Stats.L₀,Stats.Z,stats] at h0 hy hc hprice ⊢
  linarith only [h0,hy,hc,hprice]
end ForestBCR.Pruning.Run
