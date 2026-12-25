import ForestBCR.PolySeven
import ForestBCR.PolyAdaptiveFour
import ForestBCR.PolyAdaptiveStar

/-!
# An adaptive binary machine with six implemented trials

With the two weighted directed path lists as additional input this
machine has a cost improvement depending only on the remaining statistic
Z. In particular it attains the stated factor whenever Z ≤ 11B/100.
It simultaneously retains the stronger estimates for small D and G.
The runtime bound includes both lists in the input length.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params
open Paired (Paths PathWitness pairPathsEnc)

def listTrials (z : Paths × Paths) (i : Fin 6) (a : Request) : Mask :=
  if i = 0 then purchase3 a
  else if i = 1 then firstTrial a (Paired.firstData a z.1)
  else if i = 2 then rootPurchase a
  else if i = 3 then Paired.buy a (Paired.pairData a z.1 z.2)
  else []

def sixway (z : Request × Paths × Paths) := portfolio (listTrials z.2) buy (unpack z.1)

theorem sixway_time :
    ComputableInPolyTime sixway (encProd binaryRequest pairPathsEnc) maskEnc := by
  let a := unpack_time.comp (fst binaryRequest pairPathsEnc)
  let z := snd binaryRequest pairPathsEnc
  refine portfolio_aux (P:=fun z : Request × Paths × Paths => listTrials z.2) a ?_
  intro i
  dsimp only [listTrials]
  split
  · exact purchase3_time.comp a
  split
  · exact centerPurchase_time a (Paired.firstData_time a z.fst').fst'
      (Paired.firstData_time a z.fst').snd'
  split
  · exact (Deletion.purchase_time rootTests_time).comp a
  split
  · exact Paired.buy_time a (Paired.pairData_time a z.fst' z.snd')
  · exact const []

theorem sixway_bits : BitTime sixway (encProd binaryRequest pairPathsEnc) := bit_time sixway_time

section Numerical
variable {s : Stats} {U D P G : ℝ}

theorem sixway_numeric (hf : 0 ≤ s.F) (hw : 0 ≤ s.W) (hk : 0 ≤ s.K)
    (hd : 0 ≤ s.Dn) (hl : 0 ≤ s.L₀) (hk' : s.K ≤ s.Dn/(2/5))
    (ht : U ≤ 2 * s.Y)
    (hD : (1 - h / 2) * D ≤ (2*s.Y-U) / q + s.F / h + 2 * (1 + p / q) * (s.F + s.excess))
    (hP : (1 - h / 2) * P ≤ 5 * Real.log 5 / 3 *
      (3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h) + 3 * (s.F + D))
    (hG : ExteriorBound s D P G (2*s.Y-U))
    (hU : U ≤ s.B - s.J - s.Ds + 20/3 *
      (2 * D + 3 * s.F + 2 * s.excess + s.Z + 5/2 * P + G +
        (4 * (20/3) + 10) * s.Ds + 2 * s.J)) :
    U ≤ 2*s.B - max 0 (s.B - 20/3 * s.Z) / 30173 := by
  have he : 0 ≤ s.excess := by unfold Stats.excess Stats.J;linarith
  have hh : 0 ≤ 3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h := by
    unfold h;linarith
  have ha := mul_le_mul_of_nonneg_right
    (by linarith [log_five] : 5 * Real.log 5 / 3 ≤ 161 / 60) hh
  have hx := hP.trans (add_le_add_left ha _)
  unfold h Stats.excess Stats.J at hx
  unfold Stats.Ds Stats.excess Stats.J at hU
  norm_num [ExteriorBound,A,Params.hG,h,q,p,Stats.excess,Stats.J] at hD hG
  have heq : s.B - s.Y = s.F + s.W + s.Dn + s.L₀ := by unfold Stats.L₀;ring
  rcases le_total 0 (s.B - 20/3 * s.Z) with hr|hr
  · rw [max_eq_right hr]
    linarith only [hf,hw,hk,hd,hl,hk',hD,ht,hx,hU,hG,heq]
  · rw [max_eq_left hr]
    linarith only [hf,hw,hd,hl,ht,heq]

theorem sixway_strict (hU : U ≤ 2*s.B - max 0 (s.B - 20/3 * s.Z) / 30173)
    (hb : 0 ≤ s.B) (ht : s.Z ≤ 11*s.B/100) :
    U ≤ (2 - 1/115000) * s.B := by
  linarith only [hU,hb,ht,le_max_right (0:ℝ) (s.B - 20/3 * s.Z)]

end Numerical

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n)

theorem starExterior [Nonempty (Fin d)] (z : Paths × Paths)
    (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    {L : List (Phase (Fin n) (Fin m))} (hh : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    (hz : PathWitness hp c L z) :
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (k (H.edges j))) →
      ∀ t : ℝ, (∀ j, let F := edges m (listTrials z j a)
        2*G.savedRank F L - price (realWeights c) F ≤ t) →
      ExteriorBound (G.stats id p.real (realWeights c) L) (H.thirdTotal L)
        (H.widthTotal k L) (H.exteriorTotal k L) t := by
  intro a
  let _ := priorityOrder a d
  intro _ H k hk t ht
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  have hw := clock_of_schedule G c p hp hc hh hlog
  obtain ⟨hpack,hprice⟩ := Deletion.solve_correct G c p rootTests hc hp hh hlog hk
  let S := Deletion.survivors d (Deletion.solve rootTests a).1
  have hd : Deletion.DistanceTests H k L (realWeights c) S :=
    Deletion.stars_shortfall G c p (H:=H) rfl rfl hc hw hs hk hpack
  have hl := hprice t (ht 2)
  obtain ⟨u,hu,hpred⟩ := Paired.pairedTarget G c p hc hp hh hlog hk (Paired.pair_witness hp hh hz)
  choose x w hx using Run.common_max hs ho hk
  refine Deletion.exterior_of_prediction u hx hh hs ho hk hd (hpred.trans (ht 3)) ?_ hu
  refine le_trans ?_ hl
  exact le_of_eq (sum_congr (by ext; simp only [mem_compl];rfl) (fun _ _ => rfl))

theorem adaptive_six (z : Paths × Paths) (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let a := request G c p
    let F := edges m (sixway (a,z))
    let U := price (realWeights c) F
    let B := budget (realWeights c) p.real.total
    G.feasible F ∧ G.forest F ∧ U ≤ 2*B ∧
    ∃ L, ∃ hist : G.History p.real.total ∅ (realWeights c) L, history a = schedule L ∧
      let _ := priorityOrder a d
      let H := Run.mkRun hist hp
      let s := G.stats id p.real (realWeights c) L
      ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
        (∀ t, H.Primary t (k (H.edges t))) →
        PathWitness hp c L z →
        let W := H.exteriorTotal k L
        U ≤ 2*B - max 0 (B - 20/3 * (s.Z + W)) / 3308 ∧
        U ≤ 2*B - max 0 (B - 20/3 * s.Z) / 30173 ∧
        (s.Z + W ≤ B/7 ∨ s.Z ≤ 11*B/100 → U ≤ (2 - 1/115000) * B) := by
  dsimp only [sixway]
  rw [unpack_eq]
  let a := request G c p
  let F := edges m (portfolio (listTrials z) buy a)
  let U := price (realWeights c) F
  obtain ⟨hf,hforest,L,hh,hlog,ht,hres⟩ := portfolio_correct G c p (listTrials z) buy hp hc
  have hbound : U ≤ 2 * charged L := by
    have z₀ := ht 4
    rw [show listTrials z 4 a = [] from rfl, timedBound,edges_nil,
      show price (realWeights c) ∅ = 0 by simp [price]] at z₀
    exact z₀.trans (by linarith [hh.nonneg_rank ∅])
  obtain ⟨hf0,hw,hk0,hd,hl,hk',_,_,heq⟩ := hh.accounting hp
  have h₂ : U ≤ 2 * budget (realWeights c) p.real.total := by
    have ht' : U ≤ 2 * (G.stats id p.real (realWeights c) L).Y := hbound
    change U ≤ 2 * (G.stats id p.real (realWeights c) L).B
    unfold Stats.Ds at heq
    linarith only [ht',heq,hf0,hw,hd,hl]
  refine ⟨hf,hforest,h₂,L,hh,hlog,?_⟩
  let _ := priorityOrder a d
  let _ := lexTriples d
  let H := Run.mkRun hh hp
  intro k hk hz
  have : Nonempty (Fin d) := ⟨k ∅ ∅⟩
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  have hw' := clock_of_schedule G c p hp hc hh hlog
  have gain := computed_triple_gain G c p (H:=H) rfl hc hw' hh hs hk
  have hq (j) : 2 * G.savedRank (edges m (listTrials z j a)) L -
      price (realWeights c) (edges m (listTrials z j a)) ≤ 2 * charged L - U := by
    have hx : U ≤ timedBound G c L (listTrials z j a) := ht j
    unfold timedBound at hx
    linarith only [hx]
  have hP := Run.width_of_scores (H:=H) hh hs ho hk (sub_nonneg.mpr hbound) (gain.trans (hq 0))
  have hA : ∀ i, G.Shortest (realWeights c) i (paths G c i) := by
    intro i
    obtain ⟨T,ht'⟩ := hp.shortest (realWeights c) i
    exact shortest_correct G c i hc ⟨T,ht'.1⟩
  have hB := buy_eq G c p (H := H) rfl rfl hlog hs
  obtain ⟨y,hy,hcov,hy'⟩ := Run.purchased_residual (H:=H) hA hB hh hs ho hk
  have hU := (hres y hy hcov).trans hy'
  have hD := firstTrial_correct hp hc hh hlog (Paired.first_witness hp hz) (hq 1)
  have hG := starExterior G c p z hc hp hh hlog hz k hk _ hq
  have h₄ := fourway_numeric hf0 hw hk0 hd hl hk' hbound hD hP hU
  have h₆ := sixway_numeric hf0 hw hk0 hd hl hk' hbound hD hP hG hU
  have hb := hp.budget_nonneg (c:=realWeights c) (fun e => Rat.cast_nonneg.mpr (hc e))
  exact ⟨h₄,h₆,Or.rec (fourway_strict h₄ hb) (sixway_strict h₆ hb)⟩

end Correct
end ForestBCR.Poly
