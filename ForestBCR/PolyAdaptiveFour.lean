import ForestBCR.PolyFour
import ForestBCR.PolyAdaptive

/-!
# An adaptive guarantee with an explicit center menu

For every finite menu the algorithm runs in time polynomial in the joint
binary input. It always has the ordinary factor two guarantee. If the menu
represents the prescribed directed path masses, the three remaining trials
can be omitted at a loss quantified solely by Z and the exterior term G.
In particular Z + G ≤ B/7 suffices for the stated factor.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params

def menuTrials (z : Menu) (i : Fin 6) : Request → Mask :=
  if i = 0 then purchase3 else if i = 1 then (fun a => firstTrial a z) else fun _ => []

def fourway (z : Request × Menu) := portfolio (menuTrials z.2) buy (unpack z.1)

theorem portfolio_aux {I : Type} {input : I ↪ List Bool} {a : I → Request}
    {P : I → Fin 6 → Request → Mask}
    (ha : ComputableInPolyTime a input requestEnc)
    (ht : ∀ i, ComputableInPolyTime (fun z => P z i (a z)) input maskEnc) :
    ComputableInPolyTime (fun z => portfolio (P z) buy (a z)) input maskEnc :=
  select_time (timed := fun j z => timed (a z) (P z j (a z))) ha.fst'.snd'
    (ordinary_time ha.fst'.fst' ha.fst'.snd' (buy_time.comp ha))
    (fun j => finish_time.comp ((ha.fst'.fst'.prod (ht j)).prod (history_time.comp ha)))

theorem fourway_time : BitTime fourway (encProd binaryRequest menuDataEnc) := by
  let a := unpack_time.comp (fst binaryRequest menuDataEnc)
  let z := snd binaryRequest menuDataEnc
  have ht (i : Fin 6) : ComputableInPolyTime
      (fun x : Request × Menu => menuTrials x.2 i (unpack x.1))
      (encProd binaryRequest menuDataEnc) maskEnc := by
    unfold menuTrials
    by_cases h : i = 0
    · simp only [h,ite_true]
      exact purchase3_time.comp a
    by_cases h' : i = 1
    · simp only [h',ite_true]
      exact centerPurchase_time a z.fst' z.snd'
    simp only [h,h',ite_false]
    exact const []
  exact bit_time (portfolio_aux (P:=fun z : Request × Menu => menuTrials z.2) a ht)

section Numerical
variable {s : Stats} {U D P G : ℝ}

theorem fourway_numeric (hf : 0 ≤ s.F) (hw : 0 ≤ s.W) (hk : 0 ≤ s.K)
    (hd : 0 ≤ s.Dn) (hl : 0 ≤ s.L₀) (hk' : s.K ≤ s.Dn/(2/5))
    (ht : U ≤ 2 * s.Y)
    (hD : (1 - h / 2) * D ≤ (2*s.Y-U) / q + s.F / h + 2 * (1 + p / q) * (s.F + s.excess))
    (hP : (1 - h / 2) * P ≤ 5 * Real.log 5 / 3 *
      (3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h) + 3 * (s.F + D))
    (hU : U ≤ s.B - s.J - s.Ds + 20/3 *
      (2 * D + 3 * s.F + 2 * s.excess + s.Z + 5/2 * P + G +
        (4 * (20/3) + 10) * s.Ds + 2 * s.J)) :
    U ≤ 2*s.B - max 0 (s.B - 20/3 * (s.Z + G)) / 3308 := by
  have he : 0 ≤ s.excess := by unfold Stats.excess Stats.J;linarith
  have hh : 0 ≤ 3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h := by
    unfold h;linarith
  have ha := mul_le_mul_of_nonneg_right
    (by linarith [log_five] : 5 * Real.log 5 / 3 ≤ 161 / 60) hh
  have hx := hP.trans (add_le_add_left ha _)
  unfold h Stats.excess Stats.J at hx
  unfold Stats.Ds Stats.excess Stats.J at hU
  norm_num [h,q,p,Stats.excess,Stats.J] at hD
  have heq : s.B - s.Y = s.F + s.W + s.Dn + s.L₀ := by unfold Stats.L₀;ring
  rcases le_total 0 (s.B - 20/3 * (s.Z + G)) with hr|hr
  · rw [max_eq_right hr]
    linarith only [hf,hw,hk,hd,hl,hk',hD,ht,hx,hU,heq]
  · rw [max_eq_left hr]
    linarith only [hf,hw,hd,hl,ht,heq]

theorem fourway_strict (hU : U ≤ 2*s.B - max 0 (s.B - 20/3 * (s.Z + G)) / 3308)
    (hb : 0 ≤ s.B) (ht : s.Z + G ≤ s.B/7) :
    U ≤ (2 - 1/115000) * s.B := by
  linarith only [hU,hb,ht,le_max_right (0:ℝ) (s.B - 20/3 * (s.Z + G))]

end Numerical

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n)

theorem adaptive_four (z : Menu) (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let a := request G c p
    let F := edges m (fourway (a,z))
    let U := price (realWeights c) F
    let B := budget (realWeights c) p.real.total
    G.feasible F ∧ G.forest F ∧ U ≤ 2*B ∧
    ∃ L, ∃ hist : G.History p.real.total ∅ (realWeights c) L, history a = schedule L ∧
      let _ := priorityOrder a d
      let H := Run.mkRun hist hp
      let s := G.stats id p.real (realWeights c) L
      ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
        (∀ t, H.Primary t (k (H.edges t))) →
        MenuWitness hp c L z →
        let W := H.exteriorTotal k L
        U ≤ 2*B - max 0 (B - 20/3 * (s.Z + W)) / 3308 ∧
          (s.Z + W ≤ B/7 → U ≤ (2 - 1/115000) * B) := by
  dsimp only [fourway]
  rw [unpack_eq]
  let a := request G c p
  let F := edges m (portfolio (menuTrials z) buy a)
  let U := price (realWeights c) F
  obtain ⟨hf,hforest,L,hh,hlog,ht,hres⟩ := portfolio_correct G c p (menuTrials z) buy hp hc
  have hbound : U ≤ 2 * charged L := by
    have z₀ := ht 2
    rw [show (menuTrials z) 2 a = [] from rfl, timedBound,edges_nil,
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
  have hq : 2 * G.savedRank (edges m (purchase3 a)) L -
      price (realWeights c) (edges m (purchase3 a)) ≤ 2 * charged L - U := by
    have hx : U ≤ timedBound G c L (purchase3 a) := ht 0
    unfold timedBound at hx
    linarith only [hx]
  have hP := Run.width_of_scores (H:=H) hh hs ho hk (sub_nonneg.mpr hbound) (gain.trans hq)
  have hA : ∀ i, G.Shortest (realWeights c) i (paths G c i) := by
    intro i
    obtain ⟨T,ht'⟩ := hp.shortest (realWeights c) i
    exact shortest_correct G c i hc ⟨T,ht'.1⟩
  have hB := buy_eq G c p (H := H) rfl rfl hlog hs
  obtain ⟨y,hy,hcov,hy'⟩ := Run.purchased_residual (H:=H) hA hB hh hs ho hk
  have hU := (hres y hy hcov).trans hy'
  have hcenter : 2 * G.savedRank (edges m (firstTrial a z)) L -
      price (realWeights c) (edges m (firstTrial a z)) ≤ 2 * charged L - U := by
    have hx : U ≤ timedBound G c L (firstTrial a z) := ht 1
    unfold timedBound at hx
    linarith only [hx]
  have hD := firstTrial_correct hp hc hh hlog hz hcenter
  have hmain := fourway_numeric hf0 hw hk0 hd hl hk' hbound hD hP hU
  exact ⟨hmain,fourway_strict hmain (hp.budget_nonneg (c:=realWeights c)
    (fun e => Rat.cast_nonneg.mpr (hc e)))⟩

end Correct
end ForestBCR.Poly
