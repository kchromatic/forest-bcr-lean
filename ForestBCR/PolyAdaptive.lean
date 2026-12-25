import ForestBCR.PolyBinary

/-!
# An unconditional instance-dependent improvement

Run only the empty, triple and isolated-pair trials. For the actual
output of this binary machine we prove

  cost ≤ 2B − max(0, B − (20/3)(10D + Z + G)) / 1400.

Here B is the LP budget and D, Z, G are the manuscript quantities for
the actual history. In particular, 10D + Z + G ≤ 4B/27 suffices for
the manuscript factor regardless of the number of terminals. This
sufficient condition is used only in the analysis. It is not assumed to
hold on all instances.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params

def justThree (i : Fin 6) : Request → Mask :=
  if i = 0 then purchase3 else fun _ => []

def threeway : Request → Mask := portfolio justThree buy ∘ unpack

theorem threeway_time : BitTime threeway binaryRequest := by
  refine bit_time ((portfolio_time (P:=justThree) ?_ buy_time).comp unpack_time)
  intro j
  unfold justThree
  split
  · exact purchase3_time
  · exact const []

section Numerical
variable {s : Stats} {U D P G : ℝ}

theorem threeway_numeric (hf : 0 ≤ s.F) (hw : 0 ≤ s.W) (hk : 0 ≤ s.K)
    (hd : 0 ≤ s.Dn) (hl : 0 ≤ s.L₀) (hk' : s.K ≤ s.Dn/(2/5))
    (hD : 0 ≤ D) (ht : U ≤ 2 * s.Y)
    (hP : (1 - h / 2) * P ≤ 5 * Real.log 5 / 3 *
      (3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h) + 3 * (s.F + D))
    (hU : U ≤ s.B - s.J - s.Ds + 20/3 *
      (2 * D + 3 * s.F + 2 * s.excess + s.Z + 5/2 * P + G +
        (4 * (20/3) + 10) * s.Ds + 2 * s.J)) :
    U ≤ 2*s.B - max 0 (s.B - 20/3 * (10*D + s.Z + G)) / 1400 := by
  have he : 0 ≤ s.excess := by unfold Stats.excess Stats.J;linarith
  have hh : 0 ≤ 3 / 2 * (2*s.Y-U) + 5 * s.excess + s.F / h := by
    unfold h;linarith
  have ha := mul_le_mul_of_nonneg_right
    (by linarith [log_five] : 5 * Real.log 5 / 3 ≤ 161 / 60) hh
  have hx := hP.trans (add_le_add_left ha _)
  unfold h Stats.excess Stats.J at hx
  unfold Stats.Ds Stats.excess Stats.J at hU
  have heq : s.B - s.Y = s.F + s.W + s.Dn + s.L₀ := by unfold Stats.L₀;ring
  rcases le_total 0 (s.B - 20/3 * (10*D + s.Z + G)) with hr|hr
  · rw [max_eq_right hr]
    linarith only [hf,hw,hk,hd,hl,hk',hD,ht,hx,hU,heq]
  · rw [max_eq_left hr]
    linarith only [hf,hw,hd,hl,ht,heq]

theorem threeway_strict (hU : U ≤ 2*s.B - max 0 (s.B - 20/3 * (10*D + s.Z + G)) / 1400)
    (hb : 0 ≤ s.B) (ht : 10*D + s.Z + G ≤ 4*s.B/27) :
    U ≤ (2 - 1/115000) * s.B := by
  linarith only [hU,hb,ht,le_max_right (0:ℝ) (s.B - 20/3 * (10*D + s.Z + G))]

end Numerical

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n)

theorem adaptive (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let a := request G c p
    let F := edges m (threeway a)
    let U := price (realWeights c) F
    let B := budget (realWeights c) p.real.total
    G.feasible F ∧ G.forest F ∧ U ≤ 2*B ∧
    ∃ L, ∃ hist : G.History p.real.total ∅ (realWeights c) L, history a = schedule L ∧
      let _ := priorityOrder a d
      let H := Run.mkRun hist hp
      let s := G.stats id p.real (realWeights c) L
      ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
        (∀ t, H.Primary t (k (H.edges t))) →
        let D := H.thirdTotal L
        let W := H.exteriorTotal k L
        U ≤ 2*B - max 0 (B - 20/3 * (10*D + s.Z + W)) / 1400 ∧
          (10*D + s.Z + W ≤ 4*B/27 → U ≤ (2 - 1/115000) * B) := by
  dsimp only [threeway,Function.comp_apply]
  rw [unpack_eq]
  let a := request G c p
  let F := edges m (portfolio justThree buy a)
  let U := price (realWeights c) F
  obtain ⟨hf,hforest,L,hh,hlog,ht,hres⟩ := portfolio_correct G c p justThree buy hp hc
  have hbound : U ≤ 2 * charged L := by
    have z := ht 1
    rw [show justThree 1 a = [] from rfl, timedBound,edges_nil,
      show price (realWeights c) ∅ = 0 by simp [price]] at z
    exact z.trans (by linarith [hh.nonneg_rank ∅])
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
  intro k hk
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
  have hD : 0 ≤ H.thirdTotal L := by
    have hnn : ∀ P, 0 ≤ H.G.Dphase H.root H.x P := by
      intro P
      unfold Network.Dphase ownerSum
      refine sum_nonneg fun r _ => sum_nonneg fun i _ => mul_nonneg ?_ (increment_nonneg _ _)
      unfold Network.third
      dsimp only
      split <;> norm_num
    simpa [Run.thirdTotal,integrate] using hh.monotone hnn
  have hmain := threeway_numeric hf0 hw hk0 hd hl hk' hD hbound hP hU
  exact ⟨hmain,threeway_strict hmain (hp.budget_nonneg (c:=realWeights c)
    (fun e => Rat.cast_nonneg.mpr (hc e)))⟩

end Correct
end ForestBCR.Poly
