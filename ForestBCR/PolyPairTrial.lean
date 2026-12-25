import ForestBCR.PolyPairGain

/-!
# The paired-center trial from a supplied path catalog

The physical, deterministic purchase earns the predicted paired-center
score. The only required input beyond the original request is the catalog
of the unions of the two owner paths with their indices and the correctly
aggregated probability matrix. The maximizing flow stays on the proof side.
-/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section

variable {n m d : ℕ} {X : Type} [Fintype X] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {D : H.Original X} {z : DataSet}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}

theorem computed_paired_gain [Nonempty (Fin d)]
    (hg : H.G = G) (hc : ∀ i, 0 ≤ c i) (hD : Represents D z)
    (hw : observe (clock (request G c p)) = phases L)
    (hist : G.History p.real.total ∅ (realWeights c) L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      let F := edges m (buy (request G c p) z)
      @CenterTrials.Trial.predicted _ _ _ _ _ (LinearOrder.toDecidableEq) _
        (D.trial k L (realWeights c)) ≤ 2 * G.savedRank F L - price (realWeights c) F := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk F
  let a := request G c p
  let l := z.1
  have hd : a.1.1.2.length = d := by simp [a,request,config,encode]
  obtain ⟨f,hn,hμ⟩ := hD
  obtain ⟨s',ν,hν,hp,hpos',hgain⟩ := dual_correct a l hd hμ
  obtain ⟨s,hpos,he⟩ := pullback hpos'
  subst s'
  have heq := scores_eq G c p hg hc hn hw s hpos hs hk
  have hpush := push_exp D.centers.choose (fun i => Option.map (f i))
    (catalogScore a l) (result D k L (realWeights c))
    (fun s h => scores_eq G c p hg hc hn hw s h hs hk)
  have hsel : Picked (derandomize (dual a l) z.2) f s := ⟨ν,hν,hp⟩
  have hearn := gain_of_physical G c p hg hc hn hw hist hsel hpos hs hk
  unfold CenterTrials.Trial.predicted
  exact (exp_decide (priorityOrder a d).toDecidableEq (instDecidableEqFin d)
    D.centers.choose (result D k L (realWeights c))).trans_le
      (hpush.symm.trans_le (hgain.trans (heq.trans_le hearn)))

theorem pairedTarget [Nonempty (Fin d)] (hc : ∀ i, 0 ≤ c i)
    (hp : G.Valid id p.real) (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) :
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hist hp
    (∀ t, H.Primary t (k (H.edges t))) → CatalogWitness H L z →
    PairedTarget H k L (realWeights c) (edges m (buy (request G c p) z)) := by
  let _ := priorityOrder (request G c p) d
  intro _ H hk hz
  obtain ⟨u,hu,hD⟩ := hz
  have hw := clock_of_schedule G c p hp hc hist hlog
  exact ⟨u,hu,computed_paired_gain G c p (H:=H) rfl hc hD hw hist (Run.sync_mkRun hist hp) hk⟩

end
end ForestBCR.Poly.Paired
