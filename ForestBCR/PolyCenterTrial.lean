import ForestBCR.PolyCenterLaw

/-!
# Interface for a path decomposition algorithm

A producer only has to return an explicit list of masks and the probability
matrix for the first center trial. To verify the producer one must exhibit
two directed path packings with the prescribed terminal masses, the outside
orientation, and a map sending every positive-probability center in the
first packing to its actual mask. Probabilities are added for equal indices.

PolySeven feeds the first path list to this reduction. FlowWitness
proves the guarantees for the computed lists.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Run Selection Window
open scoped Classical

abbrev Menu := List Mask × ProbMatrix
abbrev menuDataEnc := encProd menuEnc probEnc

def firstTrial (a : Request) (z : Menu) := centerPurchase a z.1 z.2

theorem firstTrial_time {P : Request → Menu}
    (ht : ComputableInPolyTime P requestEnc menuDataEnc) :
    ComputableInPolyTime (fun a => firstTrial a (P a)) requestEnc maskEnc :=
  centerPurchase_time id' ht.fst' ht.snd'

noncomputable section

variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {L : List (Phase (Fin n) (Fin m))}

def MenuWitness (hp : G.Valid id p.real) (c : Fin m → ℚ)
    (L : List (Phase (Fin n) (Fin m))) (z : Menu) : Prop :=
  let _ := priorityOrder (request G c p) d
  ∃ (u : Lists G id p.real) (f : Fin n × AP (Fin m) → Fin z.1.length),
    (∀ a ∈ L, u.outside a.prior) ∧
    (∀ i x, 0 < (u.centers hp).choose.wt i (some x) →
      bundle m z.1 (f x) = directedPath x) ∧
    Distribution z.2 (transfer (u.centers hp).choose (Option.map f))

theorem exp_decide {X : Type} [Fintype X] (q r : DecidableEq (Fin d))
    (ν : Law (Fin d) X) (F : (Fin d → X) → ℝ) :
    @Law.exp (Fin d) X _ q _ ν F = @Law.exp (Fin d) X _ r _ ν F := by
  rw [Subsingleton.elim q r]

theorem firstTrial_correct [Nonempty (Fin d)] (hp : G.Valid id p.real)
    (hc : ∀ i, 0 ≤ c i) (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) {z : Menu} (hz : MenuWitness hp c L z)
    {t : ℝ} (ht : let S := edges m (firstTrial (request G c p) z)
      2 * G.savedRank S L - price (realWeights c) S ≤ t) :
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hist hp
    let s := G.stats id p.real (realWeights c) L
    (1 - Params.h / 2) * H.thirdTotal L ≤ t / Params.q + s.F / Params.h +
      2 * (1 + Params.p / Params.q) * (s.F + s.excess) := by
  let _ := priorityOrder (request G c p) d
  let H := Run.mkRun hist hp
  have hs : H.Sync L := Run.sync_mkRun hist hp
  have ho := priority_ordered G c p hist hlog
  have hw := clock_of_schedule G c p hp hc hist hlog
  obtain ⟨u,f,hout,hf,hd⟩ := hz
  have hgain := (computed_center_gain G c p z.1 (H:=H) rfl hc hw hist hd hs).trans ht
  have he := outcome_transfer G (realWeights c) L (u.centers hp).choose
    directedPath (bundle m z.1) f hf
  refine center_estimate hist hp ho u hout ?_
  rw [← he]
  exact (exp_decide (priorityOrder (request G c p) d).toDecidableEq
    (instDecidableEqFin d) _ _).trans_le hgain

end
end ForestBCR.Poly
