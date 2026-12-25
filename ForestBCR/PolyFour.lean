import ForestBCR.PolyCenterTrial

/-!
# Current runtime interface with explicit path inputs for the first center trial

The algorithm below discharges the empty trial, the greedy triples, the
isolated pairs, and the first center selection and attachments. It accepts a
menu producer and three remaining purchase programs. For the producer the
required correctness property is a path representation, not a bound on
center gains.

FlowWitness and the modules leading to GeneralBit supply the two path lists
and the remaining machine components.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params

abbrev LastPlans := Fin 3 → Request → Mask

def withCenters (P : Request → Menu) (Q : LastPlans) : OtherPlans :=
  Fin.cases (fun a => firstTrial a (P a)) Q

def roundWith (P : Request → Menu) (Q : LastPlans) := binaryRound (withCenters P Q)

theorem roundWith_time {P : Request → Menu} {Q : LastPlans}
    (hp : ComputableInPolyTime P requestEnc menuDataEnc)
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc) :
    BitTime (roundWith P Q) binaryRequest := by
  apply binaryRound_time
  intro j
  cases j using Fin.cases with
  | zero => exact firstTrial_time hp
  | succ i => exact ht i

structure TwoEstimates (s : Stats) (D P G t : ℝ) : Prop where
  exterior : (2 * A - 3 - 3 * hG / 2) * (G - t / (2 - A)) ≤
    t / q + p / q * (2 * D + 2 * s.F + 2 * s.excess) + 3 * s.excess +
    2 * (A + 1) * P + (s.F + 2 * P) / hG
  rays : ∃ T : ℝ,
      χ * T ≤ t / α + 2 * (1 + μ) * (D + s.F) + (2 * (g : ℝ) + 2 + Q) * s.excess +
        (4 * lam + 2 * Kstar * μ / lam ^ (g - 1)) * P + Kstar * (s.F + t / (2 - A)) +
        4 * (s.excess + A * lam * P) + (2 * D + 2 * s.F + 2 * s.excess + 6 * t) ∧
      s.Z ≤ T + t / (2 - A) + (lam + 2 * μ) * P + s.F + s.W

section Correct
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {P : Request → Menu} {Q : LastPlans}

def LastObligations (P : Request → Menu) (Q : LastPlans)
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    MenuWitness hp c L (P (request G c p)) ∧
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hh hp
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j, let S := edges m (Q j (request G c p))
              2 * G.savedRank S L - price (realWeights c) S ≤ t) →
        (let _ := lexTriples d
         ∑ u ∈ H.picked K L (realWeights c), (H.tripleTrial K L (realWeights c)).score u ≤ t) →
        TwoEstimates (G.stats id p.real (realWeights c) L) (H.thirdTotal L)
          (H.widthTotal K L) (H.exteriorTotal K L) t

theorem plans_remain (hc : ∀ e, 0 ≤ c e) (hp : G.Valid id p.real)
    (hb : LastObligations P Q G c p hp) : Remaining (withCenters P Q) G c p hp := by
  intro hn L hh hlog
  let _ := priorityOrder (request G c p) d
  intro _ _ k hk t ht hq scores
  have : Nonempty (Fin d) := by
    by_contra he
    apply hn
    rintro U hu ⟨i,_⟩
    exact he ⟨i⟩
  obtain ⟨hz,he⟩ := hb hn L hh hlog
  have hs := he k hk t ht (fun j => hq j.succ) scores
  exact ⟨firstTrial_correct hp hc hh hlog hz (hq 0),hs.exterior,hs.rays⟩

end Correct

theorem conditional_four (P : Request → Menu) (Q : LastPlans)
    (hP : ComputableInPolyTime P requestEnc menuDataEnc)
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc) :
    BitTime (roundWith P Q) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      LastObligations P Q G c p hp →
      let F := edges m (roundWith P Q (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  refine ⟨roundWith_time hP ht,?_⟩
  intro n m d G c p hc hp hb
  have hall : ∀ j, ComputableInPolyTime (withCenters P Q j) requestEnc maskEnc := by
    intro j
    cases j using Fin.cases with
    | zero => exact firstTrial_time hP
    | succ i => exact ht i
  exact (conditional_binary (withCenters P Q) hall).2 G c p hc hp (plans_remain hc hp hb)

end ForestBCR.Poly
