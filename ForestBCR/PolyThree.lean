import ForestBCR.PolyTriplePurchase

/-!
# Reduction after verifying the empty, triple and isolated-pair trials

The executable part now includes three of the seven trials. The width
estimate is proved here for the actual machine, using the computed
history, primary order, phase durations, scores and physical connections.
No optimality or runtime assumptions on those trials are made.

This intermediate reduction takes four additional purchase builders.
The composition in GeneralBit supplies them all.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params

abbrev OtherPlans := Fin 4 → Request → Mask

def withTriples (Q : OtherPlans) : Plan := Fin.cases purchase3 Q

theorem withTriples_time {Q : OtherPlans}
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc) :
    ∀ j, ComputableInPolyTime (withTriples Q j) requestEnc maskEnc := by
  intro j
  cases j using Fin.cases with
  | zero => exact purchase3_time
  | succ i => exact ht i

structure ThreeEstimates (s : Stats) (D P G t : ℝ) : Prop where
  centers : (1 - h / 2) * D ≤ t / q + s.F / h + 2 * (1 + p / q) * (s.F + s.excess)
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
    {p : RatPoint m d n} {Q : OtherPlans}

def Remaining (Q : OtherPlans) (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hh hp
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j, let S := edges m (Q j (request G c p))
              2 * G.savedRank S L - price (realWeights c) S ≤ t) →
        (let _ := lexTriples d
         ∑ u ∈ H.picked K L (realWeights c), (H.tripleTrial K L (realWeights c)).score u ≤ t) →
        ThreeEstimates (G.stats id p.real (realWeights c) L) (H.thirdTotal L)
          (H.widthTotal K L) (H.exteriorTotal K L) t

theorem remaining_suffices (hc : ∀ e, 0 ≤ c e) (hp : G.Valid id p.real)
    (hb : Remaining Q G c p hp) : Suffices (withTriples Q) G c p hp := by
  intro hn L hh hlog
  let _ := priorityOrder (request G c p) d
  let _ := lexTriples d
  let H := Run.mkRun hh hp
  intro _ _ k hk t ht hq
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  have hw := clock_of_schedule G c p hp hc hh hlog
  have gain := computed_triple_gain G c p (H:=H) rfl hc hw hh hs hk
  have scores := gain.trans (hq 0)
  have he := hb hn L hh hlog k hk t ht (fun j => hq j.succ) scores
  exact ⟨he.centers, Run.width_of_scores (H:=H) hh hs ho hk ht scores,he.exterior,he.rays⟩

end Correct

theorem conditional_three (Q : OtherPlans)
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc)
    (build : ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
       (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real, Remaining Q G c p hp) :
    ∃ B : Request → Mask,
      (∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
        ComputableInTimeAndSpaceOfLength B requestEnc maskEnc t s) ∧
      ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
        (p : RatPoint m d n), (∀ e, 0 ≤ c e) → G.Valid id p.real →
        let F := edges m (B (request G c p))
        G.feasible F ∧ G.forest F ∧
        price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total :=
  conditional_uniform (withTriples Q) (withTriples_time ht)
    (fun G c p hc hp => remaining_suffices hc hp (build G c p hc hp))

end ForestBCR.Poly
