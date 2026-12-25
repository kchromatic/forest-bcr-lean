import ForestBCR.PolyPairTrial
import ForestBCR.PolyProductProof

/-!
# Both center trials from two directed path lists

The same path producer feeds the first and paired trials. This module
proves, for the deterministic binary machine, the full reduction to the
path producer and the ray procedures. Only the latter need additional
deletion tests. The condition on their output is stated in terms of the
actual greedy-triple score, survivor set and computed physical gain.

GeneralBit instantiates both path and ray procedures on unrestricted inputs.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params
open Deletion (Tests FastTests Packs solve survivors addStars DistanceTests)
open Paired (Paths PathWitness pairPathsEnc)
open scoped Classical

abbrev PathBuilder := Request → Paths × Paths
abbrev RayBuilder := Request × Slot → Mask
def FastPaths (P : PathBuilder) := ComputableInPolyTime P requestEnc pairPathsEnc
def FastRays (R : RayBuilder) := ComputableInPolyTime R (encProd requestEnc slotEnc) maskEnc

def firstFrom (P : PathBuilder) (a : Request) := Paired.firstData a (P a).1

def pairedFrom (P : PathBuilder) (a : Request) :=
  Paired.buy a (Paired.pairData a (P a).1 (P a).2)

def lastTwo (P : PathBuilder) (R : RayBuilder) : Later :=
  fun i z => if i = 0 then pairedFrom P z.1 else R z

def seven (P : PathBuilder) (T : Tests) (R : RayBuilder) :=
  roundWith (firstFrom P) (lastThree (addStars T) (lastTwo P R))

variable {P : PathBuilder} {T : Tests} {R : RayBuilder}

theorem firstFrom_time (hp : FastPaths P) :
    ComputableInPolyTime (firstFrom P) requestEnc menuDataEnc := by
  unfold FastPaths at hp
  exact Paired.firstData_time id' hp.fst'

theorem pairedFrom_time (hp : FastPaths P) :
    ComputableInPolyTime (pairedFrom P) requestEnc maskEnc := by
  unfold FastPaths at hp
  exact Paired.buy_time id' (Paired.pairData_time id' hp.fst' hp.snd')

theorem lastTwo_time (hp : FastPaths P) (hr : FastRays R) :
    FastLater (lastTwo P R) := by
  intro i
  change ComputableInPolyTime (fun z : Request × Slot => if i = 0 then pairedFrom P z.1 else R z) _ _
  by_cases h : i = 0
  · simp only [h,ite_true]
    exact (pairedFrom_time hp).comp (fst _ _)
  · simp only [h,ite_false]
    exact hr

section Correct
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n}

def PathsFor (P : PathBuilder) (G : Network (Fin n) (Fin m) (Fin d))
    (c : Fin m → ℚ) (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, G.History p.real.total ∅ (realWeights c) L →
    history (request G c p) = schedule L →
    PathWitness hp c L (P (request G c p))

def RaysFor (T : Tests) (R : RayBuilder) (G : Network (Fin n) (Fin m) (Fin d))
    (c : Fin m → ℚ) (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve (addStars T) a).1
    let S := survivors d b
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      ∀ t : ℝ, 0 ≤ t →
        Packs T a b H K L (realWeights c) →
        DistanceTests H K L (realWeights c) S →
        (∑ u ∈ Sᶜ, H.lifetime K L u) ≤ t/(2-A) →
        (let F := edges m (R (a,b))
         2 * G.savedRank F L - price (realWeights c) F ≤ t) →
        (let _ := lexTriples d
         ∑ u ∈ H.picked K L (realWeights c), (H.tripleTrial K L (realWeights c)).score u ≤ t) →
        H.DurationBound K L (realWeights c) t S

theorem path_ray_tasks (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    (hl : PathsFor P G c p hp) (hr : RaysFor T R G c p hp) :
    FinalTasks (firstFrom P) T (lastTwo P R) G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  have hw := hl hn L hh hlog
  have : Nonempty (Fin d) := by
    by_contra he
    apply hn
    rintro U hu ⟨i,_⟩
    exact he ⟨i⟩
  refine ⟨Paired.first_witness hp hw,?_⟩
  intro _ _ _ _ _ k hk
  exact ⟨Paired.pairedTarget G c p hc hp hh hlog hk (Paired.pair_witness hp hh hw),
    hr hn L hh hlog k hk⟩

end Correct

theorem conditional_seven (P : PathBuilder) (T : Tests) (R : RayBuilder)
    (hP : FastPaths P) (ht : FastTests T) (hr : FastRays R) :
    BitTime (seven P T R) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      PathsFor P G c p hp → RaysFor T R G c p hp →
      let F := edges m (seven P T R (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨h,hbound⟩ := conditional_stars (firstFrom P) T (lastTwo P R)
    (firstFrom_time hP) ht (lastTwo_time hP hr)
  exact ⟨h,fun G c p hc hp hl hr => hbound G c p hc hp (path_ray_tasks hc hp hl hr)⟩

end ForestBCR.Poly
