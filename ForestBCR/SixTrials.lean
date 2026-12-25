import ForestBCR.FlowWitness
import ForestBCR.PolyAdaptiveSix

/-!
# The polynomial-time bound without the two remaining ray procedures

The oriented path lists, center trials, triple trial, distance-based
deletions, timed completion and isolated-pair rounding are computed from
the original rational input. In particular neither list is an input.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning
open Deletion (Tests FastTests)

def six (a : Request) := sixway (a,Flow.builder (unpack a))

lemma table_input_time {I X : Type} {i j : I ↪ List Bool} {w : X ↪ List Bool}
    (f : I → X) (h : ComputableInPolyTime f j w) (g : I → I) (ht : ComputableInPolyTime g i j)
    (b : I × X → Mask) (hb : ComputableInPolyTime b (encProd i w) maskEnc) :
    BitTime (fun a => b (a,f (g a))) i :=
  bit_time (hb.comp (id'.prod (h.comp ht)))

theorem six_time : BitTime six binaryRequest :=
  table_input_time Flow.builder Flow.builder_time unpack unpack_time sixway sixway_time

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n)

theorem flow_paths (hp : G.Valid id p.real) : PathsFor Flow.builder G c p hp :=
  fun _ _ hh hlog => Flow.paths G c p hp hh hlog

theorem six_estimate [Nonempty (Fin d)] (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let a := request G c p
    let F := edges m (six a)
    let U := price (realWeights c) F
    let B := budget (realWeights c) p.real.total
    G.feasible F ∧ G.forest F ∧ U ≤ 2*B ∧
    ∃ L, G.History p.real.total ∅ (realWeights c) L ∧ history a = schedule L ∧
      let Z := (G.stats id p.real (realWeights c) L).Z
      U ≤ 2*B - max 0 (B - 20/3 * Z) / 30173 ∧
      (Z ≤ 11*B/100 → U ≤ (2 - 1/115000) * B) := by
  dsimp only [six]
  rw [unpack_eq]
  obtain ⟨hf,hforest,hb,L,hh,hlog,hr⟩ :=
    adaptive_six G c p (Flow.builder (request G c p)) hc hp
  let _ := priorityOrder (request G c p) d
  let H := Run.mkRun hh hp
  obtain ⟨k,hk⟩ := Run.primary_sequence H
  obtain ⟨_,hs,hs'⟩ := hr k hk (Flow.paths G c p hp hh hlog)
  exact ⟨hf,hforest,hb,L,hh,hlog,hs,fun h => hs' (.inr h)⟩

/-- Only the generation of the remaining tests and the ray purchase are
parameters here. The exact guarantee they must satisfy is RaysFor. -/
theorem conditional_rays (T : Tests) (R : RayBuilder) (ht : FastTests T) (hr : FastRays R) :
    BitTime (seven Flow.builder T R) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      RaysFor T R G c p hp →
      let F := edges m (seven Flow.builder T R (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨hu,hv⟩ := conditional_seven Flow.builder T R Flow.builder_time ht hr
  exact ⟨hu,fun G c p hc hp => hv G c p hc hp (flow_paths G c p hp)⟩

end ForestBCR.Poly
