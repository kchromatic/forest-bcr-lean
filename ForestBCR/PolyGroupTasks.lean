import ForestBCR.PolyGroupTrial
import ForestBCR.FiniteTrials

/-!
# Reduction to spine masks and physical groups

Only two collections of physical data remain as parameters of the
machine. The first is a list of spine masks on each deletion pass.
The second is a list of weighted connected groups on the last pass.
For this second list the input data consist of a root index, a block
number, the two masks of endpoint occurrences, one physical network,
and a mass per group. Neither a weight matrix nor the coefficients of
the conditional expectation are required.

The remaining geometric construction is specified by `Listed`. It links
the lists to restored walks and to groups with certified connection
budgets. The statement below is conditional on such producers. All
other trial computations, including max flows, are internal to the
deterministic binary machine.
-/
namespace ForestBCR.Poly.RayChoice
open Network Finset Pruning
open Deletion Deletion.Spine
open scoped Classical

variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {Q : Catalog} {W : Builder}

def Listed (Q : Catalog) (W : Builder) (G : Network (Fin n) (Fin m) (Fin d))
    (c : Fin m → ℚ) (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    ∀ hlog : history (request G c p) = schedule L,
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve (addStars (tests Q)) a).1
    let S := survivors d b
    let X := index Q m a b
    let w := W (a,b)
    ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
      ∀ hk : ∀ j, H.Primary j (k (H.edges j)),
      ∀ h : Good H k L (realWeights c) S X,
        let hs := Run.sync_mkRun hh hp
        let ho := priority_ordered G c p hh hlog
        ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (e : H.Register k L S J)
          (r : e.Batch hh hs ho hk) (hx : r.Listed X)
          (t : H.Traffic k L (realWeights c) S (r.tokens h hx))
          (C : Type) (_ : Fintype C) (s : H.Sheet k L C) (m₀ : s.Mosaic t.grid)
          (l : Window.Lists H.G H.root H.x) (y : Run.Family.Supplements H) (z : s.Owners l y)
          (axis : Ray.Axis),
          (t.marks hh hs ho hk m₀).fits axis ∧
          ListedWalks (t.walks hh hs ho hk m₀ z) X ∧
          let off := axis.windows ((t.marks hh hs ho hk m₀).loss z)
          let v := r.tokens h hx
          ∃ (l' : Window.Lists H.G H.root H.x) (U : Type) (_ : Fintype U) (F : H.Family U)
            (o : F.Pieces l' k L (realWeights c) S v (off.chosen v.fullLength)),
            o.failures = off.loss (off.optimum v.fullLength) ∧
            ∃ (g : U ≃ Fin w.length) (R : U → Finset (Fin m)),
              Encodes F w g R ∧ (∀ i, H.connects (R i) (F.tree i)) ∧
                (∀ i, price (realWeights c) (R i) ≤ o.bill i)

theorem Listed.provided (hc : ∀ e, 0 ≤ c e) (hp : G.Valid id p.real)
    (h : Listed Q W G c p hp) : Provided Q (build W) G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  intro _ _ _ _ _ k hk hgood
  obtain ⟨J,instJ,hJ,e,r,hx,t,C,hC,s,m₀,l,y,z,axis,ha,hwalk,l',U,hU,F,o,hfail,g,R,
    hw,hconn,hprice⟩ := h hn L hh hlog k hk hgood
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have hc' := clock_of_schedule G c p hp hc hh hlog
  exact ⟨J,instJ,hJ,e,r,hx,t,C,hC,s,m₀,l,y,z,axis,ha,hwalk,l',U,hU,F,o,hfail,
    prepared G c p rfl rfl rfl rfl hw hc' hs hk hconn hprice⟩

def round (Q : Catalog) (W : Builder) := Spine.round Flow.builder Q (build W)

theorem physical_trials (Q : Catalog) (W : Builder) (hQ : Efficient Q) (hW : Fast W) :
    BitTime (round Q W) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      Listed Q W G c p hp →
      let F := edges m (round Q W (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨hu,hv⟩ := finite_trials Q (build W) hQ (build_time hW)
  exact ⟨hu,fun G c p hc hp h => hv G c p hc hp (h.provided hc hp)⟩

end ForestBCR.Poly.RayChoice
