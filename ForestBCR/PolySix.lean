import ForestBCR.PolyExterior

/-!
# Machine interface after discharging the distance tests

The explicit remaining tasks are the following.

* Generate a first-center menu from the directed capacity tables.
* Supply a polynomial-time paired-center purchase meeting the expected
  paired score for some valid oriented lists.
* Generate the other deletion tests and the final ray-group purchase.
  Establish the ray-duration estimate using the measured greedy-triple
  scores, the last-pass packing tests and the distance bound.

In particular, none of the assumptions asks for a maximizing simultaneous
flow, an exterior inequality, or a test of every connected network. The
time and space in the conclusion are measured in the full binary encoding
of the graph, costs and feasible LP point. A separate LP optimization
algorithm would be needed to start from the graph and costs alone.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params
open Deletion (Tests FastTests Packs solve survivors addStars DistanceTests)
open scoped Classical

section Correct
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {P : Request → Menu} {T : Tests} {R : Later}

def PairedTarget [LinearOrder (Fin d)] (H : Run (Fin n) (Fin m) (Fin d) (Fin n))
    (K : Finset (Fin m) → Finset (Fin n) → Fin d) (L : List (Phase (Fin n) (Fin m)))
    (c : Fin m → ℝ) (F : Finset (Fin m)) :=
  ∃ u : Window.Lists H.G H.root H.x, (∀ a ∈ L, u.outside a.prior) ∧
    @CenterTrials.Trial.predicted _ _ _ _ _ (LinearOrder.toDecidableEq) _
      ((Ext.original (H:=H) u).trial K L c) ≤
      2 * H.G.savedRank F L - price c F

def FinalTasks (P : Request → Menu) (T : Tests) (R : Later)
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    MenuWitness hp c L (P (request G c p)) ∧
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve (addStars T) a).1
    let S := survivors d b
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      PairedTarget H K L (realWeights c) (edges m (R 0 (a,b))) ∧
      ∀ t : ℝ, 0 ≤ t →
        Packs T a b H K L (realWeights c) →
        DistanceTests H K L (realWeights c) S →
        (∑ u ∈ Sᶜ, H.lifetime K L u) ≤ t/(2-A) →
        (let F := edges m (R 1 (a,b))
         2 * G.savedRank F L - price (realWeights c) F ≤ t) →
        (let _ := lexTriples d
         ∑ u ∈ H.picked K L (realWeights c), (H.tripleTrial K L (realWeights c)).score u ≤ t) →
        H.DurationBound K L (realWeights c) t S

theorem tasks_suffice (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    (hb : FinalTasks P T R G c p hp) :
    LaterObligations P (addStars T) R G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  let b := (solve (addStars T) a).1
  let S := survivors d b
  obtain ⟨hz,he⟩ := hb hn L hh hlog
  refine ⟨hz,?_⟩
  intro _ _ _ _ _ k hk t ht hpack hl hq hscores
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  have hw := clock_of_schedule G c p hp hc hh hlog
  have hd : DistanceTests H k L (realWeights c) S :=
    Deletion.stars_shortfall G c p (H:=H) rfl rfl hc hw hs hk hpack
  have hpack' : Packs T a b H k L (realWeights c) := by
    rintro I hi N ⟨r,hr,hI,hN⟩
    exact hpack I hi N ⟨r,List.mem_append_right _ hr,hI,hN⟩
  obtain ⟨⟨u,hu,hpred⟩,hdur⟩ := he k hk
  refine ⟨?_,hdur t ht hpack' hd hl (hq 1) hscores⟩
  choose x w hx using Run.common_max hs ho hk
  have hl' : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t/(2-A) := hl
  refine Deletion.exterior_of_prediction u hx hh hs ho hk hd (hpred.trans (hq 0)) ?_ hu
  refine le_trans ?_ hl'
  exact le_of_eq (sum_congr (by ext; simp only [mem_compl]) (fun _ _ => rfl))

end Correct

theorem conditional_stars (P : Request → Menu) (T : Tests) (R : Later)
    (hP : ComputableInPolyTime P requestEnc menuDataEnc)
    (ht : FastTests T) (hr : FastLater R) :
    BitTime (roundWith P (lastThree (addStars T) R)) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      FinalTasks P T R G c p hp →
      let F := edges m (roundWith P (lastThree (addStars T) R) (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨h,hbound⟩ := conditional_five P (addStars T) R hP (Deletion.addStars_time ht) hr
  exact ⟨h,fun G c p hc hp hb => hbound G c p hc hp (tasks_suffice hc hp hb)⟩

end ForestBCR.Poly
