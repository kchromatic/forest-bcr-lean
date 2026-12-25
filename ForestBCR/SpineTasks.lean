import ForestBCR.SpineWitness

/-!
# Reduction to three finite data producers

The machine needs two path lists, a catalog of spine masks on each
deletion pass and a group table at the last pass. All comparisons,
branch purchases, choices, rank gains and residual completions are
implemented by the machine. The remaining producer hypotheses describe
the data, without any conclusion about approximation or gain.
-/
namespace ForestBCR.Poly.Deletion.Spine
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params
open scoped Classical

section Correct
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {Q : Catalog} {W : GroupTrial.Builder}

def index (Q : Catalog) (m : ℕ) (a : Request) (s : Slot) :=
  (Q (a,s)).toFinset.image (edges m)

theorem index_good (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    {L : List (Phase (Fin n) (Fin m))} (hh : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) (s : Slot) :
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      Packs (tests Q) a s H K L (realWeights c) →
      Good H K L (realWeights c) (survivors d s) (index Q m a s) := by
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have hw := clock_of_schedule G c p hp hc hh hlog
  intro _ _ _ k hk hpack B hB
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  exact certifies G c p (H:=H) (Q:=Q) (List.mem_toFinset.mp hb) rfl hc hw hs hk hpack

def Provided (Q : Catalog) (W : GroupTrial.Builder) (G : Network (Fin n) (Fin m) (Fin d))
    (c : Fin m → ℚ) (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    ∀ hlog : history (request G c p) = schedule L,
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve (addStars (tests Q)) a).1
    let S := survivors d b
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      ∀ hk : ∀ j, H.Primary j (K (H.edges j)),
      ∀ h : Good H K L (realWeights c) S (index Q m a b),
        Witness (H:=H) hh (Run.sync_mkRun hh hp) (priority_ordered G c p hh hlog)
          hk (index Q m a b) S h (W (a,b))

theorem rays (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) (h : Provided Q W G c p hp) :
    RaysFor (tests Q) (GroupTrial.trial W) G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let _ := lexTriples d
  let H := Run.mkRun hh hp
  let b := (solve (addStars (tests Q)) a).1
  let S := survivors d b
  intro _ _ _ _ _ k hk t _ hpack hd hdel hq ht
  have hg := index_good (Q:=Q) hc hp hh hlog b k hk hpack
  have hw := h hn L hh hlog k hk hg
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  have he : a.1.2.length = m := by simp [a,request,config]
  have hq' : GroupTrial.trial W (a,b) = GroupTrial.purchase m (W (a,b)) := by
    simp [GroupTrial.trial,he]
  refine duration (H:=H) hh hs ho hk hg hw hd ?_ ?_ ht
  · refine le_trans ?_ hdel
    exact le_of_eq (sum_congr (by ext; simp only [mem_compl]) (fun _ _ => rfl))
  rw [← hq']
  exact hq

end Correct

def round (P : PathBuilder) (Q : Catalog) (W : GroupTrial.Builder) :=
  seven P (tests Q) (GroupTrial.trial W)

theorem conditional (P : PathBuilder) (Q : Catalog) (W : GroupTrial.Builder)
    (hP : FastPaths P) (hQ : Efficient Q) (hW : GroupTrial.Fast W) :
    BitTime (round P Q W) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      PathsFor P G c p hp → Provided Q W G c p hp →
      let F := edges m (round P Q W (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨h,hbound⟩ := conditional_seven P (tests Q) (GroupTrial.trial W) hP
    (tests_time hQ) (GroupTrial.trial_time hW)
  exact ⟨h,fun G c p hc hp hl hr => hbound G c p hc hp hl (rays hc hp hr)⟩

end ForestBCR.Poly.Deletion.Spine

