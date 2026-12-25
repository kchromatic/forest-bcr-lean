import ForestBCR.BitCandidates

/-! # The three stability bounds for the polynomial-time trials -/
namespace ForestBCR.Poly
open Network Finset Pruning
open Deletion.Spine RangeTrial
open scoped Classical

variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)

include hc hp in
theorem plan_suffices : Suffices fullPlan G c p hp := by
  have hr := RangeTrial.rays hc hp (covered hc hp)
  have ht := path_ray_tasks hc hp (flow_paths G c p hp) hr
  have hs := tasks_suffice hc hp ht
  have hl := later_suffices hc hp hs
  have h := plans_remain hc hp hl
  exact remaining_suffices hc hp h

noncomputable def maskPrice {m} (c : Fin m → ℚ) (b : Mask) := price (realWeights c) (edges m b)

theorem loc_minimum (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n) :
    let a := request G c p
    (∃ i, timedOutput a i = locOutput a) ∧ (∀ i, maskPrice c (locOutput a) ≤ maskPrice c (timedOutput a i)) := by
  let a := request G c p
  let t := timedOutput a
  obtain ⟨hm,hl⟩ := champion_spec (List.ofFn c) (t 0) (List.ofFn t)
  constructor
  · change locOutput a ∈ t 0 :: List.ofFn t at hm
    simp only [List.mem_cons,List.mem_ofFn] at hm
    exact hm.elim (fun h => ⟨0,h.symm⟩) id
  intro i
  simp only [maskPrice,← score_price]
  exact Rat.cast_le.mpr (hl _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

/-- The nontrivial branch returns the cheaper of these two actual costs. -/
theorem roundForest_minimum (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hne : ¬ G.feasible ∅) :
    let a := request G c p
    maskPrice c (roundForest a) = min (maskPrice c (locOutput a)) (maskPrice c (pairOutput a)) := by
  let a := request G c p
  let t := timedOutput a
  let b := pairOutput a
  let u := roundForest a
  have guard : valid a.1.1 [] ≠ true := by
    change ¬ valid (encode G) [] = true
    rw [valid_correct,edges_nil]; exact hne
  have hu : u = champion (List.ofFn c) b (List.ofFn t) := by
    change execute fullPlan (unpack (request G c p)) = _
    rw [unpack_eq,execute,ite_eq_right guard]; rfl
  obtain ⟨hm,hl⟩ := champion_spec (List.ofFn c) b (List.ofFn t)
  rw [← hu] at hm hl
  have low (v : Mask) (hv : v ∈ b :: List.ofFn t) : maskPrice c u ≤ maskPrice c v := by
    simp only [maskPrice,← score_price]
    exact Rat.cast_le.mpr (hl v hv)
  obtain ⟨⟨j,hj⟩,ht⟩ := loc_minimum G c p
  apply le_antisymm
  · exact le_min (low _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,hj⟩)))
      (low _ (List.mem_cons_self ..))
  change min _ (maskPrice c b) ≤ maskPrice c u
  simp only [List.mem_cons,List.mem_ofFn] at hm
  rcases hm with he|⟨i,hi⟩
  · rw [he];exact min_le_right _ _
  rw [← hi]
  exact (min_le_left _ _).trans (ht i)

include hc hp in
/-- Stability and completion with loc equal to the true minimum price of the
six computed timed completions, and pair the actual isolated-pair forest.
An instance on which the empty forest suffices exits before either trial. -/
theorem trial_stability (hne : ¬ G.feasible ∅) :
    let a := request G c p
    let F := edges m (locOutput a)
    let O := edges m (pairOutput a)
    let loc := price (realWeights c) F
    let pair := price (realWeights c) O
    G.feasible F ∧ G.forest F ∧ G.feasible O ∧ G.forest O ∧
    (∃ i, timedOutput a i = locOutput a) ∧ (∀ i, loc ≤ maskPrice c (timedOutput a i)) ∧
    maskPrice c (roundForest a) = min loc pair ∧
    ∃ L, G.History p.real.total ∅ (realWeights c) L ∧ history a = schedule L ∧
      let s := G.stats id p.real (realWeights c) L
      loc ≤ 2 * charged L ∧ s.Z ≤ 15951 * (2*s.B - loc) ∧
        s.B - s.M ≤ 15953 * (2*s.B - loc) ∧ pair ≤ s.B + 114846 * (2*s.B - loc) := by
  intro a F O loc pair
  have : Nonempty (Fin d) := by
    by_contra he
    apply hne
    rintro U hu ⟨i,_⟩
    exact he ⟨i⟩
  obtain ⟨L,hh,hlog⟩ := history_correct G c p hp hc
  have ht (i) :
      let T := edges m (timedOutput a i)
      G.feasible T ∧ G.forest T ∧ price (realWeights c) T ≤ timedBound G c L (trials fullPlan i a) := by
    have eq : timedOutput a i = finish ((encode G,trials fullPlan i a),schedule L) := by
      unfold timedOutput timed
      rw [show history a = schedule L from hlog]
      rfl
    rw [eq]
    exact finish_correct hh _
  obtain ⟨hm,hl⟩ := loc_minimum G c p
  have hF : G.feasible F ∧ G.forest F := by
    obtain ⟨j,hj⟩ := hm
    change G.feasible (edges m (locOutput a)) ∧ G.forest (edges m (locOutput a))
    rw [← hj]
    exact ⟨(ht j).1,(ht j).2.1⟩
  have hb (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i) (hcov : G.covers (edges m (buy a)) y) :
      G.feasible O ∧ G.forest O ∧ pair ≤ residualBound c (buy a) y :=
    ordinary_correct (buy a) hc hy hcov (r := 2) (by norm_num) (fun _ _ => by linarith)
  obtain ⟨hO,hO',_⟩ := hb _ hp.total_nonneg (hp.project _)

  have ub (i) : loc ≤ timedBound G c L (trials fullPlan i a) := (hl i).trans (ht i).2.2
  have hbound : loc ≤ 2 * charged L := by
    have z := ub 0
    rw [show trials fullPlan 0 a = [] from rfl, timedBound,edges_nil,
      show price (realWeights c) ∅ = 0 by simp [price]] at z
    exact z.trans (by linarith [hh.nonneg_rank ∅])
  have gains (j : Fin 5) :
      2 * G.savedRank (edges m (fullPlan j a)) L - price (realWeights c) (edges m (fullPlan j a)) ≤
        2 * charged L - loc := by
    have z : loc ≤ timedBound G c L (fullPlan j a) := ub j.succ
    unfold timedBound at z
    linarith only [z]
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  obtain ⟨K,hk⟩ := Run.primary_sequence H
  have est := plan_suffices hc hp hne L hh hlog K hk _ (sub_nonneg.mpr hbound) gains
  have hA : ∀ i, G.Shortest (realWeights c) i (paths G c i) := by
    intro i
    obtain ⟨T,ht'⟩ := hp.shortest (realWeights c) i
    exact shortest_correct G c i hc ⟨T,ht'.1⟩
  have hB := buy_eq G c p (H := H) rfl rfl hlog hs
  refine ⟨hF.1,hF.2,hO,hO',hm,hl,roundForest_minimum G c p hne,L,hh,hlog,hbound,?_⟩
  exact Run.costs_stable (H:=H) (F:=F) (O:=O) hA hB hh hs ho hk
    (fun y hy hcov => (hb y hy hcov).2.2) hbound est

end ForestBCR.Poly
