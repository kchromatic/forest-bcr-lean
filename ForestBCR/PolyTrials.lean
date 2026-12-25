import ForestBCR.PolyMain

/-!
# The seven-trial machine and the remaining interface

The input contains the graph, rational costs, both directed capacity arrays
and the share table. Root indices are vertices. Each trial builder receives
this full input and returns only a mask of edges to purchase. The code here
performs projection, modified growth, all six timed completions, ordinary
completion for the last trial, reverse deletion and cost minimization.

This module does not construct the purchase masks. The two missing properties
are exposed as the time bounds on the purchase builders and the inequalities
for their costs and gains.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

abbrev Rows := List (Costs × Costs)
abbrev Request := Source × Rows × List Costs
abbrev rowsEnc := encList (encProd costsEnc costsEnc)
abbrev requestEnc := encProd sourceEnc (encProd rowsEnc (encList costsEnc))

def project (m : ℕ) (rows : Rows) : Costs :=
  (List.range m).map fun i =>
    (rows.map fun r => r.1.getD i 0 + r.2.getD i 0).sum

def history (a : Request) : List Slot :=
  generate a.1.1 (project a.1.2.length a.2.1) a.1.2 []

def timed (a : Request) (s : Mask) : Mask := finish ((a.1.1,s),history a)

def portfolio (P : Fin 6 → Request → Mask) (Q : Request → Mask) (a : Request) : Mask :=
  select a.1.2 (ordinary a.1.1 a.1.2 (Q a)) (fun j => timed a (P j a))

theorem project_time : ComputableInPolyTime (fun z : ℕ × Rows => project z.1 z.2)
    (encProd encUnary rowsEnc) costsEnc := by
  let row := encProd costsEnc costsEnc
  let k := encProd (encProd encUnary rowsEnc) encUnary
  let i := (fst k row).snd'
  let r := snd k row
  have v := rat_add' (listGetDWithInput r.fst' i 0) (listGetDWithInput r.snd' i 0)
  have f := mapWithInput
    (f := fun (x : (ℕ × Rows) × ℕ) (r : Costs × Costs) => r.1.getD x.2 0 + r.2.getD x.2 0)
    (fst (encProd encUnary rowsEnc) encUnary).snd' v
  exact listTabulate (fst _ _) (rat_sum.comp f)

theorem history_time : ComputableInPolyTime history requestEnc (encList slotEnc) := by
  let z := id' (encIn := requestEnc)
  have x := project_time.comp ((length_list' z.fst'.snd').prod z.snd'.fst')
  exact generate_time z.fst'.fst' x z.fst'.snd' (const [])

theorem portfolio_time {P : Fin 6 → Request → Mask} {Q : Request → Mask}
    (hP : ∀ j, ComputableInPolyTime (P j) requestEnc maskEnc)
    (hQ : ComputableInPolyTime Q requestEnc maskEnc) :
    ComputableInPolyTime (portfolio P Q) requestEnc maskEnc := by
  let z := id' (encIn := requestEnc)
  exact select_time (timed := fun j a => timed a (P j a)) z.fst'.snd'
    (ordinary_time z.fst'.fst' z.fst'.snd' hQ)
    (fun j => finish_time.comp ((z.fst'.fst'.prod (hP j)).prod history_time))

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)

structure RatPoint (m d n : ℕ) where
  fwd : Fin n → Fin m → ℚ
  rev : Fin n → Fin m → ℚ
  share : Fin d → Fin n → ℚ

variable (p : RatPoint m d n)

def RatPoint.real : Point (Fin m) (Fin d) (Fin n) :=
  ⟨fun r i => p.fwd r i,fun r i => p.rev r i,fun i r => p.share i r⟩

def RatPoint.total (i : Fin m) : ℚ := ∑ r, (p.fwd r i + p.rev r i)
def RatPoint.rows : Rows := List.ofFn fun r => (List.ofFn (p.fwd r),List.ofFn (p.rev r))
def request : Request := (config G c,p.rows,List.ofFn fun i => List.ofFn (p.share i))

theorem project_eq : project m p.rows = List.ofFn p.total := by
  rw [project,List.map_range_eq_ofFn]
  congr 1
  funext i
  simp only [RatPoint.rows, List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.getD_ofFn,
    RatPoint.total]

theorem total_eq : realWeights p.total = p.real.total := by
  funext i
  simp only [realWeights,RatPoint.total,Point.total,RatPoint.real,Rat.cast_sum,Rat.cast_add]

theorem history_correct (hp : G.Valid id p.real) (hc : ∀ i, 0 ≤ c i) :
    ∃ H, G.History p.real.total ∅ (realWeights c) H ∧ history (request G c p) = schedule H := by
  have h := generate_correct G p.total c [] hc (by rw [total_eq]; exact hp.project _)
  rw [total_eq, edges_nil] at h
  simp only [history,request,config,List.length_ofFn,project_eq]
  exact h

theorem score_price (s : Mask) :
    (score (List.ofFn c) s : ℝ) = price (realWeights c) (edges m s) := by
  simp only [score,List.length_ofFn,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,
    price,edges,sum_filter, List.getD_ofFn]
  apply sum_congr rfl
  intro e _
  rw [apply_ite Rat.cast,Rat.cast_zero]; rfl

variable (P : Fin 6 → Request → Mask) (Q : Request → Mask)

noncomputable def timedBound (L : List (Phase (Fin n) (Fin m))) (s : Mask) :=
  price (realWeights c) (edges m s) + 2 * charged L - 2 * G.savedRank (edges m s) L

noncomputable def residualBound (s : Mask) (y : Fin m → ℝ) :=
  price (realWeights c) (edges m s) + 2 * budget (realWeights c) y

/-- All six timed bounds refer to the same actual history. The seventh
bound holds simultaneously for every residual cover. None of the input
masks need be feasible. -/
theorem portfolio_correct (hp : G.Valid id p.real) (hc : ∀ i, 0 ≤ c i) :
    let a := request G c p
    let F := edges m (portfolio P Q a)
    G.feasible F ∧ G.forest F ∧
    ∃ H, G.History p.real.total ∅ (realWeights c) H ∧ history a = schedule H ∧
      (∀ j, price (realWeights c) F ≤ timedBound G c H (P j a)) ∧
      ∀ y : Fin m → ℝ, (∀ e, 0 ≤ y e) → G.covers (edges m (Q a)) y →
        price (realWeights c) F ≤ residualBound c (Q a) y := by
  let a := request G c p
  let b := ordinary (encode G) (List.ofFn c) (Q a)
  let t (j) := timed a (P j a)
  obtain ⟨H,hh,hlog⟩ := history_correct G c p hp hc
  have ht (j) : G.feasible (edges m (t j)) ∧ G.forest (edges m (t j)) ∧
      price (realWeights c) (edges m (t j)) ≤ timedBound G c H (P j a) := by
    have eq : t j = finish ((encode G,P j a),schedule H) := by
      unfold t timed
      rw [show history a = schedule H from hlog]
      rfl
    rw [eq]
    exact finish_correct hh _
  have hb (y : Fin m → ℝ) (hy : ∀ e, 0 ≤ y e) (hcov : G.covers (edges m (Q a)) y) :
      G.feasible (edges m b) ∧ G.forest (edges m b) ∧
      price (realWeights c) (edges m b) ≤ residualBound c (Q a) y :=
    ordinary_correct (Q a) hc hy hcov (r := 2) (by norm_num) (fun _ _ => by linarith)
  obtain ⟨hw,hl⟩ := champion_spec (List.ofFn c) b (List.ofFn t)
  have lower (v : Mask) (hv : v ∈ b :: List.ofFn t) :
      price (realWeights c) (edges m (portfolio P Q a)) ≤ price (realWeights c) (edges m v) := by
    rw [← score_price,← score_price]
    exact Rat.cast_le.mpr (hl v hv)
  have validF : G.feasible (edges m (portfolio P Q a)) ∧ G.forest (edges m (portfolio P Q a)) := by
    change portfolio P Q a ∈ b :: List.ofFn t at hw
    simp only [List.mem_cons,List.mem_ofFn] at hw
    rcases hw with he | ⟨j,he⟩
    · rw [he]
      obtain ⟨hf,hf',_⟩ := hb _ hp.total_nonneg (hp.project _)
      exact ⟨hf,hf'⟩
    · rw [← he]
      exact ⟨(ht j).1,(ht j).2.1⟩
  refine ⟨validF.1,validF.2,H,hh,hlog,?_,?_⟩
  · intro j
    exact (lower _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))).trans (ht j).2.2
  · intro y hy hcov
    exact (lower _ (List.mem_cons_self ..)).trans (hb y hy hcov).2.2

end Correct
end ForestBCR.Poly
