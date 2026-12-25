import ForestBCR.PolyIsolated

/-!
# Reduction to five purchase builders on the deterministic bit model

The machine has no analytical oracles. It computes a growth history from
the supplied point, completes the six timed purchases (the empty mask and
five more), independently identifies and buys the isolated-pair paths,
completes them, and selects by actual cost.

This reduction has five purchase builder parameters. It requires the four
estimates for those purchases on the common computed history. BitStability
supplies them for the plan in GeneralBit.

The timing model is Cslib's deterministic multitape model. The input and
output alphabets are Boolean. All labels, vertex counts, list framing,
rational signs, numerator bits and denominator bits are charged as part
of the encodings. Time and space are bounded on all encoded values,
including malformed graph data. The guarantee is for a supplied rational
feasible point. The algorithm does not optimize the LP.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning

abbrev Plan := Fin 5 → Request → Mask

def trials (P : Plan) : Fin 6 → Request → Mask :=
  Fin.cases (fun _ => []) P

def execute (P : Plan) (a : Request) : Mask :=
  if valid a.1.1 [] then [] else portfolio (trials P) buy a

theorem execute_time {P : Plan} (ht : ∀ j, ComputableInPolyTime (P j) requestEnc maskEnc) :
    ComputableInPolyTime (execute P) requestEnc maskEnc := by
  let z := id' (encIn := requestEnc)
  have h : ∀ j, ComputableInPolyTime (trials P j) requestEnc maskEnc := by
    intro j
    cases j using Fin.cases with
    | zero => exact const []
    | succ i => exact ht i
  exact (valid_time.comp (z.fst'.fst'.prod (const []))).ite (const []) (portfolio_time h buy_time)

section Correct
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {P : Plan}

def Suffices (P : Plan) (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hh hp
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j, let S := edges m (P j (request G c p))
              2 * G.savedRank S L - price (realWeights c) S ≤ t) →
        FourEstimates (G.stats id p.real (realWeights c) L) (H.thirdTotal L)
          (H.widthTotal K L) (H.exteriorTotal K L) t

theorem execute_correct (hc : ∀ e, 0 ≤ c e) (hp : G.Valid id p.real)
    (hP : Suffices P G c p hp) :
    let F := edges m (execute P (request G c p))
    G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/114847) * budget (realWeights c) p.real.total := by
  have hguard : valid (request G c p).1.1 [] = true ↔ G.feasible ∅ := by
    change valid (encode G) [] = true ↔ _
    rw [valid_correct,edges_nil]
  unfold execute
  split
  · rename_i h
    rw [edges_nil]
    have hn := hp.budget_nonneg (c := realWeights c) (fun e => Rat.cast_nonneg.mpr (hc e))
    exact ⟨hguard.mp h,fun _ h => False.elim (notMem_empty _ h),by
      simpa [price] using mul_nonneg (show (0:ℝ) ≤ 2-1/114847 by norm_num) hn⟩
  · rename_i h
    have hn := mt hguard.mpr h
    have : Nonempty (Fin d) := by
      by_contra he
      apply hn
      rintro U hu ⟨i,_⟩
      exact he ⟨i⟩
    obtain ⟨hf,hforest,L,hh,hlog,ht,hres⟩ := portfolio_correct G c p (trials P) buy hp hc
    let a := request G c p
    let F := edges m (portfolio (trials P) buy a)
    have hbound : price (realWeights c) F ≤ 2 * charged L := by
      have z := ht 0
      rw [show trials P 0 (request G c p) = [] from rfl, timedBound,edges_nil,
        show price (realWeights c) ∅ = 0 by simp [price]] at z
      exact z.trans (by linarith [hh.nonneg_rank ∅])
    have gains (j : Fin 5) :
        2 * G.savedRank (edges m (P j a)) L - price (realWeights c) (edges m (P j a)) ≤
          2 * charged L - price (realWeights c) F := by
      have z : price (realWeights c) F ≤ timedBound G c L (P j a) := ht j.succ
      unfold timedBound at z
      linarith only [z]
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    have hs : H.Sync L := Run.sync_mkRun hh hp
    have ho := priority_ordered G c p hh hlog
    obtain ⟨K,hk⟩ := Run.primary_sequence H
    have est := hP hn L hh hlog K hk _ (sub_nonneg.mpr hbound) gains
    have hA : ∀ i, G.Shortest (realWeights c) i (paths G c i) := by
      intro i
      obtain ⟨T,ht'⟩ := hp.shortest (realWeights c) i
      exact shortest_correct G c i hc ⟨T,ht'.1⟩
    have hB := buy_eq G c p (H := H) rfl rfl hlog hs
    refine ⟨hf,hforest,?_⟩
    exact Run.output_bound (H := H) (F := F) hA hB hh hs ho hk hres hbound est

end Correct

/-- All premises for the remaining construction are explicit. The conclusion
uses the same single deterministic machine for every input size. -/
theorem conditional_uniform (P : Plan)
    (ht : ∀ j, ComputableInPolyTime (P j) requestEnc maskEnc)
    (build : ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
       (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real, Suffices P G c p hp) :
    ∃ A : Request → Mask,
      (∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
        ComputableInTimeAndSpaceOfLength A requestEnc maskEnc t s) ∧
      ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
        (p : RatPoint m d n), (∀ e, 0 ≤ c e) → G.Valid id p.real →
        let F := edges m (A (request G c p))
        G.feasible F ∧ G.forest F ∧
        price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  refine ⟨execute P,(execute_time ht).exists_bounds,?_⟩
  intro n m d G c p hc hp
  obtain ⟨hf,hg,hb⟩ := execute_correct hc hp (build G c p hc hp)
  have hn := hp.budget_nonneg (c := realWeights c) (fun e => Rat.cast_nonneg.mpr (hc e))
  exact ⟨hf,hg,hb.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)⟩

end ForestBCR.Poly
