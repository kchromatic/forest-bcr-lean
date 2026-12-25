import ForestBCR.PolyOrdinary

/-!
# Uniform deterministic Forest-BCR rounding theorems

The first machine uses only the graph, demands and rational costs. Its
output competes against *all* feasible real points. The active-terminal
correction yields the manuscript factor for at most 230000 distinct
terminals. The proof of the unrestricted strict factor additionally needs
the purchase rules and their estimates.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

/-- A concrete single uniform machine, independent of the comparator point. -/
def baseline (z : Source) : Mask := ordinary z.1 z.2 []

theorem baseline_time : ComputableInPolyTime baseline sourceEnc maskEnc :=
  ordinary_time (fst dataEnc costsEnc) (snd _ _) (const [])

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  {R : Type} [Fintype R] {root : R → Fin n} {p : Point (Fin m) (Fin d) R}

/-- The output is read at the labelled edges in order. -/
def solves (A : Source → Mask) (p : Point (Fin m) (Fin d) R) (ρ : ℝ) : Prop :=
  let F := edges m (A (config G c))
  G.feasible F ∧ G.forest F ∧ price (realWeights c) F ≤ ρ * budget (realWeights c) p.total

theorem baseline_bound (hc : ∀ i, 0 ≤ c i) (hp : G.Valid root p)
    {r : ℝ} (hr : 0 ≤ r)
    (cap : ∀ T : Finset (Fin m), 2 * ((G.act T).card : ℝ) - 2 ≤ r * (G.act T).card) :
    solves G c baseline p r := by
  have h := ordinary_correct [] hc hp.total_nonneg (hp.project (edges m [])) hr (fun T _ => cap T)
  simpa only [solves,baseline,config,edges_nil,price,sum_empty,zero_add] using h

theorem baseline_terminals (hc : ∀ i, 0 ≤ c i) (hp : G.Valid root p)
    {k : ℝ} (hk : 1 ≤ k) (ht : G.terminals.card ≤ 2 * k) :
    solves G c baseline p (2 - 1 / k) := by
  have hpos : 0 < k := by linarith
  apply baseline_bound G c hc hp
  · rw [sub_nonneg,div_le_iff₀ hpos]
    linarith
  intro T
  have hi := (Nat.cast_le (α := ℝ)).mpr (G.act_terminals T)
  have he := (div_le_iff₀ hpos).mpr (hi.trans ht)
  rw [sub_mul,div_mul_eq_mul_div,one_mul]
  linarith

end Correct

/-- Time and correctness refer to the very same total function. The length
bound quantifies over arbitrary tapes of the specified input types. Only
the correctness clause assumes a feasible point and nonnegative costs. -/
theorem uniform :
    ∃ A : Source → Mask, ComputableInPolyTime A sourceEnc maskEnc ∧
      ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ),
      (∀ i, 0 ≤ c i) →
      ∀ {R : Type} [Fintype R] {root : R → Fin n} {p : Point (Fin m) (Fin d) R},
      G.Valid root p →
      solves G c A p 2 ∧
      (∀ k : ℝ, 1 ≤ k → G.terminals.card ≤ 2 * k → solves G c A p (2 - 1 / k)) ∧
      (G.terminals.card ≤ 230000 → solves G c A p (2 - 1 / 115000)) := by
  refine ⟨baseline,baseline_time,?_⟩
  intro n m d G c hc R inst root p hp
  refine ⟨baseline_bound G c hc hp (by norm_num) (fun _ => by linarith),
    fun _ hk ht => baseline_terminals G c hc hp hk ht,?_⟩
  intro h
  exact baseline_terminals G c hc hp (by norm_num) (by norm_num; exact_mod_cast h)

end ForestBCR.Poly
