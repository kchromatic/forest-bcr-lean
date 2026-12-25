import ForestBCR.StarBound
import ForestBCR.Comparison

/-!
# Exact optima for the complete unit-cost example of Section 1.1

The paper puts capacity 1/2 on a Hamiltonian cycle. Here each ordered pair
of distinct vertices contributes 1/(2(n-1)) to one edge joining the pair.
Contributions to the same edge add, so parallel edges are allowed.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {s : V}

private def pairCapacity (a : V → V → E) (t : ℝ) (e : E) :=
  ∑ v, ∑ w ∈ univ.erase v, if a v w = e then t else 0

private lemma pair_sum (a : V → V → E) (t : ℝ) (f : E → ℝ) :
    budget f (pairCapacity a t) = ∑ v, ∑ w ∈ univ.erase v, f (a v w) * t := by
  simp only [budget, pairCapacity, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp

-- A cut with shores of sizes k and l separates exactly 2kl ordered pairs.
private lemma split_sum (U : Finset V) (t : ℝ) :
    (∑ v, ∑ w ∈ univ.erase v, if splits U v w then t else 0) =
      2 * U.card * (Uᶜ.card : ℝ) * t := by
  have entry (v : V) :
      (∑ w ∈ univ.erase v, if splits U v w then t else 0) =
        if v ∈ U then (Uᶜ.card : ℝ) * t else (U.card : ℝ) * t := by
    rw [show (∑ w ∈ univ.erase v, if splits U v w then t else 0) =
      ∑ w, if splits U v w then t else 0 by simp [splits]]
    by_cases hv : v ∈ U
    · simp only [splits, hv, true_iff, ↓reduceIte, ← mem_compl]
      rw [sum_ite_mem]
      simp
    · simp only [splits, hv, false_iff, not_not, ↓reduceIte]
      rw [sum_ite_mem]
      simp
  simp_rw [entry]
  rw [sum_ite, show univ.filter (· ∈ U) = U by ext; simp,
    show univ.filter (· ∉ U) = Uᶜ by ext; simp]
  simp only [sum_const, nsmul_eq_mul]
  ring

private lemma pair_upper (hn : 3 ≤ Fintype.card V) (a : V → V → E)
    (ha : ∀ v w, v ≠ w →
      (G.left (a v w) = v ∧ G.right (a v w) = w) ∨
      (G.left (a v w) = w ∧ G.right (a v w) = v)) :
    ∃ u, G.Undirected u ∧ budget (fun _ => 1) u = (Fintype.card V : ℝ) / 2 := by
  let t : ℝ := 1 / (2 * ((Fintype.card V : ℝ) - 1))
  have hn' : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hp : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2 * ((Fintype.card V : ℝ) - 1) * t = 1 := by
    unfold t
    exact mul_one_div_cancel (by positivity)
  refine ⟨pairCapacity a t, ⟨fun e => ?_, ?_⟩, ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp [ht.le]
  · rintro U _ ⟨i,hi⟩
    have hU : U.Nonempty := by
      by_contra he
      simp [splits, not_nonempty_iff_eq_empty.mp he] at hi
    have hC : Uᶜ.Nonempty := by
      by_contra he
      simp [splits, (compl_eq_empty_iff U).mp (not_nonempty_iff_eq_empty.mp he)] at hi
    have h1 : 1 ≤ (U.card : ℝ) := by exact_mod_cast hU.card_pos
    have h2 : 1 ≤ (Uᶜ.card : ℝ) := by exact_mod_cast hC.card_pos
    have hsum : (U.card : ℝ) + Uᶜ.card = Fintype.card V := by exact_mod_cast card_add_card_compl U
    have hprod : (Fintype.card V : ℝ) - 1 ≤ (U.card : ℝ) * Uᶜ.card := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    calc
      1 = 2 * ((Fintype.card V : ℝ) - 1) * t := ht'.symm
      _ ≤ 2 * U.card * (Uᶜ.card : ℝ) * t := by
        rw [mul_assoc (2 : ℝ) (U.card : ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) ht.le
      _ = budget (fun e => if G.crosses U e then 1 else 0) (pairCapacity a t) := by
        rw [← split_sum, pair_sum]
        refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => ?_
        have hc : G.crosses U (a v w) ↔ splits U v w := by
          rcases ha v w (Ne.symm (mem_erase.mp hw).1) with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;>
            simp [crosses,hl,hr,splits,iff_comm]
        simp [hc,ite_mul]
      _ = G.load (pairCapacity a t) U := by simp [budget,load,ite_mul]
  · rw [pair_sum]
    simp only [one_mul, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      nsmul_eq_mul, Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one]
    linear_combination (Fintype.card V : ℝ) / 2 * ht'

-- Sum the singleton cuts. Every edge belongs to at most two of them.
private lemma singleton_lower [Nontrivial V] {u : E → ℝ} (hu : G.Undirected u)
    (hd : ∀ v, v ≠ s → ∃ d, G.meet {s} d ∧ G.meet {v} d) :
    (Fintype.card V : ℝ) / 2 ≤ budget (fun _ => 1) u := by
  have sep (v : V) : G.separates {v} := by
    obtain ⟨d,w,hw,hv,hw'⟩ : ∃ d w, w ≠ v ∧ G.meet {v} d ∧ G.meet {w} d := by
      by_cases h : v = s
      · subst v
        obtain ⟨w, hw⟩ := exists_ne s
        obtain ⟨d,h₁,h₂⟩ := hd w hw
        exact ⟨d,w,hw,h₁,h₂⟩
      · obtain ⟨d,h₁,h₂⟩ := hd v h
        exact ⟨d,s,Ne.symm h,h₂,h₁⟩
    refine ⟨d, ?_⟩
    simp only [meet, splits, mem_singleton] at hv hw' ⊢
    grind
  have twice (e : E) : (∑ v, if G.crosses {v} e then u e else 0) ≤ u e + u e := by
    calc
      _ ≤ ∑ v, ((if G.left e = v then u e else 0) + (if G.right e = v then u e else 0)) := by
        refine sum_le_sum fun v _ => ?_
        by_cases hl : G.left e = v <;> by_cases hr : G.right e = v <;>
          simp [crosses, splits, hl, hr, hu.1 e]
      _ = _ := by rw [sum_add_distrib]; simp
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v, G.load u {v} := sum_le_sum fun v _ => hu.2 _ (by simp [closed]) (sep v)
    _ ≤ ∑ e, (u e + u e) := by unfold load; rw [sum_comm]; exact sum_le_sum fun e _ => twice e
    _ = _ := by simp [budget, sum_add_distrib, mul_two]

/-- Exact optimum values for the spanning star on a complete unit-cost graph.
Additional demands and parallel edges are allowed. -/
theorem star_example [Fintype D] (hn : 3 ≤ Fintype.card V) (a : V → V → E)
    (ha : ∀ v w, v ≠ w →
      (G.left (a v w) = v ∧ G.right (a v w) = w) ∨
      (G.left (a v w) = w ∧ G.right (a v w) = v))
    (hd : ∀ v, v ≠ s → ∃ d, G.meet {s} d ∧ G.meet {v} d) :
    let c : E → ℝ := fun _ => 1
    let n : ℝ := Fintype.card V
    ∃ (u : E → ℝ) (x : Point E D V) (F : Finset E),
      G.Undirected u ∧ (∀ v, G.Undirected v → budget c u ≤ budget c v) ∧
      G.Valid id x ∧ (∀ y, G.Valid id y → budget c x.total ≤ budget c y.total) ∧
      G.feasible F ∧ G.forest F ∧ (∀ T, G.feasible T → price c F ≤ price c T) ∧
      budget c u = n / 2 ∧ budget c x.total = n - 1 ∧ price c F = n - 1 := by
  intro c n
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let T := (univ.erase s).image (a s)
  have hT : G.feasible T := by
    rintro U hU ⟨i,hi⟩
    have same (v) : s ∈ U ↔ v ∈ U := by
      by_cases h : v = s
      · rw [h]
      have he := hU (a s v) (mem_image_of_mem _ (mem_erase.mpr ⟨h, mem_univ _⟩))
      rcases ha s v (Ne.symm h) with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · simpa only [hl,hr] using he
      · simpa only [hl,hr] using he.symm
    exact hi ((same _).symm.trans (same _))
  have hcost : price c T ≤ n - 1 := by
    have hcard : T.card ≤ Fintype.card V - 1 :=
      card_image_le.trans_eq (by rw [card_erase_of_mem (mem_univ s),card_univ])
    simpa [price,c,n,Nat.cast_sub (show 1 ≤ Fintype.card V by omega)] using
      (Nat.cast_le (α := ℝ)).mpr hcard
  obtain ⟨u,x,F,hu,hmin,hx,hopt,hF,hg,hbest,_,hle⟩ :=
    compare_optima (hT.mono (subset_univ _)) (c := c) (fun _ => zero_le_one)
  obtain ⟨z,hz,hval⟩ := pair_upper hn a ha
  have hb := hx.spanning_star_bound hd
  have hf := (hbest T hT).trans hcost
  exact ⟨u,x,F,hu,hmin,hx,hopt,hF,hg,hbest,
    le_antisymm ((hmin z hz).trans_eq hval) (singleton_lower hu hd),
    le_antisymm (hle.trans hf) hb, le_antisymm hf (hb.trans hle)⟩

end ForestBCR.Network
