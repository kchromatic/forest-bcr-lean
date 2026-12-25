import ForestBCR.RootPorts
/-!
# Comparing physical bids with match values

Only paths of minimum cost in the support of a list are used for comparison.
This replaces extending a partial matching to an exact coupling.
-/
noncomputable section
namespace ForestBCR.Window.Lists
open Finset Network Routing Pruning.Run
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {root : R → V} {x : Point E D R} {L : List (Phase V E)}
    {c : E → ℝ} {P : Finset E}

def cost (c : E → ℝ) (u : AP E → ℝ) := ∑ T, price (arcCost c) T * u T

omit [Fintype V] [Fintype D] [LinearOrder D] in
theorem minimum {u : AP E → ℝ} {m : ℝ} (hu : ∑ T, u T = m)
    (hm : m ≠ 0) (hn : ∀ T, 0 ≤ u T) (c : E → ℝ) :
    ∃ T, u T ≠ 0 ∧ price (arcCost c) T * m ≤ cost c u := by
  let S := univ.filter fun T => u T ≠ 0
  have hh : S.Nonempty := by
    by_contra he
    apply hm
    rw [← hu]
    exact sum_eq_zero fun T hT => by
      by_contra h;exact he ⟨T,mem_filter.mpr ⟨hT,h⟩⟩
  obtain ⟨T,hT,h⟩ := S.exists_min_image (price (arcCost c)) hh
  refine ⟨T,(mem_filter.mp hT).2,?_⟩
  rw [← hu,mul_sum]
  apply sum_le_sum
  intro Q hQ
  by_cases he : u Q = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (h Q (mem_filter.mpr ⟨hQ,he⟩)) (hn Q)

variable (d : Lists G root x)
def expense (c : E → ℝ) (L : List (Phase V E)) (r : R) (i : D) :=
  cost c (d.u r i) + cost c (d.w r i) - rootCredit G L i (root r) * increment (share x r) i

def fixed (c : E → ℝ) (L : List (Phase V E)) (r : R) (i : D) :=
  ∑ A, d.u r i A * (bid G c L i (A.image und) - price c (A.image und))

def stake (r : R) (i : D) (P : Finset E) (j : D) (A : AP E) :=
  ∑ B, d.matched r P i B j A

def other (c : E → ℝ) (L : List (Phase V E)) (r : R) (i : D) (P : Finset E) :=
  ∑ j ∈ univ.erase i, ∑ A, d.stake r i P j A * bid G c L i (A.image und)

theorem stake_nn (r i P j A) : 0 ≤ d.stake r i P j A :=
  sum_nonneg fun _ _ => d.positive ..

theorem stake_cap (r i P j A) : d.stake r i P j A ≤ d.u r j A :=
  (single_le_sum (f:=fun k => d.stake r k P j A) (fun _ _ => d.stake_nn ..)
    (mem_univ i)).trans (d.col r P j A)

theorem stake_total (r i P) :
    ∑ j ∈ univ.erase i, ∑ A, d.stake r i P j A ≤ increment (share x r) i := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun j _ _ => sum_nonneg fun A _ => d.stake_nn ..))
  unfold stake
  simp_rw [sum_comm (f:=fun A B => d.matched r P i B _ A)]
  rw [sum_comm,← (d.hw r).amount i]
  exact sum_le_sum fun B _ => d.row ..

theorem other_nn (c L r i P) : 0 ≤ d.other c L r i P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (d.stake_nn ..) (bid_nn ..)

theorem compare (r i P) (z : ℝ) (debt : AP E → ℝ) (own : AP E → ℝ)
    (hd : ∀ B, d.w r i B ≠ 0 → 0 ≤ debt B)
    (ho : ∀ A, d.u r i A ≠ 0 → 0 ≤ own A)
    (ht : ∀ B j A, d.matched r P i B j A ≠ 0 →
      z ≤ debt B + (if i = j then own A else bid G c L i (A.image und))) :
    z * (∑ B, ∑ j, ∑ A, d.matched r P i B j A) ≤
      (∑ B, debt B * d.w r i B) + (∑ A, d.u r i A * own A) + d.other c L r i P := by
  let f (j : D) (A : AP E) := if i = j then own A else bid G c L i (A.image und)
  have he (B) :
      z * (∑ j, ∑ A, d.matched r P i B j A) ≤ debt B * d.w r i B +
        ∑ j, ∑ A, d.matched r P i B j A * f j A := by
    have hh : debt B * (∑ j, ∑ A, d.matched r P i B j A) ≤ debt B * d.w r i B := by
      by_cases hw : d.w r i B = 0
      · have hz := le_antisymm ((d.row r P i B).trans hw.le)
          (sum_nonneg fun j _ => sum_nonneg fun A _ => d.positive ..)
        rw [hw,hz]
      exact mul_le_mul_of_nonneg_left (d.row ..) (hd B hw)
    apply le_trans _ (add_le_add hh le_rfl)
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro A _
    by_cases h : d.matched r P i B j A = 0
    · simp [h]
    have h' : z ≤ debt B + f j A := ht B j A h
    linarith only [mul_le_mul_of_nonneg_right h' (d.positive r P i B j A)]
  rw [mul_sum,add_assoc]
  apply le_trans (sum_le_sum (fun B _ => he B))
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  rw [sum_comm]
  simp_rw [sum_comm (f:=fun B A => d.matched r P i B _ A * f _ A),← sum_mul]
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply add_le_add
  · apply sum_le_sum
    intro A _
    simp only [f,↓reduceIte]
    by_cases h : d.u r i A = 0
    · have hh := le_antisymm ((d.stake_cap r i P i A).trans h.le) (d.stake_nn ..)
      change d.stake r i P i A * _ ≤ _
      rw [h,hh]
    exact mul_le_mul_of_nonneg_right (d.stake_cap ..) (ho A h)
  · apply sum_le_sum
    intro j hj
    have h := (mem_erase.mp hj).1.symm
    exact le_of_eq (by simp only [stake,f,h,↓reduceIte])


structure Comparison (c : E → ℝ) (L : List (Phase V E)) (r : R) (i : D) where
  debt : AP E → ℝ
  self : AP E → ℝ
  nn : ∀ B, d.w r i B ≠ 0 → 0 ≤ debt B
  pos : ∀ A, d.u r i A ≠ 0 → 0 ≤ self A
  costB : (∑ B, debt B * d.w r i B) ≤ d.expense c L r i
  costA : (∑ A, d.u r i A * self A) ≤ d.fixed c L r i + d.expense c L r i
  compare : ∀ P B j A, d.matched r P i B j A ≠ 0 →
    ∀ z, (∀ v ∉ G.part P (root r), z ≤ G.phi L (root r) v) →
      z ≤ debt B + (if i = j then self A else bid G c L i (A.image und))

theorem coupons {x' : E → ℝ} (hist : G.History x' P c L) (r i) :
    Nonempty (d.Comparison c L r i) := by
  let m := increment (share x r) i
  have hm₁ : ∑ A, d.u r i A = m := (d.hu r).amount i
  have hm₂ : ∑ B, d.w r i B = m := (d.hw r).amount i
  by_cases hm : m = 0
  · have hu (A) : d.u r i A = 0 := le_antisymm
      ((single_le_sum (f:=d.u r i) (fun _ _ => (d.hu r).nn ..) (mem_univ A)).trans (hm₁.trans hm).le)
      ((d.hu r).nn ..)
    have hw (B) : d.w r i B = 0 := le_antisymm
      ((single_le_sum (f:=d.w r i) (fun _ _ => (d.hw r).nn ..) (mem_univ B)).trans (hm₂.trans hm).le)
      ((d.hw r).nn ..)
    unfold m at hm
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ _ => le_rfl,fun _ _ => le_rfl,
      by simp [expense,cost,hm,hu,hw],by simp [expense,cost,fixed,hm,hu,hw],
      fun _ B _ _ hh => ((d.uses hh).1 (hw B)).elim⟩⟩
  obtain ⟨A₀,hA,hca⟩ := minimum hm₁ hm ((d.hu r).nn i) c
  obtain ⟨B₀,hB,hcb⟩ := minimum hm₂ hm ((d.hw r).nn i) c
  let a := price (arcCost c) A₀
  let b := price (arcCost c) B₀
  let v := rootCredit G L i (root r)
  have ha := (d.hu r).support i A₀ hA
  have hb := (d.hw r).support i B₀ hB
  have hh : v ≤ a + b := (d.ends r i).credit hist _ |>.trans
    (add_le_add (ha.lower hist) (hb.lower hist))
  refine ⟨⟨fun B => price (arcCost c) B + (a - v),
    fun A => bid G c L i (A.image und) + (b - v),?_,?_,?_,?_,?_⟩⟩
  · intro B h
    have hu : v ≤ a + price (arcCost c) B := ((d.ends r i).credit hist _).trans
      (add_le_add (ha.lower hist) (((d.hw r).support _ _ h).lower hist))
    linarith
  · intro A h
    have hu : v - b ≤ bid G c L i (A.image und) :=
      (d.ends r i).full hist ((d.hu r).support _ _ h) hb
    linarith
  · simp only [add_mul,sum_add_distrib,← mul_sum,hm₂]
    change cost c (d.w r i) + (a-v)*m ≤ cost c (d.u r i) + cost c (d.w r i) - v*m
    change a*m ≤ _ at hca
    linarith
  · have hn : ∑ A, d.u r i A * price c (A.image und) ≤ cost c (d.u r i) :=
      sum_le_sum fun A _ => (mul_le_mul_of_nonneg_left (arc_price hist.cost_nonneg A)
        ((d.hu r).nn ..)).trans (mul_comm _ _).le
    change b*m ≤ _ at hcb
    unfold fixed expense
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hm₁]
    unfold v m at *
    linarith
  · intro Q B j A hm' z hz
    obtain ⟨h₁,h₂,e,he,hf,hout⟩ := d.uses hm'
    have h₃ := (d.ends r i).shared hist ha ((d.hw r).support _ _ h₁)
      ((d.hu r).support _ _ h₂) he hf
    have hl := hz _ hout
    change v + _ - _ ≤ _ + (if _ then 0 else a) at h₃
    by_cases hj : i = j
    · subst j
      simp only [↓reduceIte] at h₃ ⊢
      linarith only [h₃,hh,hl]
    rw [ite_eq_right hj]
    have hn : 0 ≤ a := sum_nonneg fun e _ => by cases e <;> exact hist.cost_nonneg _
    split at h₃ <;> linarith only [h₃,hl,hn]

namespace Comparison
variable {d} {r : R} {i : D} (f : d.Comparison c L r i)
include f

theorem signs : 0 ≤ d.expense c L r i ∧ 0 ≤ d.fixed c L r i + d.expense c L r i := by
  constructor
  · apply le_trans _ f.costB
    exact sum_nonneg fun B _ => by
      by_cases h : d.w r i B = 0
      · simp [h]
      exact mul_nonneg (f.nn B h) ((d.hw r).nn ..)
  apply le_trans _ f.costA
  exact sum_nonneg fun A _ => by
    by_cases h : d.u r i A = 0
    · simp [h]
    exact mul_nonneg ((d.hu r).nn ..) (f.pos A h)

theorem at_phase {z : ℝ} (hp : allowance G i (root r) P) (h : z ≤ len G L i (root r))
    (hz : ∀ v ∉ G.part P (root r), z ≤ G.phi L (root r) v) :
    z * increment (share x r) i ≤
      d.fixed c L r i + 2 * d.expense c L r i + d.other c L r i P +
        len G L i (root r) * d.unused r i P := by
  have hh := d.compare (L:=L) (c:=c) r i P z f.debt f.self f.nn f.pos
    (fun B j A hm => f.compare P B j A hm z hz)
  have he := mul_le_mul_of_nonneg_right h (d.unused_nn r i P)
  have hx := congrArg (z * ·) (d.conservation hp)
  linarith only [he,hx,hh,f.costA,f.costB]
end Comparison

theorem best_phase {x' : E → ℝ} (hist : G.History x' P c L) (r i) :
    ∃ Q : Finset E, (1 - Params.h/2) * len G L i (root r) * increment (share x r) i ≤
      d.fixed c L r i + 2 * d.expense c L r i + d.other c L r i Q +
      integrate L (d.unused r i) / Params.h := by
  obtain ⟨f⟩ := d.coupons hist r i
  obtain ⟨Q,_,hQ⟩ := univ.exists_max_image (d.other c L r i) univ_nonempty
  have hn := d.other_nn c L r i Q
  refine ⟨Q,Window.bound hist (increment_nonneg ..)
    (by linarith only [hn,f.signs.1,f.signs.2]) (fun a _ => d.unused_nn ..) ?_⟩
  intro a _ hp z h hz
  linarith only [f.at_phase hp h hz,hQ a.prior (mem_univ _)]
end ForestBCR.Window.Lists
