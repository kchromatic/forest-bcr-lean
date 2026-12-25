import ForestBCR.Accounting

/-!
# The separating-price potential

Each separating cut is a zero-one coordinate. Its orientation toward
a root records a drop of one on a forward crossing and minus one on a
reverse crossing. This suffices for the excess identity, including on
vertices in inactive parts.
-/
noncomputable section
namespace ForestBCR
open scoped Classical
open Finset
def side {V : Type} (U : Finset V) (r v : V) : ℝ := if splits U v r then 1 else 0

def arcCost {E : Type} (c : E → ℝ) : E ⊕ E → ℝ := Sum.elim c c

namespace Network
variable {V E D R : Type} [Fintype V] {G : Network V E D}
    {P : Finset E} {L : List (Phase V E)} {c x : E → ℝ}

/-- Distance on separating cuts, summed for one time step. -/
def cutDist (G : Network V E D) (P : Finset E) (r v : V) :=
  ∑ U ∈ G.act P, side U r v

def phi (G : Network V E D) (L : List (Phase V E)) (r v : V) :=
  integrate L (fun P => G.cutDist P r v)

def toll (G : Network V E D) (L : List (Phase V E)) (r : V) (c : E → ℝ) (e : E ⊕ E) :=
  arcCost c e - (G.phi L r (G.src e) - G.phi L r (G.dst e))

theorem phi_root (G : Network V E D) (L : List (Phase V E)) (r : V) :
    G.phi L r r = 0 := by
  induction L with
  | nil => simp [phi,integrate]
  | cons p l ih =>
    change p.duration * G.cutDist p.prior r r + G.phi l r r = _
    simp [ih,cutDist,side,splits]

theorem cutDist_le (G : Network V E D) (P : Finset E) (r : V) (e : E ⊕ E) :
    G.cutDist P r (G.src e) - G.cutDist P r (G.dst e) ≤
      arcCost (G.rate (G.act P)) e := by
  unfold cutDist
  rw [← sum_sub_distrib]
  cases e with
  | inl i =>
    apply sum_le_sum
    intro U _
    by_cases h : r ∈ U <;> by_cases hu : G.left i ∈ U <;> by_cases hv : G.right i ∈ U <;>
      norm_num [src,dst,side,splits,crosses,h,hu,hv]
  | inr i =>
    apply sum_le_sum
    intro U _
    by_cases h : r ∈ U <;> by_cases hu : G.left i ∈ U <;> by_cases hv : G.right i ∈ U <;>
      norm_num [src,dst,side,splits,crosses,h,hu,hv]

variable [Fintype E]
theorem rate_act (G : Network V E D) (P : Finset E) (x : E → ℝ) (i : E) :
    G.rate (G.act P) i ≤ G.rate (G.growing x P) i :=
  sum_le_sum_of_subset_of_nonneg (G.growth_sub P x) fun _ _ _ => by split <;> simp

theorem History.toll_nn (h : G.History x P c L) (r : V) (e : E ⊕ E) : 0 ≤ G.toll L r c e := by
  induction h with
  | done hc =>
    cases e <;> simp [toll,phi,integrate,arcCost,hc]
  | @next P c t i L ht _ _ _ ih =>
    have hle : arcCost (G.rate (G.act P)) e ≤ arcCost (G.rate (G.growing x P)) e := by
      cases e <;> apply rate_act
    have hc : arcCost (debit c (G.rate (G.growing x P)) t) e =
        arcCost c e - t * arcCost (G.rate (G.growing x P)) e := by cases e <;> rfl
    have hh := mul_le_mul_of_nonneg_left ((G.cutDist_le P r e).trans hle) ht
    unfold toll at ih ⊢
    rw [hc] at ih
    simp only [phi,integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith

variable (G) (L) (x : Point E D R) (root : R → V)

def potentialBill (r : R) :=
  ∑ e, (G.phi L (root r) (G.src e) - G.phi L (root r) (G.dst e)) * arcs x r e

theorem bill_shore (r : R) (U : Finset V) :
    ∑ e, (side U (root r) (G.src e) - side U (root r) (G.dst e)) * arcs x r e =
      2 * G.toward root x U r - G.rowLoad x r U := by
  rw [Fintype.sum_sum_type,← sum_add_distrib,toward,outgoing,mul_sum,rowLoad,load,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : root r ∈ U <;> by_cases hu : G.left e ∈ U <;> by_cases hv : G.right e ∈ U <;>
    simp [src,dst,arcs,side,splits,crosses,h,hu,hv] <;> ring

variable [Fintype R]
theorem bill_phase (P : Finset E) :
    (∑ r, ∑ e, (G.cutDist P (root r) (G.src e) - G.cutDist P (root r) (G.dst e)) *
        arcs x r e) = G.sepCharge P + G.fCharge root x P - G.wCharge root x P := by
  calc
    _ = ∑ r, ∑ U ∈ G.act P, (2 * G.toward root x U r - G.rowLoad x r U) := by
        apply sum_congr rfl
        intro r _
        simp only [cutDist,← sum_sub_distrib,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun U _ => G.bill_shore x root r U
    _ = _ := by
      rw [sum_comm]
      have hU (U) : ∑ r, (2 * G.toward root x U r - G.rowLoad x r U) =
          2 * G.forward root x U - G.load x.total U := by
        rw [sum_sub_distrib,← mul_sum,rows,forward]
      simp only [hU,sepCharge,fCharge,wCharge,back,sum_sub_distrib,sum_const,nsmul_eq_mul,
        mul_one,← mul_sum]
      ring

theorem bill_total :
    ∑ r, G.potentialBill L x root r =
      integrate L G.sepCharge + integrate L (G.fCharge root x) -
      integrate L (G.wCharge root x) := by
  induction L with
  | nil => simp [potentialBill,phi,integrate]
  | cons p l ih =>
    have hb (r) : G.potentialBill (p :: l) x root r =
        p.duration * (∑ e, (G.cutDist p.prior (root r) (G.src e) -
          G.cutDist p.prior (root r) (G.dst e)) * arcs x r e) + G.potentialBill l x root r := by
      unfold potentialBill
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      simp only [phi,integrate,List.map_cons,List.sum_cons]
      ring
    simp only [hb,sum_add_distrib,← mul_sum,bill_phase,ih,integrate,List.map_cons,List.sum_cons]
    ring

variable {G L x root}
theorem History.excess [Fintype D] (h : G.History x.total P c L) (root : R → V) :
    (∑ r, budget (G.toll L (root r) c) (arcs x r)) = (G.stats root x c L).excess := by
  have hb (r) : budget (G.toll L (root r) c) (arcs x r) =
      (∑ e, c e * (x.fwd r e + x.rev r e)) - G.potentialBill L x root r := by
    simp only [budget,toll,sub_mul,sum_sub_distrib,potentialBill]
    congr 1
    rw [Fintype.sum_sum_type]
    simp [arcCost,arcs,mul_add,sum_add_distrib]
  simp only [hb,sum_sub_distrib,bill_total]
  rw [sum_comm]
  simp only [← mul_sum]
  have hy := h.sum_sep
  simp only [Stats.excess,Stats.J,Stats.L₀,stats,budget,Point.total]
  linarith
end Network

namespace Routing
open Network
variable {V E I : Type} {a b : E → V} {r : V}

theorem Route.telescope {v : V} {P : Finset E} (h : Route a b r v P)
    (f : V → ℝ) : ∑ e ∈ P, (f (a e) - f (b e)) = f v - f r := by
  induction h with
  | stop => simp
  | @cons e P tail _ hf ih =>
    rw [sum_insert (show e ∉ P from fun he => hf e he rfl),ih]
    ring

variable [Fintype I] [Fintype E] {s : I → V} {d : I → ℝ} {w : I → Finset E → ℝ}
    {x : E → ℝ}

theorem Packing.cost (h : Packing a b x r s d w) {l : E → ℝ} (hl : ∀ e, 0 ≤ l e) :
    (∑ i, ∑ P, price l P * w i P) ≤ budget l x := by
  calc
    _ = ∑ e, l e * (∑ i, ∑ P, if e ∈ P then w i P else 0) := by
      symm
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      rw [price,sum_mul]
      simp [mul_ite]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h.cap e) (hl e)
end Routing
end ForestBCR
