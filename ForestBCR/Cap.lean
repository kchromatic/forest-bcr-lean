import ForestBCR.Orientation

/-!
Capping arc capacities at one preserves feasibility and cannot
increase cost. This puts the optimization problem in a compact box.
-/
noncomputable section
namespace ForestBCR
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype E] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R}

def Point.capped (x : Point E D R) : Point E D R :=
  ⟨fun i e => min (x.fwd i e) 1, fun i e => min (x.rev i e) 1,x.p⟩

lemma cap_sum {I : Type} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    {p : ℝ} (hp : p ≤ 1) (h : p ≤ ∑ i, v i) : p ≤ ∑ i, min (v i) 1 := by
  by_cases hn : ∀ i, v i ≤ 1
  · simpa only [min_eq_left (hn _)] using h
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact hp.trans ((min_eq_right hi.le).symm.le.trans (single_le_sum
    (f:=fun i => min (v i) 1) (fun j _ => le_min (hv j) zero_le_one) (mem_univ i)))

lemma Network.Valid.max_p (hx : G.Valid root x) (i j) : x.p i j ≤ 1 :=
  le_trans (single_le_sum (f:=x.p i) (fun _ _ => hx.p _ _) (mem_univ j)) (hx.mass i).le

theorem Network.Valid.capped (hx : G.Valid root x) : G.Valid root x.capped := by
  refine ⟨fun _ _ => le_min (hx.fwd ..) zero_le_one,fun _ _ => le_min (hx.rev ..) zero_le_one,
    hx.p,hx.mass,fun r i U hr hm => ?_⟩
  let v (e) := if G.src e ∈ U ∧ G.dst e ∉ U then arcs x r e else 0
  have hh : x.p i r ≤ ∑ e, v e :=
    (hx.cut r i _ hr hm).trans_eq (G.arc_sum (arcs x r) U)
  have hn (e) : 0 ≤ v e := by
    unfold v
    split <;> first | apply hx.arc_nn | exact le_rfl
  change x.p i r ≤ G.outgoing (fun e => arcs x.capped r (.inl e)) (fun e => arcs x.capped r (.inr e)) U
  rw [arc_sum]
  have he (e) : arcs x.capped r e = min (arcs x r e) 1 := by cases e <;> rfl
  exact (cap_sum v hn (hx.max_p i r) hh).trans_eq
    (sum_congr rfl fun e _ => by unfold v;rw [he];split_ifs <;> simp)

lemma Point.cap_value {c : E → ℝ} (x : Point E D R) (hc : ∀ e, 0 ≤ c e) :
    budget c x.capped.total ≤ budget c x.total := by
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hc e)
  exact sum_le_sum fun i _ => add_le_add (min_le_left _ _) (min_le_left _ _)

end ForestBCR
