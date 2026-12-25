import ForestBCR.FlowRun

/-! # Exact simple path decomposition in a linear number of extractions -/
namespace ForestBCR.Flow
open Finset Routing ForestBCR.Poly
open scoped Classical
noncomputable section
variable {n d : ℕ} {E : Type} [Fintype E] {l : Links} {sites : List ℕ}
    {a b : E → Fin n} {s : Fin d → Fin n} {r : Fin n} {π : Fin n → ℤ}
    {idx : E ≃ Fin l.length} {y : Pair}

structure Result (idx : E ≃ Fin l.length) (a b : E → Fin n) (s : Fin d → Fin n)
    (r : Fin n) (w : E → ℕ) (u : Fin d → ℕ) {m : ℕ} (q : Fin m → Record) : Prop where
  valid : ∀ i, Correct idx a b s r (q i)
  paid : ∀ j, (∑ i, if (q i).1.1 = (j : Fin d).val then (q i).2 else 0) = u j
  used : ∀ e, (∑ i, if e ∈ output idx (q i) then (q i).2 else 0) ≤ w e

theorem Ready.complete (h : Ready idx a b s r π y)
    (hl : ∀ e, l.getD (idx e).val (0,0) = ((a e).val,(b e).val))
    (hs : ∀ i, sites.getD i.val 0 = (s i).val) :
    let z : Args := ((n,r.val),l,sites)
    Result idx a b s r (now idx y) (due y)
      (fun i : Fin (l.length+d) => runAt z y i.val) := by
  let z : Args := ((n,r.val),l,sites)
  let Y (k : ℕ) := (peel z)^[k] y
  let Q (k : ℕ) := runAt z y k
  let m := l.length+d
  have H (k) : One idx a b s r π (Y k) (Q k) (Y (k+1)) := by
    have hr (k) : Ready idx a b s r π (Y k) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        simp only [Y,Function.iterate_succ_apply']
        exact (ih.one hl hs).ready
    simp only [Y,Function.iterate_succ_apply']
    exact (hr k).one hl hs
  have hp (k) (j : Fin d) : due (Y k) j +
      (∑ i ∈ range k, if (Q i).1.1 = j.val then (Q i).2 else 0) = due y j := by
    induction k with
    | zero => simp [Y]
    | succ k ih =>
      rw [sum_range_succ]
      have := (H k).pay j
      omega
  have hu (k) (e) : now idx (Y k) e +
      (∑ i ∈ range k, if e ∈ output idx (Q i) then (Q i).2 else 0) = now idx y e := by
    induction k with
    | zero => simp [Y]
    | succ k ih =>
      rw [sum_range_succ]
      have := (H k).use e
      omega
  have hk (k) (j : Fin d) (hj : 0 < due (Y k) j) : measure idx d (Y k) + k ≤ m := by
    induction k with
    | zero =>
      have he : Fintype.card E = l.length := (Fintype.card_congr idx).trans (Fintype.card_fin _)
      have hd {T : Type} [Fintype T] (f : T → ℕ) : count f ≤ Fintype.card T :=
        card_le_univ _
      simpa only [Nat.add_zero,he,Fintype.card_fin] using!
        Nat.add_le_add (hd (now idx (Y 0))) (hd (due (d:=d) (Y 0)))
    | succ k ih =>
      have hx := (H k).pay j
      have hy := ih (by omega)
      rcases (H k).drops with hh|hh
      · omega
      exact False.elim (hj.ne' (hh j))
  have hd (j : Fin d) : due (Y m) j = 0 := by
    by_contra hn
    have hj := Nat.pos_of_ne_zero hn
    have ha := hk m j hj
    have hp : 0 < count (due (d:=d) (Y m)) :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    unfold measure at ha
    omega
  refine ⟨fun i => (H i.val).correct,fun j => ?_,fun e => ?_⟩
  · have hb := hp m j
    rw [hd j,zero_add,← Fin.sum_univ_eq_sum_range] at hb
    exact hb
  · have hb := hu m e
    rw [← Fin.sum_univ_eq_sum_range] at hb
    exact (Nat.le_add_left _ _).trans_eq hb

end
end ForestBCR.Flow
