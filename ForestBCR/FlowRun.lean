import ForestBCR.FlowResidual

/-! # One record of the path decomposition -/
namespace ForestBCR.Flow
open Finset Routing ForestBCR.Poly
open scoped Classical
noncomputable section
variable {n d : ℕ} {E : Type} [Fintype E] {l : Links} {sites : List ℕ}
    {a b : E → Fin n} {s : Fin d → Fin n} {r : Fin n} {π : Fin n → ℤ}
    {idx : E ≃ Fin l.length} {y : Pair}

def now (idx : E ≃ Fin l.length) (y : Pair) (e : E) := y.1.getD (idx e).val 0
def due (y : Pair) (j : Fin d) := y.2.getD j.val 0

structure Ready (idx : E ≃ Fin l.length) (a b : E → Fin n) (s : Fin d → Fin n)
    (r : Fin n) (π : Fin n → ℤ) (y : Pair) : Prop where
  left : y.1.length = l.length
  right : y.2.length = d
  law : Supply a b r s (now idx y) (due y) π

def output (idx : E ≃ Fin l.length) (q : Record) := picked idx q.1.2

def Correct (idx : E ≃ Fin l.length) (a b : E → Fin n) (s : Fin d → Fin n)
    (r : Fin n) (q : Record) :=
  0 < q.2 → ∃ j, q.1.1 = (j : Fin d).val ∧ Route a b r (s j) (output idx q)

def measure (idx : E ≃ Fin l.length) (d : ℕ) (y : Pair) :=
  count (now idx y) + count (due (d:=d) y)

structure One (idx : E ≃ Fin l.length) (a b : E → Fin n) (s : Fin d → Fin n)
    (r : Fin n) (π : Fin n → ℤ) (y : Pair) (q : Record) (z : Pair) : Prop where
  correct : Correct idx a b s r q
  ready : Ready idx a b s r π z
  pay : ∀ j : Fin d, due z j + (if q.1.1 = j.val then q.2 else 0) = due y j
  use : ∀ e, now idx z e + (if e ∈ output idx q then q.2 else 0) = now idx y e
  drops : measure idx d z < measure idx d y ∨ ∀ j : Fin d, due z j = 0

lemma lower_read {w : Weights} (p : Mask) (t : ℕ) {i : ℕ} (hi : i < w.length) :
    (lower w p t).getD i 0 = w.getD i 0 - (if p.getD i false then t else 0) := by
  rw [lower,List.map_range_eq_ofFn,List.getD_ofFn _ ⟨i,hi⟩]

lemma lower_zero (w : Weights) (p : Mask) : lower w p 0 = w := by
  rw [lower,List.map_range_eq_ofFn]
  simpa only [ite_self,Nat.sub_zero,List.getD_eq_getElem _ _ (Fin.isLt _)] using! List.ofFn_get w

lemma Ready.one (h : Ready idx a b s r π y)
    (hl : ∀ e, l.getD (idx e).val (0,0) = ((a e).val,(b e).val))
    (hs : ∀ i, sites.getD i.val 0 = (s i).val) :
    let z : Args := ((n,r.val),l,sites)
    One idx a b s r π y (record z y) (peel z y) := by
  let z : Args := ((n,r.val),l,sites)
  let q := record z y
  let P := output idx q
  let k := choose y.2
  have hh : q.2 = (marked y.1 q.1.2).foldl min (y.2.getD k 0) := rfl
  have hq : q.1.1 = k := rfl
  have hm := min_facts (marked y.1 q.1.2) (y.2.getD k 0)
  rw [← hh] at hm
  rcases hopt : (List.range y.2.length).find? (fun i => decide (0 < y.2.getD i 0)) with _|i
  · have hg (j : Fin d) : due y j = 0 := by
      have := List.find?_eq_none.mp hopt j.val (List.mem_range.mpr (h.right.symm ▸ j.isLt))
      simpa [due] using this
    have hzero : y.2.getD k 0 = 0 := by
      by_cases hk : k < d
      · exact hg ⟨k,hk⟩
      simp [List.getD,List.getElem?_eq_none (l:=y.2) (i:=k) (by rw [h.right];omega)]
    have hq0 : q.2 = 0 := Nat.eq_zero_of_le_zero (hm.1.trans_eq hzero)
    have he : peel z y = y := by unfold peel; dsimp only; rw [show (record z y).2 = 0 from hq0,lower_zero,lower_zero]
    change One idx a b s r π y q (peel z y)
    rw [he]
    exact ⟨fun h => False.elim (h.ne hq0.symm),h,fun j => by simp [hq0],
      fun e => by simp [hq0],.inr hg⟩
  have hki : k = i := by unfold k choose;rw [hopt];rfl
  have hi := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
  let j : Fin d := ⟨i,hi.trans_eq h.right⟩
  have hj : 0 < due y j := by have g := List.find?_some hopt;exact of_decide_eq_true g
  have he : q.1.1 = j.val := hq.trans hki
  have hjk : y.2.getD k 0 = due y j := by rw [hki]; rfl
  rw [hjk] at hm
  have hp : q.1.2 = walk n r.val l y.1 (s j).val := by
    change walk n r.val l y.1 (sites.getD k 0) = _
    rw [show k = j.val from hki,hs]
  have hr : Route a b r (s j) P ∧ ∀ e ∈ P, 0 < now idx y e := by
    unfold P output
    rw [hp]
    exact follow idx hl (fun _ => rfl) h.law hj
  have hm' (u : ℕ) : u ∈ marked y.1 q.1.2 ↔ ∃ e ∈ P, now idx y e = u := by
    simp only [marked,List.mem_map,List.mem_filter,List.mem_range,h.left,P,output,picked,
      mem_filter,mem_univ,true_and,now]
    constructor
    · rintro ⟨g,⟨hg,hp'⟩,hu⟩
      exact ⟨idx.symm ⟨g,hg⟩,by rw [Equiv.apply_symm_apply]; exact hp',
        by rw [Equiv.apply_symm_apply];exact hu⟩
    · rintro ⟨e,he',hu⟩
      exact ⟨_,⟨(idx e).isLt,he'⟩,hu⟩
  have ht (e) (he : e ∈ P) : q.2 ≤ now idx y e :=
    hm.2.1 _ ((hm' _).mpr ⟨e,he,rfl⟩)
  have hnow : now idx (peel z y) = less (now idx y) P q.2 := by
    funext e
    change (lower y.1 q.1.2 q.2).getD (idx e).val 0 = _
    rw [lower_read _ _ ((idx e).isLt.trans_eq h.left.symm)]
    simp only [less,P,output,picked,mem_filter,mem_univ,true_and,now]
  have hdue : due (d:=d) (peel z y) = less (due y) {j} q.2 := by
    funext g
    change (lower y.2 (seed y.2.length q.1.1) q.2).getD g.val 0 = _
    rw [lower_read _ _ (g.isLt.trans_eq h.right.symm),h.right]
    simp only [seed,List.map_range_eq_ofFn,List.getD_ofFn,he,decide_eq_true_eq,Fin.val_inj,
      less,mem_singleton,due]
  change One idx a b s r π y q (peel z y)
  refine ⟨fun _ => ⟨j,he,hr.1⟩,⟨by simp [peel,lower,h.left],by simp [peel,lower,h.right],?_⟩,
    ?_,?_,.inl ?_⟩
  · rw [hdue,hnow]
    exact h.law.subtract hr.1 hm.1 ht
  · intro g
    simp only [hdue,less,he,Fin.val_inj,mem_singleton]
    by_cases h : j = g
    · subst g;simp [Nat.sub_add_cancel hm.1]
    simp [h,Ne.symm h]
  · intro e
    rw [hnow,less]
    exact Nat.sub_add_cancel (by split <;> first | apply ht e;assumption | exact Nat.zero_le _)
  · rw [measure,measure,hnow,hdue]
    rcases hm.2.2 with heq|hmem
    · exact Nat.add_lt_add_of_le_of_lt (count_le ..) (count_lt (heq.symm ▸ hj) (mem_singleton_self j) heq)
    obtain ⟨e,he',heq⟩ := (hm' _).mp hmem
    exact Nat.add_lt_add_of_lt_of_le (count_lt ((hr.2 e he').trans_eq heq) he' heq.symm) (count_le ..)

end
end ForestBCR.Flow
