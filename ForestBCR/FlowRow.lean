import ForestBCR.FlowComplete
/-! # Exact routing from a row of integral capacities and requests -/
namespace ForestBCR.Flow
open Finset Routing Turing.MultiTapeTM ComputableInPolyTime ForestBCR.Poly
open scoped Classical

def enlarged (z : Args) := z.2.1 ++ z.2.2.map fun v => (z.1.2,v)
def start (z : Args) (y : Pair) : Pair :=
  (solve z.1.1 z.2.1.length (enlarged z) (y.1 ++ y.2),y.2)
def row (z : Args) (y : Pair) (k : ℕ) := runAt z (start z y) k

section Time
variable {X : Type} {input : X ↪ List Bool} {z : X → Args} {y : X → Pair} {k : X → ℕ}

theorem row_time (hz : ComputableInPolyTime z input inEnc)
    (hy : ComputableInPolyTime y input pairEnc)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => row (z x) (y x) (k x)) input recordEnc := by
  let p := fst input encUnary
  have a := mapWithInput (f:=fun x v => ((z x).1.2,v)) hz.snd'.snd'
    ((hz.fst'.snd'.comp p).prod (snd _ _))
  have g := solve_time hz.fst'.fst' (length_list' hz.snd'.fst')
    (listAppend' hz.snd'.fst' a) (listAppend' hy.fst' hy.snd')
  exact runAt_time hz (g.prod hy.snd') hk

end Time

section Correct
variable {n d : ℕ} {E : Type} [Fintype E] {l : Links} {sites : List ℕ}
    {a b : E → Fin n} {s : Fin d → Fin n} {r : Fin n} {u : ℝ} {y : Pair}

theorem row_correct (idx : E ≃ Fin l.length)
    (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    (hs : ∀ i, sites.getD i.val 0 = (s i).val) (hsize : sites.length = d)
    (hw : y.1.length = l.length) (hd : y.2.length = d)
    (hu : 0 < u)
    (hp : Simultaneous a b (fun e => u * now idx y e) r s (fun j => u * due y j)) :
    let z : Args := ((n,r.val),l,sites)
    Result idx a b s r (now idx y) (due y)
      (fun i : Fin (l.length+d) => row z y i.val) := by
  let z : Args := ((n,r.val),l,sites)
  let e : E ⊕ Fin d ≃ Fin (enlarged z).length :=
    ((Equiv.sumCongr idx (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by simp [enlarged,z,hsize]))
  have he (j) : (e (.inl j)).val = (idx j).val := by simp [e]
  have hi (j) : (e (.inr j)).val = l.length + j.val := by simp [e]
  have hx (j) : (enlarged z).getD (e j).val (0,0) =
      (((From a r) j).val,((Sum.elim b s) j).val) := by
    cases j with
    | inl t =>
      rw [he,enlarged,List.getD_append _ _ _ _ (idx t).isLt,hl];rfl
    | inr t =>
      rw [hi,enlarged,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
      have ht := hs t
      have ht' := t.isLt.trans_eq hsize.symm
      rw [List.getD_eq_getElem _ _ ht'] at ht
      simp only [z,Nat.add_sub_cancel_left,From,Sum.elim_inr]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using ht'),List.getElem_map,ht]
  have hy (j) : (y.1 ++ y.2).getD (e j).val 0 =
      Sum.elim (now idx y) (due (d:=d) y) j := by
    cases j with
    | inl t => rw [he,List.getD_append _ _ _ _ ((idx t).isLt.trans_eq hw.symm)];rfl
    | inr t =>
      rw [hi,List.getD_append_right _ _ _ _ (by omega),hw,Nat.add_sub_cancel_left]; rfl
  have hc (j) : costs (Fin n) E (Fin d) j =
      if (e j).val < l.length then 1 else -(n:ℤ)-1 := by
    cases j <;> simp [he,hi,costs]
  obtain ⟨f,π,hf,ho⟩ := solve_correct e hx hy hc
  have plan : Plans a b r s (now idx y) (due y) f π := hf
  have hf' : now idx (start z y) = fun e => f (.inl e) := by
    funext j
    have := ho (.inl j) (by rw [he];exact (idx j).isLt)
    rw [he] at this
    exact this
  have ready : Ready idx a b s r π (start z y) := by
    refine ⟨by simp [start,z,solve],hd,?_⟩
    rw [hf']
    have hh := plan.supply
    rw [show (fun i => f (.inr i)) = due y from funext (plan.saturates hu hp)] at hh
    exact hh
  have hr := ready.complete hl hs
  refine ⟨hr.valid,hr.paid,fun j => (hr.used j).trans ?_⟩
  rw [hf']
  exact hf.cap (.inl j)

end Correct
end ForestBCR.Flow
