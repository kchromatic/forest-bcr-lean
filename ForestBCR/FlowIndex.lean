import ForestBCR.FlowMachine

/-! # The matrix of a directed graph with parallel arcs and a return arc per request -/
namespace ForestBCR.Flow
open Turing.MultiTapeTM ComputableInPolyTime ForestBCR.Poly
open scoped Classical

def capacity (n : ℕ) (l : Links) (w : Weights) (i j : ℕ) :=
  if decide (i < n) then
    if decide (j < n) then 0 else
    if decide ((l.getD (j-n) (0,0)).1 = i) then w.getD (j-n) 0 else 0
  else if decide (j < n) then
    if decide ((l.getD (i-n) (0,0)).2 = j) then w.getD (i-n) 0 else 0
  else 0

def cost (n m i j : ℕ) : ℤ :=
  if i < n then if j < n then 0 else if j-n < m then 1 else -(n:ℤ)-1 else 0

def solve (n m : ℕ) (l : Links) (w : Weights) :=
  (List.range m).map fun i =>
    read (n + l.length) (capacity n l w) (cost n m) (l.getD i (0,0)).1 (n+i)

section Time
variable {I : Type} {input : I ↪ List Bool} {n m i j : I → ℕ} {l : I → Links} {w : I → Weights}

theorem capacity_time (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input linksEnc) (hw : ComputableInPolyTime w input weightsEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun t => capacity (n t) (l t) (w t) (i t) (j t)) input encNat := by
  let a := unary_sub' hj hn
  let b := unary_sub' hi hn
  have t := (listGetDWithInput hl a (0,0)).fst'.decide_eq' hi
  have u := (listGetDWithInput hl b (0,0)).snd'.decide_eq' hj
  exact (unary_lt' hi hn).ite
    ((unary_lt' hj hn).ite (const 0) (t.ite (listGetDWithInput hw a 0) (const 0)))
    ((unary_lt' hj hn).ite (u.ite (listGetDWithInput hw b 0) (const 0)) (const 0))

theorem cost_time (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun t => Cslib.WordRAM.Signed.encode (cost (n t) (m t) (i t) (j t)))
      input encNat := by
  have u := binary_add' (binary_mul.comp ((const 2).prod (unary_to_binary.comp hn))) (const 3)
  have f := (unary_lt' hi hn).ite ((unary_lt' hj hn).ite (const 0)
    ((unary_lt' (unary_sub' hj hn) hm).ite (const 2) u)) (const 0)
  apply f.of_enc_eq
  intro t
  congr 1
  simp only [cost,Cslib.WordRAM.Signed.encode,decide_eq_true_eq,Function.comp_apply]
  split_ifs <;> omega

theorem solve_time (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hl : ComputableInPolyTime l input linksEnc) (hw : ComputableInPolyTime w input weightsEnc) :
    ComputableInPolyTime (fun t => solve (n t) (m t) (l t) (w t)) input weightsEnc := by
  let p := fst input encUnary
  let s := fst (atTwo input) encUnary
  let r := snd (atTwo input) encUnary
  let v := s.snd'
  let a := s.fst'.fst'
  have ix := (listGetDWithInput (hl.comp p) (snd _ _) (0,0)).fst'
  refine listTabulate (g:=fun t k => read (n t + (l t).length) (capacity (n t) (l t) (w t))
    (cost (n t) (m t)) ((l t).getD k (0,0)).1 (n t+k)) hm ?_
  exact read_time (n:=fun z : I × ℕ => n z.1 + (l z.1).length) (x:=fun z => capacity (n z.1) (l z.1) (w z.1))
    (c:=fun z => cost (n z.1) (m z.1)) ((unary_add' hn (length_list' hl)).comp p)
    (capacity_time (hn.comp a) (hl.comp a) (hw.comp a) v r)
    (cost_time (hn.comp a) (hm.comp a) v r) ix (unary_add' (hn.comp p) (snd _ _))

end Time

section Correct
variable {n m : ℕ} {A : Type} [Fintype A] {l : Links} {w : Weights}
    {a b : A → Fin n} {x : A → ℕ} {c : A → ℤ}

theorem solve_correct (idx : A ≃ Fin l.length)
    (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    (hw : ∀ i, w.getD (idx i).val 0 = x i)
    (hc : ∀ i, c i = if (idx i).val < m then 1 else -(n:ℤ)-1) :
    ∃ f π, Certified a b x c f π ∧ ∀ i, (idx i).val < m →
      (solve n m l w).getD (idx i).val 0 = f i := by
  let e := (Equiv.sumCongr (Equiv.refl (Fin n)) idx).trans finSumFinEquiv
  have ev (v : Fin n) : (e (.inl v)).val = v.val := by simp [e]
  have ei (i : A) : (e (.inr i)).val = n+(idx i).val := by simp [e]
  have hx (i j) : capacity n l w (e i).val (e j).val = cap a b x i j := by
    cases i <;> cases j <;> simp [ev,ei,cap,capacity,hl,hw,Fin.val_inj,-List.getD_eq_getElem?_getD]
  have hf (i j) : cost n m (e i).val (e j).val = fee c i j := by
    cases i <;> cases j <;> simp [ev,ei,cost,fee,hc]
  obtain ⟨π,hπ⟩ := read_correct a b x c e _ _ hx hf
  refine ⟨_,π,hπ,fun i hi => ?_⟩
  simp only [solve,List.map_range_eq_ofFn,List.getD_ofFn _ ⟨_,hi⟩,ev,ei,hl]

end Correct
end ForestBCR.Flow
