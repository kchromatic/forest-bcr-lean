import ForestBCR.FlowSaturation
import ForestBCR.PolyDriver
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Solver

/-! # Binary polynomial-time access to integral cost scaling -/
namespace ForestBCR.Flow
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Turing.MultiTapeTM ComputableInPolyTime
open Cslib.WordRAM (Signed.encode)
open ForestBCR.Poly
open scoped Classical

def matrix (n : ℕ) (g : ℕ → ℕ → ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map (g i)

def problem (n : ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℤ) : CostFlowInstance where
  n := n
  cap i j := x i.val j.val
  cost i j := c i.val j.val
  balance _ := 0

def read (n : ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℤ) (i j : ℕ) :=
  (problem n x c).answerWords.getD (i*n+j+1) 0

theorem matrix_eq (n : ℕ) (g : ℕ → ℕ → ℕ) :
    matrix n g = (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j => g i.val j.val := by
  have he : List.range n = (List.finRange n).map Fin.val := by
    simp
  simp only [matrix,he,List.flatMap_map,List.map_map,Function.comp_def]

theorem problem_eq (n : ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → ℕ → ℤ) :
    (problem n x c).encode = n :: (matrix n x ++ matrix n
      (fun i j => Cslib.WordRAM.Signed.encode (c i j)) ++ (List.range n).map (fun _ => 0)) := by
  rw [matrix_eq,matrix_eq,List.map_range_eq_ofFn,List.ofFn_eq_map]
  rfl

section Time
variable {I : Type} {input : I ↪ List Bool} {n i j : I → ℕ}
    {x : I → ℕ → ℕ → ℕ} {c : I → ℕ → ℕ → ℤ}

abbrev atTwo (input : I ↪ List Bool) := encProd (encProd input encUnary) encUnary

theorem matrix_time (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime (fun z => x z.1.1 z.1.2 z.2) (atTwo input) encNat) :
    ComputableInPolyTime (fun t => matrix (n t) (x t)) input weightsEnc :=
  flatMapWithInput (f:=fun t i => (List.range (n t)).map (x t i)) (range.comp hn)
    (listTabulate (hn.comp (fst _ _)) hx)

theorem read_time (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime (fun z => x z.1.1 z.1.2 z.2) (atTwo input) encNat)
    (hc : ComputableInPolyTime (fun z => Cslib.WordRAM.Signed.encode (c z.1.1 z.1.2 z.2))
      (atTwo input) encNat)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun t => read (n t) (x t) (c t) (i t) (j t)) input encNat := by
  have l := listAppend' (matrix_time (x:=x) hn hx)
    (matrix_time (x:=fun t i j => Cslib.WordRAM.Signed.encode (c t i j)) hn hc)
  have f := (unary_to_binary.comp hn).cons' (listAppend' l
    (listTabulate (g:=fun _ _ => 0) hn (const 0)))
  have g : ComputableInPolyTime (fun t => problem (n t) (x t) (c t)) input encCostFlowInstance :=
    f.of_enc_eq (by intro t;change weightsEnc (problem _ _ _).encode = _;rw [problem_eq];rfl)
  exact listGetDWithInput (turingComputableInPolyTime_costScaling.comp g)
    (unary_add' (unary_add' (unary_mul' hi hn) hj) (const 1)) 0

end Time

theorem read_correct {V A : Type} [Fintype V] [Fintype A] {n : ℕ}
    (a b : A → V) (x : A → ℕ) (c : A → ℤ) (e : V ⊕ A ≃ Fin n)
    (X : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℤ)
    (hx : ∀ i j, X (e i).val (e j).val = cap a b x i j)
    (hc : ∀ i j, C (e i).val (e j).val = fee c i j) :
    ∃ π, Certified a b x c (fun i => read n X C (e (.inl (a i))).val (e (.inr i)).val) π := by
  let M := problem n X C
  have h : Nonempty M.toCostNetwork.Flow :=
    ⟨Cslib.Algorithms.Lean.MaxFlow.CostNetwork.Flow.zero _ (fun _ => rfl)⟩
  obtain ⟨res,hs⟩ := Option.ne_none_iff_exists'.mp (mt M.solve_eq_none_iff.mp (not_not.mpr h))
  obtain ⟨g,hg,_,⟨π,hπ⟩,_⟩ := CostFlowInstance.solve_some_isMinCost hs
  have he (u v : Fin n) : read n X C u.val v.val = g u v := by
    let l := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => res.fst i j
    have hu : u.val * n + v.val < l.length := by
      rw [show l.length = n*n from List.length_flatMap_finRange (n:=n) res.fst]
      exact List.mul_add_lt_sq u.isLt v.isLt
    change M.answerWords.getD _ _ = g.toFun _ _
    rw [hg,CostFlowInstance.answerWords,hs]
    change (l ++ _).getD (u.val*n + v.val) 0 = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append];omega),List.getElem_append_left hu]
    exact List.getElem_flatMap_finRange (n:=n) res.fst u v hu
  simp_rw [he]
  refine ⟨_,recover a b x c (fun i j => g (e i) (e j)) (π ∘ e) ?_ ?_ ?_ ?_⟩
  · intro i j
    rw [← hx]
    exact g.le_cap _ _
  · intro i
    rw [e.sum_comp (fun j => (g (e i) j:ℤ)),e.sum_comp (fun j => (g j (e i):ℤ))]
    exact sub_eq_zero.mp (g.balance_eq _)
  · intro i j hi
    rw [← hx] at hi
    rw [← hc]
    exact hπ.1 _ _ hi
  · intro i j hi
    rw [← hc]
    exact hπ.2 _ _ hi

end ForestBCR.Flow
