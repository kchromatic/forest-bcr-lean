import ForestBCR.PolyRoll

/-! # Exact aggregation of the masses of repeated keys -/
namespace ForestBCR.Poly.Paired
open Selection Finset
open scoped Classical
noncomputable section

variable {K X : Type} [Fintype X] {d : ℕ} {l : List (Keyed K)}
    {C : Centers (Fin d) X} {key : Fin d → X → K}

def item (i : ℕ) (g : K → ℝ) (u : Keyed K) : ℝ :=
  if u.1.1 = i then (u.2:ℝ) * g u.1.2 else 0

def Encodes (l : List (Keyed K)) (C : Centers (Fin d) X) (key : Fin d → X → K) :=
  ∀ (i : Fin d) (g : K → ℝ),
    (l.map (item i.val g)).sum = ∑ x, C.wt i x * g (key i x)

variable [DecidableEq K] (z : K)

def place (l : List (Keyed K)) (y : K) : Fin (book z l).length :=
  if h : (book z l).idxOf y < (book z l).length then ⟨_,h⟩ else ⟨0,by simp [book]⟩

theorem place_val {y : K} (h : y ∈ book z l) :
    (place z l y).val = (book z l).idxOf y := by
  rw [place,dite_eq_left (List.idxOf_lt_length_iff.mpr h)]

theorem Encodes.mem (h : Encodes l C key) (i x) (hx : 0 < C.choose.wt i (some x)) :
    key i x ∈ book z l := by
  let g (y : K) : ℝ := if y = key i x then 1 else 0
  have he := h i g
  have hh : 0 < C.wt i x := pos_of_mul_pos_right
    (show 0 < Params.p * C.wt i x from hx) (by norm_num [Params.p])
  have hg (y) : 0 ≤ g y := by unfold g;split <;> norm_num
  have pos : 0 < (l.map (item i.val g)).sum := by
    rw [he]
    have hn (t) (_ : t ∈ (univ : Finset X)) := mul_nonneg (C.nn i t) (hg (key i t))
    refine lt_of_lt_of_le ?_ (single_le_sum hn (mem_univ x))
    simp [g,hh]
  by_contra hn
  have hh' : (l.map (item i.val g)).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    have hu' : u.1.2 ≠ key i x := fun e => hn
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,e⟩))
    simp [item,g,hu']
  exact pos.ne' hh'

theorem Encodes.lookup (h : Encodes l C key) (i x) (hx : 0 < C.choose.wt i (some x)) :
    (book z l).getD (place z l (key i x)).val z = key i x := by
  have hmem := h.mem z i x hx
  have hh := List.idxOf_lt_length_iff.mpr hmem
  rw [place_val z hmem,List.getD_eq_getElem _ _ hh,List.getElem_idxOf hh]

omit [DecidableEq K] in
theorem idle_sum (h : Encodes l C key) (i : Fin d) :
    ((l.map (rowWeight i.val)).sum : ℝ) = ∑ x, Params.p * C.wt i x := by
  have hh := h i (fun _ => 1)
  simp only [mul_one] at hh
  rw [Rat.cast_list_sum,List.map_map,← mul_sum,← hh,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro u _
  by_cases he : u.1.1 = i.val <;> simp [item,rowWeight,he,Params.p]

theorem shareAt_eq (h : Encodes l C key) (i : Fin d) (j : Fin (book z l).length) :
    (shareAt z l i.val j.val : ℝ) =
      (push C.choose (fun i => Option.map (fun x => place z l (key i x)))).wt i (some j) := by
  let g (y : K) : ℝ := if place z l y = j then 1 else 0
  have hh : (shareAt z l i.val j.val : ℝ) = Params.p * (l.map (item i.val g)).sum := by
    rw [shareAt,Rat.cast_list_sum,List.map_map,← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro u hu
    have hm : u.1.2 ∈ book z l := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    have he : (book z l).idxOf u.1.2 = j.val ↔ place z l u.1.2 = j := by
      rw [← place_val z hm,Fin.val_inj]
    by_cases hi : u.1.1 = i.val <;> by_cases hj : place z l u.1.2 = j <;>
      simp [he,hj,hi,item,rowWeight,g,Params.p]
  rw [hh,h i g,mul_sum]
  simp only [push,sum_filter,Fintype.sum_option,Option.map_none,reduceCtorEq,ite_false,
    zero_add,Option.map_some,Option.some.injEq]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : place z l (key i x) = j <;> simp [g,hx]; rfl

theorem matrix_eq (h : Encodes l C key) :
    Distribution (matrix z l d)
      (push C.choose (fun i => Option.map (fun x => place z l (key i x)))) := by
  have he (i : Fin d) : weightRow (matrix z l d) i.val = row z l i.val := by
    rw [weightRow,matrix,List.map_range_eq_ofFn,List.getD_ofFn]
  refine ⟨by simp [matrix],?_,?_⟩
  · intro i
    rw [he,row,Rat.cast_sub,Rat.cast_one,idle_sum h]
    simp only [push,sum_filter,Fintype.sum_option,Option.map_none,ite_true,Option.map_some,
      reduceCtorEq,ite_false,sum_const_zero,add_zero]
    rfl
  · intro i j
    rw [he,row,List.map_range_eq_ofFn,List.getD_ofFn]
    exact shareAt_eq z h i j

end
end ForestBCR.Poly.Paired
