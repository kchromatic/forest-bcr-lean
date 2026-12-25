import ForestBCR.PolyProducts

/-! # Exact integration over a weighted directed path list -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection Window
open scoped Classical
noncomputable section

variable {n m d : ℕ} {l : Paths} {u : Fin n → Fin d → AP (Fin m) → ℝ}

def evalPath (i : Fin d) (g : ℕ → Finset (Fin m) → ℝ) (x : Weighted) :=
  if x.1.1.1 = i.val then (x.2:ℝ) * g x.1.1.2 (edges m x.1.2) else 0

theorem path_sum (l : Paths) (g : Weighted → ℝ) :
    (l.map g).sum = ∑ j : Fin l.length, g (pathAt l j) := by
  have he : l.map g = List.ofFn (fun j => g (pathAt l j)) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi hj
    have hh : i < l.length := by simpa using hi
    rw [List.getElem_map,List.getElem_ofFn,pathAt,List.getD_eq_getElem _ _ hh]
  rw [he,List.sum_ofFn]

theorem ListWitness.eval (hl : ListWitness l u) (i : Fin d) (g : ℕ → Finset (Fin m) → ℝ) :
    (l.map (evalPath i g)).sum = ∑ y : Fin n × AP (Fin m),
      u y.1 i y.2 * g y.1.val (directedPath y) := by
  obtain ⟨hn,f,hf,hs⟩ := hl
  rw [path_sum,← sum_fiberwise univ f]
  refine sum_congr rfl ?_
  intro y _
  rw [← hs i y,sum_mul,sum_filter,sum_filter]
  refine sum_congr rfl ?_
  intro j _
  by_cases h : f j = y
  · subst y
    by_cases hz : 0 < (pathAt l j).2
    · obtain ⟨_,hr,he⟩ := hf _ hz
      simp only [evalPath,hr,he,ite_true,and_true]
    · have h₀ := le_antisymm (not_lt.mp hz) (hn j)
      simp [evalPath,h₀]
  · simp [h]

theorem mask_merge (m : ℕ) (s t : Mask) :
    merge m s t = mask (edges m s ∪ edges m t) := by
  rw [merge,List.map_range_eq_ofFn,mask]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,mem_union,edges,mem_filter,mem_univ,true_and]

variable {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}

theorem first_encodes [LinearOrder (Fin d)] (hp : G.Valid id p.real)
    (b : Lists G id p.real) (hl : ListWitness l b.u) :
    Encodes (singleList (request G c p) l) (b.centers hp)
      (fun _ x => mask (directedPath x)) := by
  intro i g
  let f := fun (_ : ℕ) (M : Finset (Fin m)) => g (mask M)
  apply Eq.trans _ (hl.eval i f)
  rw [singleList,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x _
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  simp only [item,singleKey,hm,Function.comp_apply,evalPath,f,mask_merge,edges_nil,union_empty]

theorem first_witness (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    {z : Paths × Paths} (h : PathWitness hp c L z) :
    MenuWitness hp c L (firstData (request G c p) z.1) := by
  let _ := priorityOrder (request G c p) d
  obtain ⟨b,hb,hl,_⟩ := h
  let r := singleList (request G c p) z.1
  let f (x : Fin n × AP (Fin m)) := place [] r (mask (directedPath x))
  have he := first_encodes (c:=c) hp b hl
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  refine ⟨b,f,hb,?_,?_⟩
  · intro i x hx
    change edges m ((book [] r).getD (f x).val []) = directedPath x
    rw [show (book [] r).getD (f x).val [] = _ from he.lookup [] i x hx,edges_mask]
  · dsimp only [firstData]
    rw [hd]
    exact matrix_eq [] he

end
end ForestBCR.Poly.Paired
