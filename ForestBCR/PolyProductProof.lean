import ForestBCR.PolyInputSums

/-! # The product table realizes the paired directed-path law -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection Window
open scoped Classical
noncomputable section

variable {n m d : ℕ} {l r : Paths} {G : Network (Fin n) (Fin m) (Fin d)}
    {c : Fin m → ℚ} {p : RatPoint m d n} {L : List (Phase (Fin n) (Fin m))}

def pairedKernel (a : Request) (i : ℕ) (g : Node → ℝ)
    (j : ℕ) (A : Finset (Fin m)) (k : ℕ) (B : Finset (Fin m)) :=
  if j = k then g ((i,j),mask (A ∪ B)) / (denominator a (i,j):ℝ) else 0

theorem pair_key (i : Fin d) (g : Node → ℝ) (x y : Weighted) :
    let a := request G c p
    item i.val g (pairKey a x y) =
      evalPath (m:=m) i (fun j A =>
        evalPath i (pairedKernel (m:=m) a i.val g j A) y) x := by
  intro a
  have hm : a.1.2.length = m := by simp [a,request,config]
  by_cases h : x.1.1.1 = i.val
  · have he : x.1.1 = y.1.1 ↔ y.1.1.1 = i.val ∧ x.1.1.2 = y.1.1.2 := by
      rw [Prod.ext_iff,h,eq_comm (a:=i.val)]
    simp only [item,pairKey,hm,mask_merge,evalPath,pairedKernel,h,ite_true,
      decide_eq_true_eq,he]
    by_cases h₁ : y.1.1.1 = i.val <;> by_cases h₂ : x.1.1.2 = y.1.1.2 <;>
      simp [h₁,h₂]
    rw [show x.1.1 = (i.val,x.1.1.2) by rw [← h],h₂]
    ring
  · simp [pairKey,item,h,evalPath]

theorem pair_integral (i : Fin d) (g : Node → ℝ) (l r : Paths) :
    let a := request G c p
    ((pairList a l r).map (item i.val g)).sum =
      (l.map (evalPath (m:=m) i (fun j A =>
        (r.map (evalPath i (pairedKernel (m:=m) a i.val g j A))).sum))).sum := by
  intro a
  rw [pairList,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x _
  rw [Function.comp_apply,List.map_map]
  have he (y) := pair_key (G:=G) (c:=c) (p:=p) i g x y
  by_cases hx : x.1.1.1 = i.val
  · simp only [evalPath,hx,ite_true] at he ⊢
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun y _ => he y)
  · simp only [evalPath,hx,ite_false] at he ⊢
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact he y

theorem denominator_eq (i : Fin d) (j : Fin n) :
    let _ := priorityOrder (request G c p) d
    (denominator (request G c p) (i.val,j.val) : ℝ) =
      increment (share p.real j) i := by
  let _ := priorityOrder (request G c p) d
  intro _
  dsimp only [denominator]
  rw [service_eq,Rat.cast_sub,Rat.cast_min,previous_eq]
  rfl

def nodeKey (i : Fin d) (x : Fin n × Ext.Pair (Fin m)) : Node :=
  ((i.val,x.1.val),mask (Ext.path x.2))

theorem pair_encodes (hp : G.Valid id p.real) (hist : G.History p.real.total ∅ (realWeights c) L) :
    let _ := priorityOrder (request G c p) d
    ∀ b : Lists G id p.real, ListWitness l b.u → ListWitness r b.w →
      Encodes (pairList (request G c p) l r)
        (Ext.original (H:=Run.mkRun hist hp) b).centers nodeKey := by
  let _ := priorityOrder (request G c p) d
  intro _ b hl hr i g
  let a := request G c p
  let K := pairedKernel (m:=m) a i.val g
  rw [pair_integral,hl.eval i (fun j A => (r.map (evalPath i (K j A))).sum)]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [hr.eval,Fintype.sum_prod_type]
  have he : (∑ k : Fin n, ∑ y : AP (Fin m), b.w k i y *
      K j.val (directedPath (j,x)) k.val (directedPath (k,y))) =
      ∑ y : AP (Fin m), b.w j i y *
        K j.val (directedPath (j,x)) j.val (directedPath (j,y)) := by
    refine sum_eq_single j (fun k _ h => ?_) (by simp)
    exact sum_eq_zero fun y _ => by simp [K,pairedKernel,Fin.val_inj,Ne.symm h]
  rw [he,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [K,a,pairedKernel,ite_true,denominator_eq,Ext.original,Ext.wt,nodeKey]
  have he' : directedPath (j,x) ∪ directedPath (j,y) = Ext.path (x,y) := by
    ext; simp only [directedPath,Ext.path,mem_union]
  rw [he']
  change b.u j i x * (b.w j i y * (g ((i.val,j.val),mask (Ext.path (x,y))) /
    increment (share p.real j) i)) = b.u j i x * b.w j i y / increment (share p.real j) i *
    g ((i.val,j.val),mask (Ext.path (x,y)))
  ring

theorem pair_witness (hp : G.Valid id p.real)
    (hist : G.History p.real.total ∅ (realWeights c) L)
    {z : Paths × Paths} (h : PathWitness hp c L z) :
    let _ := priorityOrder (request G c p) d
    CatalogWitness (Run.mkRun hist hp) L (pairData (request G c p) z.1 z.2) := by
  let _ := priorityOrder (request G c p) d
  intro _
  obtain ⟨b,hb,hl,hr⟩ := h
  let r := pairList (request G c p) z.1 z.2
  let f (i : Fin d) (x : Fin n × Ext.Pair (Fin m)) := place blank r (nodeKey i x)
  have he := pair_encodes hp hist b hl hr
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  refine ⟨b,hb,f,?_,?_⟩
  · intro i x hx
    dsimp only [pairData,entry]
    rw [he.lookup blank i x hx]
    exact ⟨rfl,rfl,edges_mask _⟩
  · dsimp only [pairData]
    rw [hd]
    exact matrix_eq blank he

end
end ForestBCR.Poly.Paired
