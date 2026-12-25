import ForestBCR.FlowSupplementRows
import ForestBCR.PolyBinary

/-!
# Supplemental path tables on binary inputs

One pair of tables for each residue. Each list has a fixed block for
each root, padded by zero-weight entries. Positive entries determine
actual directed paths. Equal paths in different entries contribute
their sum to the packing.
-/
namespace ForestBCR.Flow.Supplement
open Finset Routing Network ForestBCR.Poly Params Turing.MultiTapeTM ComputableInPolyTime
open Paired (Weighted Paths pathsEnc weightedEnc pairPathsEnc pathAt ListWitness)
open scoped Classical

def line (a : Request) (rev : Bool) (l r k : ℕ) : Weighted :=
  let v := entry a rev l r k
  (((v.1.1,r),symmMask a.1.2.length v.1.2),(v.2:ℚ) / unit a l r)

def table (a : Request) (rev : Bool) (l : ℕ) : Paths :=
  let n := a.1.1.1.1
  let k := width a
  (List.range (n*k)).map fun i => line a rev l (min n (i/k)) (min k (i%k))

def lists (a : Request) (l : ℕ) := (table a false l,table a true l)
def build (a : Request) := (List.range g).map (lists a)
def binary := build ∘ unpack

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {l r k : X → ℕ}

theorem line_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun z => line (a z) rev (l z) (r z) (k z)) input weightedEnc := by
  have v := entry_time ha rev hl hr hk
  have s := symmMask_time (length_list' ha.fst'.snd') v.fst'.snd'
  exact ((v.fst'.fst'.prod hr).prod s).prod (rat_div' (rat_natCast.comp v.snd')
    (rat_natCast.comp (unit_time ha hl hr)))

theorem table_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun z => table (a z) rev (l z)) input pathsEnc := by
  let p := fst input encUnary
  have n := ha.fst'.fst'.fst'.fst'
  have k := unary_add' (length_list' (oriented_time ha)) (length_list' ha.fst'.fst'.snd')
  have j := unary_to_binary.comp (snd input encUnary)
  have w := unary_to_binary.comp (k.comp p)
  exact listTabulate (g:=fun z i => line (a z) rev (l z) (min (a z).1.1.1.1 (i/width (a z)))
      (min (width (a z)) (i%width (a z))))
    (unary_mul' n k) (line_time (ha.comp p) rev (hl.comp p)
      (binary_min_unary' (n.comp p) (binary_div' j w))
      (binary_min_unary' (k.comp p) (binary_mod' j w)))

theorem lists_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun z => lists (a z) (l z)) input pairPathsEnc :=
  (table_time ha false hl).prod (table_time ha true hl)

theorem build_time : ComputableInPolyTime build requestEnc (encList pairPathsEnc) :=
  listTabulate (const g) (lists_time (fst _ _) (snd _ _))

theorem binary_time : ComputableInPolyTime binary binaryRequest (encList pairPathsEnc) :=
  build_time.comp unpack_time

theorem binary_bits :
    ∃ (C d k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      ∀ a, let bound := C * ((binaryRequest a).length + 1) ^ d
           tm.ComputesInTimeAndSpace (binaryRequest a) (encList pairPathsEnc (binary a)) bound bound :=
  computableInPolyTime_exists_timeAndSpace binary_time
end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (l : Fin g) (rev : Bool)

def index : (Fin n × Fin (steps (request G c p) d)) ≃ Fin (table (request G c p) rev l.val).length :=
  finProdFinEquiv.trans (finCongr (by simp [table,width,steps,request,config,encode]))

theorem index_eq (r : Fin n) (t : Fin (steps (request G c p) d)) :
    pathAt (table (request G c p) rev l.val) (index G c p l rev (r,t)) =
      line (request G c p) rev l.val r.val t.val := by
  let a := request G c p
  let k := steps a d
  have he : width a = k := by simp [k,steps,width,a,request,config,encode]
  have h : (index G c p l rev (r,t)).val = t.val + k*r.val := rfl
  have ht : t.val+k*r.val < n*k := (finProdFinEquiv (r,t)).isLt
  have hk : 0 < k := Nat.zero_lt_of_lt t.isLt
  unfold pathAt
  rw [h]
  change ((List.range (n * width a)).map (fun i =>
    line a rev l.val (min n (i/width a)) (min (width a) (i%width a)))).getD _ _ = _
  rw [he,List.map_range_eq_ofFn,List.getD_ofFn _ ⟨_,ht⟩]
  have hb : t.val < k := t.isLt
  simp only [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hb,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb,Nat.min_eq_right r.isLt.le,Nat.min_eq_right hb.le]
  rfl

theorem witness (hp : G.Valid id p.real) :
    ListWitness (table (request G c p) rev l.val) (weights G c p l rev) := by
  let a := request G c p
  let e := index G c p l rev
  let f (z : Fin n × Fin (steps a d)) := (z.1,output (number G c p) (series G c p l z.1 rev z.2))
  refine ⟨?_,f ∘ e.symm,?_,?_⟩
  · intro j
    obtain ⟨⟨r,t⟩,rfl⟩ := e.surjective j
    rw [index_eq,line]
    dsimp only
    positivity
  · intro j
    obtain ⟨⟨r,t⟩,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,e,index_eq,line]
    intro ht
    have hu : 0 < (series G c p l r rev t).2 := by
      by_contra hn
      have hh := Nat.eq_zero_of_not_pos hn
      unfold series at hh
      simp [hh] at ht
    obtain ⟨i,hi,_⟩ := (series_correct G c p l r rev hp).valid t hu
    refine ⟨hi.trans_lt i.isLt,rfl,?_⟩
    rw [show (request G c p).1.2.length = m by simp [request,config]]
    rw [symmMask_eq G c p]; ext u; simp only [directedPath,mem_image,f,output,series]
  · intro i y
    rw [sum_filter,← e.sum_comp,Fintype.sum_prod_type]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,e,index_eq,line,f]
    rw [sum_eq_single y.1]
    · unfold weights assigned
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      rcases y with ⟨r,P⟩
      simp only [Prod.mk.injEq,true_and,series,scale,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,mul_one,
        div_eq_inv_mul]
    · intro r _ hr
      apply sum_eq_zero
      intro t _
      exact ite_eq_right (fun h => hr (congrArg Prod.fst h.2))
    simp

theorem paths (hp : G.Valid id p.real) :
    let z := (binary (request G c p)).getD l.val ([],[])
    ListWitness z.1 (fun r => (pairs G c p l r hp).u) ∧
    ListWitness z.2 (fun r => (pairs G c p l r hp).w) := by
  simp only [binary,Function.comp_apply,unpack_eq,build,List.map_range_eq_ofFn,List.getD_ofFn]
  exact ⟨witness G c p l false hp,witness G c p l true hp⟩

end Correct
end ForestBCR.Flow.Supplement
