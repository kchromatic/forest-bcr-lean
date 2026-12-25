import ForestBCR.FlowRequests
/-! # Binary tables of paths and probabilities -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly Turing.MultiTapeTM ComputableInPolyTime
open Paired (Weighted Paths pathsEnc weightedEnc pairPathsEnc pathAt)
open scoped Classical

def line (a : Request) (rev : Bool) (r k : ℕ) : Weighted :=
  let v := entry a rev r k
  (((v.1.1,r),symmMask a.1.2.length v.1.2),(v.2:ℚ) / unit a r)

def width (a : Request) := (oriented a).length + a.1.1.2.length

def table (a : Request) (rev : Bool) : Paths :=
  let n := a.1.1.1.1
  let k := width a
  (List.range (n*k)).map fun i => line a rev (min n (i/k)) (min k (i%k))

def builder (a : Request) := (table a false,table a true)

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {r k : X → ℕ}

theorem line_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hr : ComputableInPolyTime r input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => line (a x) rev (r x) (k x)) input weightedEnc := by
  have v := entry_time ha rev hr hk
  have s := symmMask_time (length_list' ha.fst'.snd') v.fst'.snd'
  exact ((v.fst'.fst'.prod hr).prod s).prod (rat_div' (rat_natCast.comp v.snd')
    (rat_natCast.comp (unit_time ha hr)))

theorem table_time (rev : Bool) :
    ComputableInPolyTime (fun x => table x rev) requestEnc pathsEnc := by
  let a := id' (encIn:=requestEnc)
  let p := fst requestEnc encUnary
  have n := a.fst'.fst'.fst'.fst'
  have k := unary_add' (length_list' (oriented_time a)) (length_list' a.fst'.fst'.snd')
  have j := unary_to_binary.comp (snd requestEnc encUnary)
  have w := unary_to_binary.comp (k.comp p)
  exact listTabulate (g:=fun x i => line x rev (min x.1.1.1.1 (i/width x)) (min (width x) (i%width x)))
    (unary_mul' n k) (line_time p rev (binary_min_unary' (n.comp p) (binary_div' j w))
      (binary_min_unary' (k.comp p) (binary_mod' j w)))

theorem builder_time : ComputableInPolyTime builder requestEnc pairPathsEnc :=
  (table_time false).prod (table_time true)

end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (rev : Bool)

abbrev steps (a : Request) (d : ℕ) := (oriented a).length + d

def index : (Fin n × Fin (steps (request G c p) d)) ≃ Fin (table (request G c p) rev).length :=
  finProdFinEquiv.trans (finCongr (by simp [table,width,steps,request,config,encode]))

theorem index_eq (r : Fin n) (t : Fin (steps (request G c p) d)) :
    pathAt (table (request G c p) rev) (index G c p rev (r,t)) =
      line (request G c p) rev r.val t.val := by
  let a := request G c p
  let k := steps a d
  have he : width a = k := by simp [k,steps,width,a,request,config,encode]
  have h : (index G c p rev (r,t)).val = t.val + k*r.val := rfl
  have ht : t.val+k*r.val < n*k := (finProdFinEquiv (r,t)).isLt
  have hk : 0 < k := Nat.zero_lt_of_lt t.isLt
  unfold pathAt
  rw [h]
  change ((List.range (n * width a)).map (fun i =>
    line a rev (min n (i/width a)) (min (width a) (i%width a)))).getD _ _ = _
  rw [he,List.map_range_eq_ofFn,List.getD_ofFn _ ⟨_,ht⟩]
  have hb : t.val < k := t.isLt
  simp only [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hb,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb,Nat.min_eq_right r.isLt.le,Nat.min_eq_right hb.le]
  rfl

end Correct
end ForestBCR.Flow
