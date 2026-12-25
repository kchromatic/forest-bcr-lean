import ForestBCR.ScanCatalog

/-!
# Compiling the two overlap tests

The input per walk consists of its starting point and the ordered
contact points of its child offers. Each is given by the two vertices
of a physical edge and a rational interpolation parameter. The output
tests all threshold choices, for the entire walk and its suffix.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Spine

abbrev walkEnc := encList anchorEnc
abbrev WalkBuilder := Request × Slot → List (List Anchor)
def FastWalk (W : WalkBuilder) :=
  ComputableInPolyTime W (encProd requestEnc slotEnc) (encList walkEnc)

def walk (a : Request) (l : List Anchor) (z : ℚ) : Mask :=
  (List.range a.1.2.length).map fun e => (List.range (l.length-1)).any fun i =>
    (spoke a (locate (l,[]) z i) (locate (l,[]) z (i+1))).getD e false

def walkMasks (a : Request) (l : List Anchor) :=
  (thresholds (l,[])).map (walk a l)

def walkCatalog (W : WalkBuilder) : Catalog :=
  fun x => (W x).flatMap fun l => walkMasks x.1 l ++ walkMasks x.1 l.tail

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → List Anchor}
    {z : I → ℚ}

theorem walk_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input walkEnc) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun x => walk (a x) (l x) (z x)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  let i := snd (encProd input encUnary) encUnary
  have v := (hl.prod (const (encOut:=encList encUnary) [])).comp q.fst'
  have y := spoke_time (ha.comp q.fst') (locate_time v (hz.comp q.fst') i)
    (locate_time v (hz.comp q.fst') (unary_add' i (const 1)))
  have h := listGetDWithInput y q.snd' false
  have t := unary_sub' (length_list' hl) (const 1)
  exact listTabulate (length_list' ha.fst'.snd') (anyWith h id' ((range.comp t).comp p))

theorem walkMasks_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input walkEnc) :
    ComputableInPolyTime (fun x => walkMasks (a x) (l x)) input (encList maskEnc) := by
  let p := fst input encRat
  exact mapWithInput (f:=fun x z => walk (a x) (l x) z) (thresholds_time (hl.prod (const [])))
    (walk_time (ha.comp p) (hl.comp p) (snd _ _))

theorem walkCatalog_time {W : WalkBuilder} (hW : FastWalk W) :
    Efficient (walkCatalog W) := by
  let p := fst (encProd requestEnc slotEnc) walkEnc
  let s := snd (encProd requestEnc slotEnc) walkEnc
  exact flatMapWithInput (f:=fun (x : Request × Slot) (l : List Anchor) => walkMasks x.1 l ++ walkMasks x.1 l.tail)
    hW (listAppend' (walkMasks_time p.fst' s) (walkMasks_time p.fst' ((listTail _).comp s)))

end Time

noncomputable section
open Network Finset Segments
open scoped Classical
attribute [local instance 5000] klassSpine
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
    (w : RatPoint m k n)

def chain (t : ℝ) (u : ℝ → Fin n) : List (ℝ → Fin n) → Finset (Fin m)
  | [] => ∅
  | v::l => route G c w (u t) (v t) ∪ chain t v l

def spot (z : ℚ) (v : Anchor) := if decide (z ≤ v.2.2) then v.2.1 else v.1

theorem walk_cons (z : ℚ) (a b : Anchor) (l : List Anchor) :
    edges m (walk (request G c w) (a::b::l) z) =
    edges m (spoke (request G c w) (spot z a) (spot z b)) ∪
    edges m (walk (request G c w) (b::l) z) := by
  have hm : (request G c w).1.2.length = m := by simp [request,config]
  ext i
  simp only [walk,hm,edges,List.map_range_eq_ofFn,List.getD_ofFn,List.length_cons]
  simp only [
    Nat.add_sub_cancel,List.range_succ_eq_map (n:=l.length),List.any_cons,List.any_map,
    Bool.or_eq_true,mem_filter,mem_union,mem_univ,true_and]
  simp only [locate,anchor,List.getD_cons_succ,List.getD_cons_zero,Function.comp_def,spot]
  rfl

end
end ForestBCR.Poly.Scan
