import ForestBCR.PolyRoot
import ForestBCR.PolySteiner

/-!
# Attaching to any set of paid centers

The abstract bid is a maximum over all edge sets. For each vertex, solve
one three-terminal problem with the paid edges set to cost zero. After
discarding paid edges from the solution, charge the original price of
the remaining edges. A nonpositive maximum leads to no attachment.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def discounted (a : Request) (s : Mask) : Request :=
  let c := (List.range a.1.2.length).map fun i =>
    if s.getD i false then 0 else a.1.2.getD i 0
  ((a.1.1,c),a.2)

def strip (a : Request) (s t : Mask) : Mask :=
  (List.range a.1.2.length).map fun i => t.getD i false && !(s.getD i false)

def branches (a : Request) (s : Mask) (i v : ℕ) :=
  steiner (discounted a s) (endpoint a i).1 (endpoint a i).2 v

def incrementPath (a : Request) (s : Mask) (i v : ℕ) :=
  strip a s (branches a s i v)

def bidAt (a : Request) (s : Mask) (i v : ℕ) : ℚ :=
  if spans a (branches a s i v) (endpoint a i).1 (endpoint a i).2 v
    then rootValue a i v - score a.1.2 (incrementPath a s i v)
    else 0

def bestBid (a : Request) (s : Mask) (i : ℕ) : ℚ :=
  ((List.range a.1.1.1.1).map (bidAt a s i)).foldl max 0

def bestVertices (a : Request) (s : Mask) (i : ℕ) :=
  (List.range a.1.1.1.1).filter (fun v => decide (bidAt a s i v = bestBid a s i))

def attach (a : Request) (s : Mask) (i : ℕ) : Mask :=
  if decide (0 < bestBid a s i) then
    incrementPath a s i ((bestVertices a s i).getD 0 0)
  else []

def buyAttachments (a : Request) (s : Mask) : Mask :=
  (List.range a.1.2.length).map fun e =>
    s.getD e false || (List.range a.1.1.2.length).any fun i => (attach a s i).getD e false

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s t : I → Mask} {i v : I → ℕ}

theorem discounted_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun z => discounted (a z) (s z)) input requestEnc := by
  let p := fst input encUnary
  let j := snd input encUnary
  have b := listGetDWithInput (hs.comp p) j false
  have x := listGetDWithInput (ha.fst'.snd'.comp p) j 0
  have l := listTabulate (g := fun z i => if (s z).getD i false then 0 else (a z).1.2.getD i 0) (length_list' ha.fst'.snd') (b.ite (const 0) x)
  exact (ha.fst'.fst'.prod l).prod ha.snd'

theorem strip_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (ht : ComputableInPolyTime t input maskEnc) :
    ComputableInPolyTime (fun z => strip (a z) (s z) (t z)) input maskEnc := by
  let p := fst input encUnary
  let j := snd input encUnary
  have b := listGetDWithInput (hs.comp p) j false
  have x := listGetDWithInput (ht.comp p) j false
  exact listTabulate (length_list' ha.fst'.snd') (bool_and.comp (x.prod (bool_not.comp b)))

theorem branches_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => branches (a z) (s z) (i z) (v z)) input maskEnc := by
  have e := endpoint_time ha hi
  exact steiner_time (discounted_time ha hs) e.fst' e.snd' hv

theorem bidAt_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => bidAt (a z) (s z) (i z) (v z)) input encRat := by
  have e := endpoint_time ha hi
  have b := branches_time ha hs hi hv
  have sc := score_time.comp (ha.fst'.snd'.prod (strip_time ha hs b))
  exact (spans_time ha b e.fst' e.snd' hv).ite
    (rat_sub' (rootValue_time ha hi hv) sc) (const 0)

theorem bestBid_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => bestBid (a z) (s z) (i z)) input encRat := by
  let p := fst input encUnary
  have b := bidAt_time (ha.comp p) (hs.comp p) (hi.comp p) (snd input encUnary)
  exact rat_listMaxD.comp ((const 0).prod (listTabulate ha.fst'.fst'.fst'.fst' b))

theorem attach_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => attach (a z) (s z) (i z)) input maskEnc := by
  let p := fst input encUnary
  have b := bidAt_time (ha.comp p) (hs.comp p) (hi.comp p) (snd input encUnary)
  have f := bestBid_time ha hs hi
  have vs := filterWith (b.decide_eq' (f.comp p)) id' (range.comp ha.fst'.fst'.fst'.fst')
  have j := listGetDWithInput vs (const 0) 0
  exact (rat_lt' (const 0) f).ite (strip_time ha hs (branches_time ha hs hi j)) (const [])

theorem buyAttachments_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun z => buyAttachments (a z) (s z)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  let i := snd (encProd input encUnary) encUnary
  have g := attach_time (ha.comp q.fst') (hs.comp q.fst') i
  have t := listGetDWithInput g q.snd' false
  have hits := anyWith t id' (range.comp (length_list' (ha.comp p).fst'.fst'.snd'))
  have b := listGetDWithInput (hs.comp p) (snd _ _) false
  exact listTabulate (length_list' ha.fst'.snd') (bool_or.comp (b.prod hits))

end Time
end ForestBCR.Poly
