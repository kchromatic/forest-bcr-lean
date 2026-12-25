import ForestBCR.PolyFive

/-!
# Universal root-distance tests

A geometric simplification lets the deletion machine dispense with the
simultaneous-flow data and even the row masses for these tests. For each
vertex r, compute a shortest spoke from every surviving label u. Ignore
unreachable labels and spokes of cost greater than A times the full
lifetime of the label. Test each prefix by nondecreasing spoke cost,
keeping all ties together. Only |V| times twice the number of demands
many tests are needed.

The next module proves the resulting distance inequality simultaneously
for every subset of survivors and all truncated label lifetimes. The
machine can concatenate these tests with any later restoration tests.
-/
namespace ForestBCR.Poly.Deletion
open Turing.MultiTapeTM ComputableInPolyTime

def link (a : Request) (v : ℕ) (u : Tip) := spoke a (address a u) v
def lengthTo (a : Request) (v : ℕ) (u : Tip) := score a.1.2 (link a v u)

def included (a : Request) (s : Slot) (v : ℕ) (t u : Tip) :=
  (!(flagged s u) && same a (link a v u) (address a u) v) &&
    (decide (lengthTo a v u ≤ 1985/1000 * life a u) &&
      decide (lengthTo a v u ≤ lengthTo a v t))

def starTest (a : Request) (s : Slot) (v : ℕ) (t : Tip) : Step :=
  let ids := List.range a.1.1.2.length
  let f := included a s v t
  ((ids.map fun i => f (i,false),ids.map fun i => f (i,true)),
    (List.range a.1.2.length).map fun e => (labels a.1.1.2.length).any fun u =>
      f u && (link a v u).getD e false)

def stars : Tests :=
  fun z => (List.range z.1.1.1.1.1).flatMap fun v =>
    (labels z.1.1.1.2.length).map (starTest z.1 z.2 v)

def addStars (T : Tests) : Tests := fun z => stars z ++ T z

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {v : I → ℕ} {u t : I → Tip}

theorem link_time (ha : ComputableInPolyTime a input requestEnc)
    (hv : ComputableInPolyTime v input encUnary) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => link (a z) (v z) (u z)) input maskEnc :=
  spoke_time ha (address_time ha hu) hv

theorem lengthTo_time (ha : ComputableInPolyTime a input requestEnc)
    (hv : ComputableInPolyTime v input encUnary) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => lengthTo (a z) (v z) (u z)) input encRat :=
  score_time.comp (ha.fst'.snd'.prod (link_time ha hv hu))

theorem included_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hv : ComputableInPolyTime v input encUnary) (ht : ComputableInPolyTime t input tipEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => included (a z) (s z) (v z) (t z) (u z)) input encBool := by
  have b := same_time ha (link_time ha hv hu) (address_time ha hu) hv
  have x := lengthTo_time ha hv hu
  have ok := bool_and.comp ((bool_not.comp (flagged_time hs hu)).prod b)
  have f := rat_le' x (rat_mul' (const (1985/1000)) (life_time ha hu))
  have g := rat_le' x (lengthTo_time ha hv ht)
  exact bool_and.comp (ok.prod (bool_and.comp (f.prod g)))

theorem starTest_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hv : ComputableInPolyTime v input encUnary) (ht : ComputableInPolyTime t input tipEnc) :
    ComputableInPolyTime (fun z => starTest (a z) (s z) (v z) (t z)) input stepEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  let u := snd (encProd input encUnary) tipEnc
  have side (b : Bool) : ComputableInPolyTime (fun z => (List.range (a z).1.1.2.length).map
      (fun i => included (a z) (s z) (v z) (t z) (i,b))) input maskEnc :=
    listTabulate (length_list' ha.fst'.fst'.snd')
      (included_time (ha.comp p) (hs.comp p) (hv.comp p) (ht.comp p) ((snd _ _).prod (const b)))
  have chk := included_time (ha.comp q.fst') (hs.comp q.fst') (hv.comp q.fst') (ht.comp q.fst') u
  have atEdge := listGetDWithInput (link_time (ha.comp q.fst') (hv.comp q.fst') u) q.snd' false
  have f := anyWith (bool_and.comp (chk.prod atEdge)) id'
    (labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd'))
  exact ((side false).prod (side true)).prod (listTabulate (length_list' ha.fst'.snd') f)

theorem stars_time : FastTests stars := by
  let i := encProd requestEnc slotEnc
  let p := fst i encUnary
  let q := fst (encProd i encUnary) tipEnc
  have f := starTest_time q.fst'.fst' q.fst'.snd' q.snd' (snd _ _)
  have l := labels_time.comp (length_list' p.fst'.fst'.fst'.snd')
  have g := mapWithInput (f:=fun z : (Request × Slot) × ℕ => starTest z.1.1 z.1.2 z.2) l f
  exact flatMapWithInput (f:=fun (z : Request × Slot) v =>
    (labels z.1.1.1.2.length).map (starTest z.1 z.2 v))
      (range.comp (fst requestEnc slotEnc).fst'.fst'.fst'.fst') g

theorem addStars_time {T : Tests} (ht : FastTests T) : FastTests (addStars T) :=
  listAppend' stars_time ht

end Time
end ForestBCR.Poly.Deletion
