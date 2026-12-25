import ForestBCR.PolySix
import ForestBCR.PolyBidProof

/-!
# Binary deletion tests for a supplied list of purchased networks

Fix a network B. For each vertex, compute shortest links to that vertex
after setting the costs of B to zero. Order links by their additional
cost, keep those covered by the label's lifetime, and test every prefix
together with B. The network need not be a simple path. In particular
there is no need to specify which branches attach to a walk, where they
attach, or in which order.

This is a test generator for a given list of masks. Generating masks
from the restoration procedure is a separate task.
-/
namespace ForestBCR.Poly.Deletion.Spine
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Catalog := Request × Slot → List Mask
def Efficient (Q : Catalog) :=
  ComputableInPolyTime Q (encProd requestEnc slotEnc) (encList maskEnc)

def arm (a : Request) (b : Mask) (v : ℕ) (u : Tip) :=
  strip a b (spoke (discounted a b) (address a u) v)

def toll (a : Request) (b : Mask) (v : ℕ) (u : Tip) := score a.1.2 (arm a b v u)

def use (a : Request) (s : Slot) (b : Mask) (v : ℕ) (t u : Tip) :=
  (!(flagged s u) && same a (merge a.1.2.length b (arm a b v u)) (address a u) v) &&
    (decide (toll a b v u ≤ 1985/1000 * life a u) && decide (toll a b v u ≤ toll a b v t))

def test (a : Request) (s : Slot) (b : Mask) (v : ℕ) (t : Tip) : Step :=
  let ids := List.range a.1.1.2.length
  let f := use a s b v t
  ((ids.map fun i => f (i,false),ids.map fun i => f (i,true)),
    merge a.1.2.length b ((List.range a.1.2.length).map fun e =>
      (labels a.1.1.2.length).any fun u => f u && (arm a b v u).getD e false))

def atMask (a : Request) (s : Slot) (b : Mask) :=
  (List.range a.1.1.1.1).flatMap fun v =>
    (labels a.1.1.2.length).map (test a s b v)

def tests (Q : Catalog) : Tests :=
  fun z => (Q z).flatMap (atMask z.1 z.2)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {b : I → Mask} {v : I → ℕ} {u t : I → Tip}

theorem arm_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hv : ComputableInPolyTime v input encUnary)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => arm (a z) (b z) (v z) (u z)) input maskEnc :=
  strip_time ha hb (spoke_time (discounted_time ha hb) (address_time ha hu) hv)

theorem toll_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hv : ComputableInPolyTime v input encUnary)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => toll (a z) (b z) (v z) (u z)) input encRat :=
  score_time.comp (ha.fst'.snd'.prod (arm_time ha hb hv hu))

theorem use_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hv : ComputableInPolyTime v input encUnary)
    (ht : ComputableInPolyTime t input tipEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => use (a z) (s z) (b z) (v z) (t z) (u z)) input encBool := by
  have B := merge_time (length_list' ha.fst'.snd') hb (arm_time ha hb hv hu)
  have ok := bool_and.comp ((bool_not.comp (flagged_time hs hu)).prod
    (same_time ha B (address_time ha hu) hv))
  have x := toll_time ha hb hv hu
  have f := rat_le' x (rat_mul' (const (1985/1000)) (life_time ha hu))
  have g := rat_le' x (toll_time ha hb hv ht)
  exact bool_and.comp (ok.prod (bool_and.comp (f.prod g)))

theorem test_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hv : ComputableInPolyTime v input encUnary)
    (ht : ComputableInPolyTime t input tipEnc) :
    ComputableInPolyTime (fun z => test (a z) (s z) (b z) (v z) (t z)) input stepEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  let u := snd (encProd input encUnary) tipEnc
  have side (f : Bool) : ComputableInPolyTime (fun z => (List.range (a z).1.1.2.length).map
      (fun i => use (a z) (s z) (b z) (v z) (t z) (i,f))) input maskEnc :=
    listTabulate (length_list' ha.fst'.fst'.snd')
      (use_time (ha.comp p) (hs.comp p) (hb.comp p) (hv.comp p) (ht.comp p) ((snd _ _).prod (const f)))
  have chk := use_time (ha.comp q.fst') (hs.comp q.fst') (hb.comp q.fst') (hv.comp q.fst')
    (ht.comp q.fst') u
  have atEdge := listGetDWithInput (arm_time (ha.comp q.fst') (hb.comp q.fst') (hv.comp q.fst') u)
    q.snd' false
  have f := anyWith (bool_and.comp (chk.prod atEdge)) id'
    (labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd'))
  have len := length_list' ha.fst'.snd'
  exact ((side false).prod (side true)).prod (merge_time len hb (listTabulate len f))

theorem atMask_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => atMask (a z) (s z) (b z)) input (encList stepEnc) := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  have f := test_time (ha.comp q.fst') (hs.comp q.fst') (hb.comp q.fst') q.snd' (snd _ _)
  have l := labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd')
  have g := mapWithInput (f:=fun z : I × ℕ => test (a z.1) (s z.1) (b z.1) z.2) l f
  exact flatMapWithInput (f:=fun z v =>
    (labels (a z).1.1.2.length).map (test (a z) (s z) (b z) v))
      (range.comp ha.fst'.fst'.fst'.fst') g

theorem tests_time {Q : Catalog} (hq : Efficient Q) : FastTests (tests Q) := by
  unfold Efficient at hq
  unfold FastTests tests
  let p := fst (encProd requestEnc slotEnc) maskEnc
  exact flatMapWithInput (f:=fun (z : Request × Slot) b => atMask z.1 z.2 b) hq
    (atMask_time p.fst' p.snd' (snd _ _))

end Time
end ForestBCR.Poly.Deletion.Spine
