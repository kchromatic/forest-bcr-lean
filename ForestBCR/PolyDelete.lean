import ForestBCR.PolyFour
import ForestBCR.PruningDelete

/-!
# A checked purchase loop for adaptive deletion tests

The state consists of two masks recording the deleted endpoint occurrences
and one mask recording the physical network purchased so far. The test
producer can depend on the input and the current state. It may return any
proposed deletion masks and network. The machine independently checks that
the new network represents every primary label in every phase and costs
strictly less than A times the newly deleted lifetime. These checks are
enough for a bound on the loss from all deletions together.

The loop requires no complexity assumption on the number of possible
networks or label sets. Each accepted proposal deletes another label and
there are at most twice as many labels as demands. The correctness of a
particular producer in finding a test when needed is a separate question.
-/
namespace ForestBCR.Poly.Deletion
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Step := Slot × Mask
abbrev stepEnc := encProd slotEnc maskEnc
abbrev Producer := Request × Step → Step
abbrev producerEnc := encProd requestEnc stepEnc
def Fast (P : Producer) := ComputableInPolyTime P producerEnc stepEnc

def labels (d : ℕ) : List Tip :=
  ((List.range d).map fun i => (i,false)) ++ ((List.range d).map fun i => (i,true))

def flagged (s : Slot) (u : Tip) :=
  (if u.2 then s.2 else s.1).getD u.1 false

def extend (a : Request) (s r : Step) : Step :=
  let d := a.1.1.2.length
  ((merge d s.1.1 r.1.1,merge d s.1.2 r.1.2),merge a.1.2.length s.2 r.2)

def covered (a : Request) (r : Step) (b : Mask) (u : Tip) :=
  !(primary a b u) || (labels a.1.1.2.length).any fun v =>
    (!(flagged r.1 v) && primary a b v) && same a r.2 (address a v) (address a u)

def represents (a : Request) (r : Step) :=
  (history a).all fun p => (labels a.1.1.2.length).all (covered a r p.1)

def life (a : Request) (u : Tip) : ℚ :=
  integralSum (clock a) fun b => if primary a b u then 1 else 0

def lost (a : Request) (s r : Slot) : ℚ :=
  ((labels a.1.1.2.length).map fun u =>
    if !(flagged s u) && flagged r u then life a u else 0).sum

def accept (a : Request) (s r : Step) :=
  represents a (extend a s r) &&
    decide (score a.1.2 r.2 < (1985/1000) * lost a s.1 r.1)

def advance (P : Producer) (a : Request) (s : Step) : Step :=
  let r := P (a,s)
  if accept a s r then extend a s r else s

def start : Step := (([],[]),[])
def finalState (P : Producer) (a : Request) := (advance P a)^[2*a.1.1.2.length] start

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {u : I → Tip}
    {s r : I → Step} {b : I → Mask} {P : Producer}

theorem labels_time : ComputableInPolyTime labels encUnary (encList tipEnc) := by
  have side (b : Bool) : ComputableInPolyTime (fun d => (List.range d).map (fun i => (i,b)))
      encUnary (encList tipEnc) := listTabulate id' ((snd _ _).prod (const b))
  exact (listAppend tipEnc).comp ((side false).prod (side true))

theorem flagged_time {w : I → Slot} (hw : ComputableInPolyTime w input slotEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => flagged (w z) (u z)) input encBool :=
  listGetDWithInput (hu.snd'.ite hw.snd' hw.fst') hu.fst' false

theorem extend_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input stepEnc) (hr : ComputableInPolyTime r input stepEnc) :
    ComputableInPolyTime (fun z => extend (a z) (s z) (r z)) input stepEnc := by
  have d := length_list' ha.fst'.fst'.snd'
  exact ((merge_time d hs.fst'.fst' hr.fst'.fst').prod
    (merge_time d hs.fst'.snd' hr.fst'.snd')).prod
      (merge_time (length_list' ha.fst'.snd') hs.snd' hr.snd')

theorem covered_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input stepEnc) (hb : ComputableInPolyTime b input maskEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => covered (a z) (r z) (b z) (u z)) input encBool := by
  let p := fst input tipEnc
  let v := snd input tipEnc
  have test := bool_and.comp ((bool_not.comp (flagged_time (hr.fst'.comp p) v)).prod
    (primary_time (ha.comp p) (hb.comp p) v))
  have conn := same_time (ha.comp p) (hr.snd'.comp p) (address_time (ha.comp p) v)
    ((address_time ha hu).comp p)
  have f := anyWith (bool_and.comp (test.prod conn)) id'
    (labels_time.comp (length_list' ha.fst'.fst'.snd'))
  exact bool_or.comp ((bool_not.comp (primary_time ha hb hu)).prod f)

theorem represents_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input stepEnc) :
    ComputableInPolyTime (fun z => represents (a z) (r z)) input encBool := by
  let p := fst input slotEnc
  let q := fst (encProd input slotEnc) tipEnc
  let u := snd (encProd input slotEnc) tipEnc
  have test := covered_time (ha.comp q.fst') (hr.comp q.fst') q.snd'.fst' u
  have f := allWith test id' (labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd'))
  exact allWith f id' (history_time.comp ha)

theorem life_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => life (a z) (u z)) input encRat := by
  let p := fst input maskEnc
  have test := primary_time (ha.comp p) (snd _ _) (hu.comp p)
  exact integralSum_time (f:=fun z b => if primary (a z) b (u z) then 1 else 0)
    (clock_time.comp ha) (test.ite (const 1) (const 0))

theorem lost_time {w y : I → Slot} (ha : ComputableInPolyTime a input requestEnc)
    (hw : ComputableInPolyTime w input slotEnc) (hy : ComputableInPolyTime y input slotEnc) :
    ComputableInPolyTime (fun z => lost (a z) (w z) (y z)) input encRat := by
  let p := fst input tipEnc
  let v := snd input tipEnc
  have test := bool_and.comp ((bool_not.comp (flagged_time (hw.comp p) v)).prod
    (flagged_time (hy.comp p) v))
  exact rat_sum.comp (mapWithInput
    (f:=fun z t => if !(flagged (w z) t) && flagged (y z) t then life (a z) t else 0)
    (labels_time.comp (length_list' ha.fst'.fst'.snd')) (test.ite (life_time (ha.comp p) v) (const 0)))

theorem accept_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input stepEnc) (hr : ComputableInPolyTime r input stepEnc) :
    ComputableInPolyTime (fun z => accept (a z) (s z) (r z)) input encBool := by
  have ht := represents_time ha (extend_time ha hs hr)
  have h := rat_mul' (const (1985/1000)) (lost_time ha hs.fst' hr.fst')
  exact bool_and.comp (ht.prod (rat_lt' (score_time.comp (ha.fst'.snd'.prod hr.snd')) h))

theorem advance_time (hp : Fast P) :
    ComputableInPolyTime (fun z : Request × Step => advance P z.1 z.2)
      (encProd requestEnc stepEnc) stepEnc := by
  let a := fst requestEnc stepEnc
  let s := snd requestEnc stepEnc
  have r := ComputableInPolyTime.comp hp (a.prod s)
  exact (accept_time a s r).ite (extend_time a s r) s

theorem finalState_time (hp : Fast P) :
    ComputableInPolyTime (finalState P) requestEnc stepEnc := by
  let a := id' (encIn := requestEnc)
  have d := length_list' a.fst'.fst'.snd'
  have m := length_list' a.fst'.snd'
  have n := unary_add' d d
  have h : ComputableInPolyTime (fun a : Request => 2 * a.1.1.2.length) requestEnc encUnary := by
    simpa only [two_mul] using n
  refine iterateWith_of_bounded_growth (step:=advance P) id' h (const start) (advance_time hp)
    ((((PolyBounded.const 18).mul d.polyBounded).add
      ((PolyBounded.const 3).mul m.polyBounded)).add (PolyBounded.const 3)) ?_
  intro a s
  simp only [advance]
  split
  · simp only [stepEnc,slotEnc,length_encProd,mask_length,extend,merge,List.length_map,List.length_range]
    omega
  · omega

end Time
end ForestBCR.Poly.Deletion
