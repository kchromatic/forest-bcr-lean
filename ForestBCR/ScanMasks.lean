import ForestBCR.ScanCompile
import ForestBCR.SpineTasks

/-!
# Generating physical shortcut masks from sampled positions

An anchor is a pair of vertices and a rational interpolation parameter.
The two vertices may coincide. For any event the machine uses a shortest
path for its retained link or a shortest pair of links through its jump
label. It generates this network at every sample threshold and at one.
Rejected labels require no input branch data.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Anchor := ℕ × ℕ × ℚ
abbrev anchorEnc := encProd encUnary (encProd encUnary encRat)
abbrev Layout := List Anchor × List ℕ
abbrev layoutEnc := encProd (encList anchorEnc) (encList encUnary)
abbrev TraceData := (Bool × Profile) × Mask × Layout
abbrev traceEnc := encProd (encProd encBool profileEnc) (encProd maskEnc layoutEnc)

def anchor (l : Layout) (x : ℕ) := l.1.getD x (0,0,0)
def locate (l : Layout) (t : ℚ) (x : ℕ) :=
  let v := anchor l x
  if decide (t ≤ v.2.2) then v.2.1 else v.1

def single (a : Request) (l : Layout) (d : Input) (t : ℚ) (u : Test) : Mask :=
  let x := locate l t u.1
  let i := u.2.1 - 1
  let y := locate l t (land d i)
  let v := l.2.getD i 0
  if decide (u.2.1 = 0) then spoke a x (locate l t (u.1+1))
  else if u.2.2 then merge a.1.2.length (spoke a x v) (spoke a y v) else []

def physical (a : Request) (l : Layout) (d : Input) (t : ℚ) (events : List Test) :=
  (List.range a.1.2.length).map fun e => events.any fun u => (single a l d t u).getD e false

def thresholds (l : Layout) : Costs := 1 :: l.1.map (fun v => v.2.2)

def masks (a : Request) (v : TraceData) :=
  let d := compile v.1.1 v.1.2
  let l := v.2.2
  (thresholds l).map fun t => physical a l d t (run d v.2.1)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → Layout}
    {d : I → Input} {t : I → ℚ} {u : I → Test} {x : I → ℕ}
    {w : I → List Test} {v : I → TraceData}

theorem locate_time (hl : ComputableInPolyTime l input layoutEnc)
    (ht : ComputableInPolyTime t input encRat) (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => locate (l z) (t z) (x z)) input encUnary := by
  have v := listGetDWithInput hl.fst' hx (0,0,0)
  exact (rat_le' ht v.snd'.snd').ite v.snd'.fst' v.fst'

theorem single_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input layoutEnc) (hd : ComputableInPolyTime d input inputEnc)
    (ht : ComputableInPolyTime t input encRat) (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => single (a z) (l z) (d z) (t z) (u z)) input maskEnc := by
  have x := locate_time hl ht hu.fst'
  have i := unary_sub' hu.snd'.fst' (const 1)
  have y := locate_time hl ht (land_time hd i)
  have v := listGetDWithInput hl.snd' i 0
  have k := spoke_time ha x (locate_time hl ht (unary_add' hu.fst' (const 1)))
  have j := merge_time (length_list' ha.fst'.snd') (spoke_time ha x v) (spoke_time ha y v)
  exact (hu.snd'.fst'.decide_eq' (const 0)).ite k (hu.snd'.snd'.ite j (const []))

theorem physical_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input layoutEnc) (hd : ComputableInPolyTime d input inputEnc)
    (ht : ComputableInPolyTime t input encRat) (hw : ComputableInPolyTime w input testsEnc) :
    ComputableInPolyTime (fun z => physical (a z) (l z) (d z) (t z) (w z)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) testEnc
  let u := snd (encProd input encUnary) testEnc
  have y := single_time (ha.comp q.fst') (hl.comp q.fst') (hd.comp q.fst') (ht.comp q.fst') u
  have h := listGetDWithInput y q.snd' false
  exact listTabulate (length_list' ha.fst'.snd') (anyWith h id' (hw.comp p))

theorem thresholds_time (hl : ComputableInPolyTime l input layoutEnc) :
    ComputableInPolyTime (fun z => thresholds (l z)) input costsEnc :=
  (const 1).cons' (mapWithInput (f:=fun _ v => v.2.2) hl.fst' (snd input anchorEnc).snd'.snd')

theorem masks_time (ha : ComputableInPolyTime a input requestEnc)
    (hv : ComputableInPolyTime v input traceEnc) :
    ComputableInPolyTime (fun z => masks (a z) (v z)) input (encList maskEnc) := by
  let p := fst input encRat
  let t := snd input encRat
  have d := compile_time hv.fst'.fst' hv.fst'.snd'
  have e := run_time d hv.snd'.fst'
  have y := physical_time (ha.comp p) (hv.snd'.snd'.comp p) (d.comp p) t (e.comp p)
  exact mapWithInput (f:=fun z t =>
    let d := compile (v z).1.1 (v z).1.2
    physical (a z) (v z).2.2 d t (run d (v z).2.1)) (thresholds_time hv.snd'.snd') y

end Time
end ForestBCR.Poly.Scan
