import ForestBCR.ScanOrder
import ForestBCR.ChartStop

/-!
# Recording the actual first passages

For each retained or jumping step, store its final progress. On
retained steps the sign of the physical interpolation determines
the source, hence the unique directed arc in the path mask. The
first step ending strictly beyond a selector gives its port. A zero
code means that this step jumped over the selector.
-/

namespace ForestBCR.Poly.Scan
open Chart RayIndex Turing.MultiTapeTM ComputableInPolyTime

abbrev Mark := ℚ × ℕ
abbrev markEnc := encProd encRat encUnary
abbrev Log := List Mark
abbrev logEnc := encList markEnc

def origin (v w : Anchor) := if decide (v.2.2 < w.2.2) then v.1 else v.2.1
def port (a : Request) (s : Mask) (v w : Anchor) :=
  ArcOrder.first (Flow.oriented a) s (origin v w) + 1

def record (a : Request) (r i : ℕ) (s : Mask) (l : PathData) (d : Input) (u : Test) : Log :=
  let v := readAt i l u.1
  let w := readAt i l (u.1+1)
  let t := readAt i l (land d (u.2.1-1))
  if decide (u.2.1 = 0) then [((readPoint a r i w).1,port a s v w)]
  else if u.2.2 then [((readPoint a r i t).1,0)] else []

def report (a : Request) (r i : ℕ) (s : Mask) (l : PathData) (d : Input) (events : List Test) :=
  events.flatMap (record a r i s l d)

def log (a : Request) (b : Bool) (x : PathKey) (keys : List Key) (l : PathData) :=
  let v := assemble a b x.1 keys l
  let d := compile b v.1.2
  report a x.1.1 (address a x.1.2) x.2 l d (run d v.2.1)

def select (r : Log) (v : ℚ) : ℕ :=
  ((r.find? (fun x => decide (v < x.1))).getD (0,0)).2

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Bool}
    {r i : I → ℕ} {s : I → Mask} {l : I → PathData} {u : I → Test}
    {d : I → Input} {x : I → PathKey} {keys : I → List Key} {v w : I → Anchor}
    {events : I → List Test} {h : I → Log} {z : I → ℚ}

theorem port_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hv : ComputableInPolyTime v input anchorEnc)
    (hw : ComputableInPolyTime w input anchorEnc) :
    ComputableInPolyTime (fun z => port (a z) (s z) (v z) (w z)) input encUnary := by
  have y := (rat_lt' hv.snd'.snd' hw.snd'.snd').ite hv.fst' hv.snd'.fst'
  exact unary_add' (ArcOrder.first_time (Flow.oriented_time ha) hs y) (const 1)

theorem record_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hs : ComputableInPolyTime s input maskEnc) (hl : ComputableInPolyTime l input pathEnc)
    (hd : ComputableInPolyTime d input inputEnc) (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => record (a z) (r z) (i z) (s z) (l z) (d z) (u z)) input logEnc := by
  have v := readAt_time hi hl hu.fst'
  have w := readAt_time hi hl (unary_add' hu.fst' (const 1))
  have t := readAt_time hi hl (land_time hd (unary_sub' hu.snd'.fst' (const 1)))
  have k := (readPoint_time ha hr hi w).fst'.prod (port_time ha hs v w)
  have j := (readPoint_time ha hr hi t).fst'.prod (const (encOut:=encUnary) 0)
  exact (hu.snd'.fst'.decide_eq' (const 0)).ite (k.cons' (const []))
    (hu.snd'.snd'.ite (j.cons' (const [])) (const []))

theorem report_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hs : ComputableInPolyTime s input maskEnc) (hl : ComputableInPolyTime l input pathEnc)
    (hd : ComputableInPolyTime d input inputEnc) (he : ComputableInPolyTime events input testsEnc) :
    ComputableInPolyTime (fun z => report (a z) (r z) (i z) (s z) (l z) (d z) (events z))
      input logEnc := by
  let p := fst input testEnc
  exact flatMapWithInput (f:=fun z => record (a z) (r z) (i z) (s z) (l z) (d z)) he
    (record_time (ha.comp p) (hr.comp p) (hi.comp p) (hs.comp p) (hl.comp p) (hd.comp p) (snd _ _))

theorem log_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hx : ComputableInPolyTime x input pathKeyEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hl : ComputableInPolyTime l input pathEnc) :
    ComputableInPolyTime (fun z => log (a z) (b z) (x z) (keys z) (l z)) input logEnc := by
  have v := assemble_time ha hb hx.fst' hk hl
  have d := compile_time hb v.fst'.snd'
  exact report_time ha hx.fst'.fst' (address_time ha hx.fst'.snd') hx.snd' hl d (run_time d v.snd'.fst')

theorem select_time (hh : ComputableInPolyTime h input logEnc)
    (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun i => select (h i) (z i)) input encUnary := by
  let p := fst input markEnc
  let q := snd input markEnc
  have b := findWithInput (test:=fun i (x : Mark) => decide (z i < x.1)) hh (rat_lt' (hz.comp p) q.fst')
  exact (optionGetDWithInput b (const (0,0))).snd'

end Time
end ForestBCR.Poly.Scan
