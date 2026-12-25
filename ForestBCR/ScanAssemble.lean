import ForestBCR.ChartTrace
import ForestBCR.ScanCatalog
import ForestBCR.PolyRayRegister

/-!
# From a rational path to the physical shortcut machine

Rows are in the common register order, even when the path belongs to
a different root. Inactive rows use the same artificial contact as
the geometric trace. All other coordinates come from the price tree
and the capped physical distance table.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime
open RayIndex Chart

def active (a : Request) (j i : Key) := RayIndex.before a i j && decide (i.1 = j.1)

def readPoint (a : Request) (r v : ℕ) (u : Anchor) :=
  point a u.1 u.2.1 r v u.2.2

def unused (y : Point) : Point :=
  (y.1+1,y.2.1,y.1+1+y.2.1+2)

def rowData (a : Request) (j : Key) (u : List Anchor) (i : Key) : Frame :=
  if active a j i then (rayAge a j.1 i.2,u.map (readPoint a j.1 (address a i.2)))
  else (1,u.map (fun v => unused (readPoint a j.1 (address a j.2) v)))

def assemble (a : Request) (b : Bool) (j : Key) (keys : List Key) (l : PathData) : TraceData :=
  let u := home (address a j.2) :: l.map Prod.snd
  let v : Profile := (l.map Prod.fst,u.map (fun x => level a x.1 x.2.1 j.1 x.2.2),
    keys.map (rowData a j u))
  ((b,v),keys.map (active a j),u,keys.map (fun i => address a i.2))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Bool}
    {r v : I → ℕ} {u : I → Anchor} {i j : I → Key}
    {x : I → List Anchor} {keys : I → List Key} {l : I → PathData}

theorem active_time (ha : ComputableInPolyTime a input requestEnc)
    (hj : ComputableInPolyTime j input keyEnc) (hi : ComputableInPolyTime i input keyEnc) :
    ComputableInPolyTime (fun z => active (a z) (j z) (i z)) input encBool :=
  bool_and.comp ((RayIndex.before_time ha hi hj).prod (hi.fst'.decide_eq' hj.fst'))

theorem readPoint_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hv : ComputableInPolyTime v input encUnary)
    (hu : ComputableInPolyTime u input anchorEnc) :
    ComputableInPolyTime (fun z => readPoint (a z) (r z) (v z) (u z)) input pointEnc :=
  point_time ha hu.fst' hu.snd'.fst' hr hv hu.snd'.snd'

theorem unused_time : ComputableInPolyTime unused pointEnc pointEnc := by
  let y := (id' (encIn:=pointEnc))
  have v := rat_add' y.fst' (const 1)
  exact v.prod (y.snd'.fst'.prod (rat_add' (rat_add' v y.snd'.fst') (const 2)))

theorem rowData_time (ha : ComputableInPolyTime a input requestEnc)
    (hj : ComputableInPolyTime j input keyEnc) (hx : ComputableInPolyTime x input (encList anchorEnc))
    (hi : ComputableInPolyTime i input keyEnc) :
    ComputableInPolyTime (fun z => rowData (a z) (j z) (x z) (i z)) input frameEnc := by
  let p := fst input anchorEnc
  let g := snd input anchorEnc
  have t := readPoint_time (ha.comp p) (hj.comp p).fst' ((address_time ha hi.snd').comp p) g
  have w := readPoint_time (ha.comp p) (hj.comp p).fst' ((address_time ha hj.snd').comp p) g
  have s := mapWithInput (f:=fun z => readPoint (a z) (j z).1 (address (a z) (i z).2)) hx t
  have e := mapWithInput (f:=fun z y => unused (readPoint (a z) (j z).1 (address (a z) (j z).2) y))
    hx (unused_time.comp w)
  exact (active_time ha hj hi).ite ((rayAge_time ha hj.fst' hi.snd').prod s) ((const 1).prod e)

theorem assemble_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hj : ComputableInPolyTime j input keyEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hl : ComputableInPolyTime l input pathEnc) :
    ComputableInPolyTime (fun z => assemble (a z) (b z) (j z) (keys z) (l z)) input traceEnc := by
  let p := fst input keyEnc
  let i := snd input keyEnc
  let q := fst input anchorEnc
  let g := snd input anchorEnc
  have v := address_time ha hj.snd'
  have u := (v.prod (v.prod (const (encOut:=encRat) 0))).cons'
    (mapWithInput (f:=fun _ x => x.2) hl (snd _ _).snd')
  have y := mapWithInput (f:=fun z (x : Anchor) => level (a z) x.1 x.2.1 (j z).1 x.2.2) u
    (level_time (ha.comp q) g.fst' g.snd'.fst' (hj.comp q).fst' g.snd'.snd')
  have t := mapWithInput (f:=fun z => rowData (a z) (j z)
    (home (address (a z) (j z).2) :: (l z).map Prod.snd)) hk
    (rowData_time (ha.comp p) (hj.comp p) (u.comp p) i)
  have f := mapWithInput (f:=fun z => active (a z) (j z)) hk (active_time (ha.comp p) (hj.comp p) i)
  have w := mapWithInput (f:=fun z (i : Key) => address (a z) i.2) hk (address_time (ha.comp p) i.snd')
  have e := mapWithInput (f:=fun _ x => x.1) hl (snd _ _).fst'
  exact (hb.prod (e.prod (y.prod t))).prod (f.prod (u.prod w))

end Time
end ForestBCR.Poly.Scan
