import ForestBCR.PolyCoupleMachine
import ForestBCR.PolyGroupTasks
import ForestBCR.ScanChain

/-!
# Physical purchases from weighted atoms and their walks

The sparse matching table determines the groups. Alongside each row
we store the root and label, an owner flag, the paired owner edge
mask, and the walk's rational contact points for a ray. All walks
in one group are rounded at a common threshold. All possible masks
are tested, and the cheapest union is used for this group.
-/
namespace ForestBCR.Poly.Bundle
open Turing.MultiTapeTM ComputableInPolyTime Couple Scan

abbrev Meta := (ℕ × Tip) × Bool × Mask × List Anchor
abbrev metaEnc := encProd RayIndex.keyEnc (encProd encBool (encProd maskEnc walkEnc))
abbrev Directory := List Meta
abbrev dirEnc := encList metaEnc
abbrev Input := Matrix × Directory
abbrev inputEnc := encProd matrixEnc dirEnc

def entry (w : Directory) (i : ℕ) := w.getD i ((0,0,false),false,[],[])

def marked (w : Directory) (l : Nodes) (u : Tip) :=
  l.any fun i => !(entry w i).2.1 && decide ((entry w i).1.2 = u)

def bits (d : ℕ) (w : Directory) (l : Nodes) (b : Bool) :=
  (List.range d).map fun i => marked w l (i,b)

def groupLabels (d : ℕ) (w : Directory) (l : Nodes) := (bits d w l false,bits d w l true)

def leader (t : Matrix) (l : Nodes) :=
  (l.filter (fun i => (row t i).1.1)).getD 0 0

def ticks (w : Directory) (l : Nodes) :=
  (l.flatMap fun i => ((entry w i).2.2.2.map fun y => y.2.2)).filter
    (fun q => decide (0 < q) && decide (q ≤ 1))

def purchase (a : Request) (v : Meta) (z : ℚ) : Mask :=
  if v.2.1 then v.2.2.1 else walk a v.2.2.2 z

def unionAt (a : Request) (w : Directory) (l : Nodes) (z : ℚ) : Mask :=
  (List.range a.1.2.length).map fun e =>
    l.any fun i => (purchase a (entry w i) z).getD e false

def cheapest (a : Request) (w : Directory) (l : Nodes) : Mask :=
  champion a.1.2 (unionAt a w l 1) ((ticks w l).map (unionAt a w l))

def package (a : Request) (v : Input) (i : ℕ) : RayChoice.Item :=
  let d := a.1.1.2.length
  let g := (Couple.split v.1).getD i ([],0)
  let m := entry v.2 (leader v.1 g.1)
  let block := if m.2.1 then m.1.2.1 else d + i
  (((m.1.1,block),groupLabels d v.2 g.1),cheapest a v.2 g.1,(g.2:ℚ)/scale v.1)

def groups (a : Request) (v : Input) : RayChoice.Family :=
  (List.range (Couple.split v.1).length).map (package a v)

section Time
variable {I : Type} {input : I ↪ List Bool} {v : I → Input} {a : I → Request}
    {w : I → Directory} {t : I → Matrix} {l : I → Nodes} {i d : I → ℕ} {u : I → Tip}
    {x : I → Meta} {z : I → ℚ}

theorem entry_time (hw : ComputableInPolyTime w input dirEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => entry (w z) (i z)) input metaEnc :=
  listGetDWithInput hw hi ((0,0,false),false,[],[])

theorem marked_time (hw : ComputableInPolyTime w input dirEnc)
    (hl : ComputableInPolyTime l input nodesEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => marked (w z) (l z) (u z)) input encBool := by
  let p := fst input encUnary
  have v := entry_time (hw.comp p) (snd _ _)
  have f := (bool_not.comp v.snd'.fst').prod (v.fst'.snd'.decide_eq' (hu.comp p))
  exact anyWith (bool_and.comp f) id' hl

theorem bits_time (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input dirEnc) (hl : ComputableInPolyTime l input nodesEnc)
    (b : Bool) : ComputableInPolyTime (fun z => bits (d z) (w z) (l z) b) input maskEnc := by
  let p := fst input encUnary
  exact listTabulate (g:=fun z i => marked (w z) (l z) (i,b)) hd
    (marked_time (hw.comp p) (hl.comp p) ((snd _ _).prod (const b)))

theorem leader_time (ht : ComputableInPolyTime t input matrixEnc)
    (hl : ComputableInPolyTime l input nodesEnc) :
    ComputableInPolyTime (fun z => leader (t z) (l z)) input encUnary :=
  listGetDWithInput (filterWith (row_time (ht.comp (fst _ _)) (snd _ _)).fst'.fst' id' hl)
    (const 0) 0

theorem ticks_time (hw : ComputableInPolyTime w input dirEnc)
    (hl : ComputableInPolyTime l input nodesEnc) :
    ComputableInPolyTime (fun z => ticks (w z) (l z)) input costsEnc := by
  let p := fst input encUnary
  let x := snd input encRat
  have h := bool_and.comp ((rat_lt' (const 0) x).prod (rat_le' x (const 1)))
  have f := mapWithInput (f:=fun _ (v : Anchor) => v.2.2)
    (entry_time (hw.comp p) (snd _ _)).snd'.snd'.snd' (snd _ _).snd'.snd'
  exact filterWith h id' (flatMapWithInput
    (f:=fun z i => ((entry (w z) i).2.2.2.map fun y => y.2.2)) hl f)

theorem purchase_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input metaEnc) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun y => purchase (a y) (x y) (z y)) input maskEnc :=
  hx.snd'.fst'.ite hx.snd'.snd'.fst' (walk_time ha hx.snd'.snd'.snd' hz)

theorem unionAt_time (ha : ComputableInPolyTime a input requestEnc)
    (hw : ComputableInPolyTime w input dirEnc) (hl : ComputableInPolyTime l input nodesEnc)
    (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun y => unionAt (a y) (w y) (l y) (z y)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  have m := entry_time (hw.comp q.fst') (snd _ _)
  have f := purchase_time (ha.comp q.fst') m (hz.comp q.fst')
  exact listTabulate (length_list' ha.fst'.snd')
    (anyWith (listGetDWithInput f q.snd' false) id' (hl.comp p))

theorem cheapest_time (ha : ComputableInPolyTime a input requestEnc)
    (hw : ComputableInPolyTime w input dirEnc) (hl : ComputableInPolyTime l input nodesEnc) :
    ComputableInPolyTime (fun z => cheapest (a z) (w z) (l z)) input maskEnc := by
  let p := fst input encRat
  have f := unionAt_time (ha.comp p) (hw.comp p) (hl.comp p) (snd _ _)
  exact champion_time ha.fst'.snd' (unionAt_time ha hw hl (const 1))
    (mapWithInput (f:=fun z => unionAt (a z) (w z) (l z)) (ticks_time hw hl) f)

theorem package_time (ha : ComputableInPolyTime a input requestEnc)
    (hv : ComputableInPolyTime v input inputEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => package (a z) (v z) (i z)) input RayChoice.itemEnc := by
  have d := length_list' ha.fst'.fst'.snd'
  have g := listGetDWithInput (split_time.comp hv.fst') hi ([],0)
  have m := entry_time hv.snd' (leader_time hv.fst' g.fst')
  have b := m.snd'.fst'.ite m.fst'.snd'.fst' (unary_add' d hi)
  have k := (bits_time d hv.snd' g.fst' false).prod (bits_time d hv.snd' g.fst' true)
  have w := rat_div' (rat_natCast.comp g.snd') (rat_natCast.comp (scale_time hv.fst'))
  exact ((m.fst'.fst'.prod b).prod k).prod ((cheapest_time ha hv.snd' g.fst').prod w)

theorem groups_time (ha : ComputableInPolyTime a input requestEnc)
    (hv : ComputableInPolyTime v input inputEnc) :
    ComputableInPolyTime (fun z => groups (a z) (v z)) input RayChoice.familyEnc := by
  let p := fst input encUnary
  exact listTabulate (g:=fun z => package (a z) (v z))
    (length_list' (split_time.comp hv.fst')) (package_time (ha.comp p) (hv.comp p) (snd _ _))

end Time

abbrev Builder := Request × Slot → Input
def Fast (Q : Builder) := ComputableInPolyTime Q (encProd requestEnc slotEnc) inputEnc
def family (Q : Builder) : RayChoice.Builder := fun z => groups z.1 (Q z)
theorem family_time {Q : Builder} (hq : Fast Q) : RayChoice.Fast (family Q) :=
  groups_time (fst _ _) hq

end ForestBCR.Poly.Bundle
