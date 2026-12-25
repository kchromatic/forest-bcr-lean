import ForestBCR.PolyBundleEncode

/-!
# The matching table of one offset

The two lists enumerate positive paired owners and positive ray tags.
A row stores the physical data, label number, mass, height and conditional
transfers into the rays. The binary machine derives each ray's paid and
free masses. Only paid rays have incoming transfers, and these occupy the
first columns of the matrix. Missing entries in the other columns are
read as zero.
-/
namespace ForestBCR.Poly.Ledger
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Source := (Bundle.Meta × ℕ) × (ℚ × ℚ) × Costs
abbrev sourceEnc := encProd (encProd Bundle.metaEnc encUnary)
  (encProd (encProd encRat encRat) costsEnc)
abbrev Bank := List Source
abbrev bankEnc := encList sourceEnc
abbrev Data := Bank × Bank
abbrev dataEnc := encProd bankEnc bankEnc

def terminal (l : Bank) (i : ℕ) : Source :=
  l.getD i ((((0,0,false),false,[],[]),0),(0,0),[])

def subtotal (w : Bank) (j : ℕ) := (w.map fun y => y.2.1.1 * y.2.2.getD j 0).sum
def paid (w : Data) (i : ℕ) := subtotal w.1 i + subtotal w.2 i

def atom (v : Source) (b : Bool) (x : ℚ) : Couple.Atom :=
  ((b,v.1.2),(x,v.2.1.2),v.2.2.map (x * ·))

def ray (w : Data) (b : Bool) (i : ℕ) :=
  let v := terminal w.2 i
  let z := paid w i
  atom v b (if b then v.2.1.1 - z else z)

def rows (w : Data) (b : Bool) := (List.range w.2.length).map (ray w b)

def owner (v : Source) := atom v true v.2.1.1

def matrix (w : Data) : Couple.Matrix := rows w false ++ (rows w true ++ w.1.map owner)

def directory (w : Data) : Bundle.Directory :=
  let r := w.2.map fun y => y.1.1
  r ++ (r ++ w.1.map fun y => y.1.1)

def assemble (w : Data) : Bundle.Input := (matrix w,directory w)

section Time
variable {I : Type} {input : I ↪ List Bool} {v : I → Source} {w : I → Data}
    {l : I → Bank} {i : I → ℕ} {x : I → ℚ}

theorem terminal_time (hl : ComputableInPolyTime l input bankEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => terminal (l z) (i z)) input sourceEnc :=
  listGetDWithInput hl hi ((((0,0,false),false,[],[]),0),(0,0),[])

theorem subtotal_time (hl : ComputableInPolyTime l input bankEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => subtotal (l z) (i z)) input encRat := by
  let p := fst input sourceEnc
  let y := snd input sourceEnc
  exact rat_sum.comp (mapWithInput (f:=fun z (y : Source) => y.2.1.1 * y.2.2.getD (i z) 0)
    hl (rat_mul' y.snd'.fst'.fst' (listGetDWithInput y.snd'.snd' (hi.comp p) 0)))

theorem paid_time (hw : ComputableInPolyTime w input dataEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => paid (w z) (i z)) input encRat :=
  rat_add' (subtotal_time hw.fst' hi) (subtotal_time hw.snd' hi)

theorem atom_time (hv : ComputableInPolyTime v input sourceEnc) (b : Bool)
    (hx : ComputableInPolyTime x input encRat) :
    ComputableInPolyTime (fun z => atom (v z) b (x z)) input Couple.atomEnc := by
  have g := mapWithInput (f:=fun z => (x z * ·)) hv.snd'.snd'
    (rat_mul' (hx.comp (fst _ _)) (snd _ _))
  exact ((const b).prod hv.fst'.snd').prod ((hx.prod hv.snd'.fst'.snd').prod g)

theorem ray_time (hw : ComputableInPolyTime w input dataEnc) (b : Bool)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => ray (w z) b (i z)) input Couple.atomEnc := by
  have v := terminal_time hw.snd' hi
  have q := paid_time hw hi
  exact atom_time v b ((const (encOut:=encBool) b).ite (rat_sub' v.snd'.fst'.fst' q) q)

theorem rows_time (hw : ComputableInPolyTime w input dataEnc) (b : Bool) :
    ComputableInPolyTime (fun z => rows (w z) b) input Couple.matrixEnc :=
  listTabulate (g:=fun z => ray (w z) b) (length_list' hw.snd')
    (ray_time (hw.comp (fst _ _)) b (snd _ _))

theorem assemble_time : ComputableInPolyTime assemble dataEnc Bundle.inputEnc := by
  let w := id' (encIn:=dataEnc)
  let v := id' (encIn:=sourceEnc)
  have f := map (atom_time v true v.snd'.fst'.fst')
  have M := listAppend' (rows_time w false) (listAppend' (rows_time w true) (f.comp w.fst'))
  have h := map v.fst'.fst'
  have r := h.comp w.snd'
  exact M.prod (listAppend' r (listAppend' r (h.comp w.fst')))

end Time

abbrev Builder := Request × Slot → Data
def Fast (Q : Builder) := ComputableInPolyTime Q (encProd requestEnc slotEnc) dataEnc
def family (Q : Builder) : RayChoice.Builder := Bundle.family (assemble ∘ Q)
theorem family_time {Q : Builder} (hq : Fast Q) : RayChoice.Fast (family Q) :=
  Bundle.family_time (assemble_time.comp hq)

end ForestBCR.Poly.Ledger
