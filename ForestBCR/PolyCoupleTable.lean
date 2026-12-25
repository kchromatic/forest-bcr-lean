import ForestBCR.PolyCoupleSplit

/-!
# Binary machine converting a sparse transport table to physical groups

Each atom row gives its terminal flag, label, mass, height, and the
outgoing transfer amounts. The machine selects the supported entries,
orders them by child height, computes a common integral unit, and
applies the sparse splitting procedure. No support order, denominator
bound or group count is an input.
-/
namespace ForestBCR.Poly.Couple
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Atom := (Bool × ℕ) × (ℚ × ℚ) × Costs
abbrev atomEnc := encProd (encProd encBool encUnary) (encProd (encProd encRat encRat) costsEnc)
abbrev Matrix := List Atom
abbrev matrixEnc := encList atomEnc

def row (t : Matrix) (i : ℕ) := t.getD i ((false,0),(0,0),[])
def nodes (t : Matrix) := (List.range t.length).filter fun i => decide (0 < (row t i).2.1.1)
def terminals (t : Matrix) := (nodes t).filter fun i => (row t i).1.1
def pay (t : Matrix) (e : ℕ × ℕ) := (row t e.1).2.2.getD e.2 0
def descending (t : Matrix) (e f : ℕ × ℕ) := (row t f.2).2.1.2 ≤ (row t e.2).2.1.2
instance (t : Matrix) : DecidableRel (descending t) := fun _ _ => inferInstanceAs (Decidable (_ ≤ (_:ℚ)))
def pairs (t : Matrix) : Links :=
  (((nodes t).product (nodes t)).filter fun e => decide (0 < pay t e)).insertionSort (descending t)
def rivals (t : Matrix) (i : ℕ) :=
  (nodes t).filter fun j => decide ((row t j).1.2 = (row t i).1.2)
def amounts (t : Matrix) :=
  ((nodes t).map fun i => (row t i).2.1.1) ++ (pairs t).map (pay t)
def scale (t : Matrix) := denom (amounts t)
def initial (t : Matrix) (i : ℕ) : Group := ([i],integral (scale t) (row t i).2.1.1)
def instruction (t : Matrix) (e : ℕ × ℕ) : Edge :=
  ((e,rivals t e.2),integral (scale t) (pay t e))
def split (t : Matrix) : Groups :=
  cascade ((terminals t).map (initial t)) ((pairs t).map (instruction t))

section Time
variable {I : Type} {input : I ↪ List Bool} {t : I → Matrix} {i : I → ℕ} {e : I → ℕ × ℕ}

theorem row_time (ht : ComputableInPolyTime t input matrixEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => row (t z) (i z)) input atomEnc :=
  listGetDWithInput ht hi ((false,0),(0,0),[])

theorem nodes_time (ht : ComputableInPolyTime t input matrixEnc) :
    ComputableInPolyTime (fun z => nodes (t z)) input nodesEnc := by
  let p := fst input encUnary
  exact filterWith (rat_lt' (const 0) (row_time (ht.comp p) (snd _ _)).snd'.fst'.fst') id'
    (range.comp (length_list' ht))

theorem terminals_time (ht : ComputableInPolyTime t input matrixEnc) :
    ComputableInPolyTime (fun z => terminals (t z)) input nodesEnc :=
  filterWith (row_time (ht.comp (fst _ _)) (snd _ _)).fst'.fst' id' (nodes_time ht)

theorem pay_time (ht : ComputableInPolyTime t input matrixEnc)
    (he : ComputableInPolyTime e input linkEnc) :
    ComputableInPolyTime (fun z => pay (t z) (e z)) input encRat :=
  listGetDWithInput (row_time ht he.fst').snd'.snd' he.snd' 0

theorem pairs_time (ht : ComputableInPolyTime t input matrixEnc) :
    ComputableInPolyTime (fun z => pairs (t z)) input linksEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  have l := nodes_time ht
  have f := mapWithInput (f:=fun z : I × ℕ => (z.2,·)) (l.comp p) (q.snd'.prod (snd _ _))
  have g := flatMapWithInput (f:=fun z r => (nodes (t z)).map (r,·)) l f
  have k := filterWith (rat_lt' (const 0) (pay_time (ht.comp (fst input linkEnc)) (snd _ _))) id' g
  let a := fst (encProd input linkEnc) linkEnc
  let b := snd (encProd input linkEnc) linkEnc
  exact insertionSortWithInput (r:=fun z => descending (t z)) k
    (rat_le' (row_time (ht.comp a.fst') b.snd').snd'.fst'.snd'
      (row_time (ht.comp a.fst') a.snd'.snd').snd'.fst'.snd')

theorem rivals_time (ht : ComputableInPolyTime t input matrixEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => rivals (t z) (i z)) input nodesEnc := by
  let p := fst input encUnary
  have h := (row_time (ht.comp p) (snd _ _)).fst'.snd'
  exact filterWith (h.decide_eq' ((row_time ht hi).fst'.snd'.comp p)) id' (nodes_time ht)

theorem scale_time (ht : ComputableInPolyTime t input matrixEnc) :
    ComputableInPolyTime (fun z => scale (t z)) input encNat := by
  have f := mapWithInput (f:=fun z i => (row (t z) i).2.1.1) (nodes_time ht)
    (row_time (ht.comp (fst _ _)) (snd _ _)).snd'.fst'.fst'
  have h := mapWithInput (f:=fun z => pay (t z)) (pairs_time ht)
    (pay_time (ht.comp (fst _ _)) (snd _ _))
  exact denom_time.comp (listAppend' f h)

theorem integral_time {D : I → ℕ} {u : I → ℚ} (hD : ComputableInPolyTime D input encNat)
    (hu : ComputableInPolyTime u input encRat) :
    ComputableInPolyTime (fun z => integral (D z) (u z)) input encNat :=
  binary_mul.comp ((intBin_natAbs.comp (rat_num.comp hu)).prod (binary_div' hD (rat_den.comp hu)))

theorem split_time : ComputableInPolyTime split matrixEnc groupsEnc := by
  let t := id' (encIn:=matrixEnc)
  let p := fst matrixEnc encUnary
  let i := snd matrixEnc encUnary
  let q := fst matrixEnc linkEnc
  let e := snd matrixEnc linkEnc
  have f := (i.cons' (const [])).prod (integral_time (scale_time p) (row_time p i).snd'.fst'.fst')
  have h := (e.prod (rivals_time q e.snd')).prod (integral_time (scale_time q) (pay_time q e))
  exact cascade_time (mapWithInput (f:=initial) (terminals_time t) f)
    (mapWithInput (f:=instruction) (pairs_time t) h)

end Time
end ForestBCR.Poly.Couple
