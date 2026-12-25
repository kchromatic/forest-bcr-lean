import ForestBCR.PolySeven

/-!
# A binary machine for the deterministic shortcut scan

There is one row per potentially earlier label. A row gives the last
contact index, coverage bits, eligibility bits and signed local jump
scores. Global inputs are the multiplier for a covering label, the
overall potential coefficient and the raw excesses of the cells.
At most one row is deleted or one cell advanced in each iteration.
Only the cursor, pending bits and reverse list of events are retained.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Item := ℕ × Mask × Mask × Costs
abbrev itemEnc := encProd encUnary (encProd maskEnc (encProd maskEnc costsEnc))
abbrev Input := ((ℚ × ℚ) × Costs) × List Item
abbrev inputEnc := encProd (encProd (encProd encRat encRat) costsEnc) (encList itemEnc)
abbrev State := (ℕ × Mask) × List Test
abbrev stateEnc := encProd (encProd encUnary maskEnc) testsEnc

def row (a : Input) (i : ℕ) := a.2.getD i (0,[],[],[])
def choices (a : Input) (s : Mask) (x : ℕ) :=
  (List.range a.2.length).filter fun i => s.getD i false && (row a i).2.2.1.getD x false
def factor (a : Input) (s : Mask) (t i : ℕ) :=
  if s.getD i false && (row a i).2.1.getD t false then a.1.1.1 else 1
def piece (a : Input) (s : Mask) (t : ℕ) :=
  ((List.range a.2.length).map (factor a s t)).prod * a.1.2.getD t 0
def potential (a : Input) (s : Mask) (x : ℕ) :=
  a.1.1.2 * ((List.range a.1.2.length).map fun t =>
    if decide (x ≤ t) then piece a s t else 0).sum
def land (a : Input) (i : ℕ) := min (row a i).1 a.1.2.length
def accept (a : Input) (s : Mask) (x i : ℕ) :=
  decide ((row a i).2.2.2.getD x 0 + potential a (s.set i false) (land a i) ≤
    potential a s x)

def step (a : Input) (z : State) : State :=
  let x := z.1.1
  let s := z.1.2
  let l := choices a s x
  let i := l.getD 0 0
  let jump := accept a s x i
  if decide (x < a.1.2.length) then
    if decide (0 < l.length) then
      ((if jump then land a i else x, s.set i false), (x, i+1, jump) :: z.2)
    else ((x+1,s),(x,0,false)::z.2)
  else z

def run (a : Input) (s : Mask) :=
  ((step a)^[a.1.2.length + a.2.length] ((0,s),[])).2.reverse

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Input} {s : I → Mask}
    {x t i : I → ℕ}

theorem row_time (ha : ComputableInPolyTime a input inputEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => row (a z) (i z)) input itemEnc :=
  listGetDWithInput ha.snd' hi (0,[],[],[])

theorem choices_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => choices (a z) (s z) (x z)) input (encList encUnary) := by
  let p := fst input encUnary
  let j := snd input encUnary
  have y := listGetDWithInput (hs.comp p) j false
  have b := listGetDWithInput (row_time (ha.comp p) j).snd'.snd'.fst' (hx.comp p) false
  exact filterWith (bool_and.comp (y.prod b)) id' (range.comp (length_list' ha.snd'))

theorem factor_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) (ht : ComputableInPolyTime t input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => factor (a z) (s z) (t z) (i z)) input encRat := by
  have y := listGetDWithInput hs hi false
  have b := listGetDWithInput (row_time ha hi).snd'.fst' ht false
  exact (bool_and.comp (y.prod b)).ite ha.fst'.fst'.fst' (const 1)

theorem piece_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun z => piece (a z) (s z) (t z)) input encRat := by
  let p := fst input encUnary
  have y := factor_time (ha.comp p) (hs.comp p) (ht.comp p) (snd _ _)
  exact rat_mul' (rat_prod.comp (listTabulate (length_list' ha.snd') y))
    (listGetDWithInput ha.fst'.snd' ht 0)

theorem potential_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => potential (a z) (s z) (x z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have f := (unary_le' (hx.comp p) j).ite (piece_time (ha.comp p) (hs.comp p) j) (const 0)
  exact rat_mul' ha.fst'.fst'.snd' (rat_sum.comp (listTabulate (length_list' ha.fst'.snd') f))

theorem land_time (ha : ComputableInPolyTime a input inputEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => land (a z) (i z)) input encUnary :=
  unary_min.comp ((row_time ha hi).fst'.prod (length_list' ha.fst'.snd'))

theorem accept_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hx : ComputableInPolyTime x input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => accept (a z) (s z) (x z) (i z)) input encBool := by
  have score := listGetDWithInput (row_time ha hi).snd'.snd'.snd' hx 0
  have next := potential_time ha (listSetWithInput encBool hs hi (const false)) (land_time ha hi)
  exact rat_le' (rat_add' score next) (potential_time ha hs hx)


theorem step_time : ComputableInPolyTime (fun z : Input × State => step z.1 z.2)
    (encProd inputEnc stateEnc) stateEnc := by
  let a := fst inputEnc stateEnc
  let z := snd inputEnc stateEnc
  let x := z.fst'.fst'
  let s := z.fst'.snd'
  have l := choices_time a s x
  have i := listGetDWithInput l (const 0) 0
  have jump := accept_time a s x i
  have test := unary_lt' x (length_list' a.fst'.snd')
  have next := jump.ite (land_time a i) x
  have bit := listSetWithInput encBool s i (const false)
  have inspect := (x.prod ((unary_add' i (const 1)).prod jump)).cons' z.snd'
  have stay := (x.prod ((const 0).prod (const false))).cons' z.snd'
  exact test.ite ((unary_lt' (const 0) (length_list' l)).ite ((next.prod bit).prod inspect)
    (((unary_add' x (const 1)).prod s).prod stay)) z

lemma first_lt (a : Input) (s : Mask) (x : ℕ) (h : 0 < (choices a s x).length) :
    (choices a s x).getD 0 0 < a.2.length := by
  have hm : (choices a s x).getD 0 0 ∈ choices a s x := by
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem _
  exact List.mem_range.mp (List.mem_filter.mp hm).1

lemma step_bound (a : Input) (z : State) :
    (stateEnc (step a z)).length ≤
      (stateEnc z).length + (16 * (a.1.2.length + a.2.length) + 32) := by
  have hu (n : ℕ) : (encUnary n).length = n := List.length_replicate (a:=true)
  have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> decide
  simp only [step,decide_eq_true_eq]
  split
  · rename_i h
    split
    · rename_i hp
      have hi := first_lt _ _ _ hp
      have hl : land a ((choices a z.1.2 z.1.1).getD 0 0) ≤ a.1.2.length := min_le_right ..
      simp only [stateEnc,testsEnc,testEnc,tipEnc,length_encProd,encList_cons,List.length_append,
        length_delimit,hu,hb,mask_length,List.length_set]
      split <;> omega
    · simp only [stateEnc,testsEnc,testEnc,tipEnc,length_encProd,encList_cons,List.length_append,
        length_delimit,hu,hb,mask_length]
      omega
  · omega

theorem run_time (ha : ComputableInPolyTime a input inputEnc)
    (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun z => run (a z) (s z)) input testsEnc := by
  have h := unary_add' (length_list' ha.fst'.snd') (length_list' ha.snd')
  have f := iterateWith_of_bounded_growth (step:=step) ha h
    (((const 0).prod hs).prod (const [])) step_time
    (((PolyBounded.const 16).mul h.polyBounded).add (PolyBounded.const 32))
    (fun z => step_bound (a z))
  exact (listReverse testEnc).comp f.snd'

end Time
end ForestBCR.Poly.Scan
