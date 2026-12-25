import ForestBCR.PolyTripleScore

/-!
# The polynomial-time greedy triple machine

At every step we recompute the available triples from scratch, discarding
any that share a demand with a previously chosen triple. The state contains
only the triples already chosen. Its increase per step is bounded by the
size of one triple in the original candidate list, even on invalid inputs.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def overlap (v u : Test) :=
  (decide (u.1 = v.1) || decide (u.2.1 = v.1)) ||
    (decide (u.1 = v.2.1) || decide (u.2.1 = v.2.1))

def before (u v : Test) :=
  decide (u.1 < v.1) || (decide (u.1 = v.1) &&
    (decide (u.2.1 < v.2.1) || (decide (u.2.1 = v.2.1) && (!u.2.2 && v.2.2))))

def defeats (a : Request) (u v : Test) :=
  decide (profit a v < profit a u) ||
    (decide (profit a v = profit a u) && !(before v u))

def available (a : Request) (r : List Test) :=
  (candidates a).filter fun u => r.all fun v => !(overlap v u)

def winners (a : Request) (s : List Test) :=
  s.filter fun u => s.all (defeats a u)

def firstWin (a : Request) (s : List Test) :=
  (winners a s).getD 0 (0,0,false)

def takeOne (a : Request) (r : List Test) :=
  let s := available a r
  let u := firstWin a s
  if decide (0 < (winners a s).length) && decide (0 < profit a u) then u :: r else r

def chosen (a : Request) := (takeOne a)^[(candidates a).length] []

def purchase3 (a : Request) : Mask :=
  (List.range a.1.2.length).map fun e => (chosen a).any fun u =>
    (triplePath a u).getD e false

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {u v : I → Test}
    {s : I → List Test}

theorem overlap_time (hv : ComputableInPolyTime v input testEnc)
    (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => overlap (v z) (u z)) input encBool := by
  have x := bool_or.comp ((hu.fst'.decide_eq' hv.fst').prod (hu.snd'.fst'.decide_eq' hv.fst'))
  have y := bool_or.comp ((hu.fst'.decide_eq' hv.snd'.fst').prod
    (hu.snd'.fst'.decide_eq' hv.snd'.fst'))
  exact bool_or.comp (x.prod y)

theorem before_time (hu : ComputableInPolyTime u input testEnc)
    (hv : ComputableInPolyTime v input testEnc) :
    ComputableInPolyTime (fun z => before (u z) (v z)) input encBool := by
  have e := bool_and.comp ((bool_not.comp hu.snd'.snd').prod hv.snd'.snd')
  have z := bool_or.comp ((unary_lt' hu.snd'.fst' hv.snd'.fst').prod
    (bool_and.comp ((hu.snd'.fst'.decide_eq' hv.snd'.fst').prod e)))
  exact bool_or.comp ((unary_lt' hu.fst' hv.fst').prod
    (bool_and.comp ((hu.fst'.decide_eq' hv.fst').prod z)))

theorem defeats_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input testEnc) (hv : ComputableInPolyTime v input testEnc) :
    ComputableInPolyTime (fun z => defeats (a z) (u z) (v z)) input encBool := by
  have x := profit_time ha hu
  have y := profit_time ha hv
  exact bool_or.comp ((rat_lt' y x).prod (bool_and.comp ((y.decide_eq' x).prod
    (bool_not.comp (before_time hv hu)))))

theorem available_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input testsEnc) :
    ComputableInPolyTime (fun z => available (a z) (s z)) input testsEnc := by
  let p := fst input testEnc
  let q := fst (encProd input testEnc) testEnc
  let j := snd (encProd input testEnc) testEnc
  have chk := bool_not.comp (overlap_time j q.snd')
  exact filterWithInput (test := fun z u => (s z).all fun v => !(overlap v u))
    (candidates_time.comp ha) (allWith chk id' (hs.comp p))

theorem winners_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input testsEnc) :
    ComputableInPolyTime (fun z => winners (a z) (s z)) input testsEnc := by
  let p := fst input testEnc
  let q := fst (encProd input testEnc) testEnc
  let j := snd (encProd input testEnc) testEnc
  have chk := defeats_time (ha.comp q.fst') q.snd' j
  exact filterWithInput (test := fun z u => (s z).all (defeats (a z) u))
    hs (allWith chk id' (hs.comp p))

theorem takeOne_time : ComputableInPolyTime (fun x : Request × List Test => takeOne x.1 x.2)
    (encProd requestEnc testsEnc) testsEnc := by
  let p := fst requestEnc testsEnc
  let r := snd requestEnc testsEnc
  have w := winners_time p (available_time p r)
  have f := listGetDWithInput w (const 0) (0,0,false)
  have b := bool_and.comp ((unary_lt' (const 0) (length_list' w)).prod
    (rat_lt' (const 0) (profit_time p f)))
  exact b.ite (f.cons' r) r

theorem firstWin_mem (a : Request) (s : List Test) (h : 0 < (winners a s).length) :
    firstWin a s ∈ winners a s := by
  unfold firstWin
  cases h' : winners a s with
  | nil => simp [h'] at h
  | cons => simp

theorem takeOne_bound (a : Request) (r : List Test) :
    (testsEnc (takeOne a r)).length ≤
      (testsEnc r).length + (2 * (testsEnc (candidates a)).length + 1) := by
  simp only [takeOne,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    have hu := (List.mem_filter.mp (firstWin_mem a _ h.1)).1
    have hi := length_le_encList_of_mem testEnc (List.mem_filter.mp hu).1
    simp only [testsEnc,encList_cons,List.length_append,length_delimit]
    omega
  · omega

theorem chosen_time : ComputableInPolyTime chosen requestEnc testsEnc :=
  iterateWith_of_bounded_growth (step := takeOne) id' (length_list' candidates_time)
    (const []) takeOne_time
    (((PolyBounded.const 2).mul candidates_time.polyBounded_length).add (PolyBounded.const 1))
    takeOne_bound

theorem purchase3_time : ComputableInPolyTime purchase3 requestEnc maskEnc := by
  let p := fst requestEnc encUnary
  let q := fst (encProd requestEnc encUnary) testEnc
  let u := snd (encProd requestEnc encUnary) testEnc
  have test := listGetDWithInput (triplePath_time q.fst' u) q.snd' false
  exact listTabulate (length_list' (fst sourceEnc _).snd')
    (anyWith test id' (chosen_time.comp p))

end Time
end ForestBCR.Poly
