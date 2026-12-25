import ForestBCR.PolyOwner
import ForestBCR.Purchases

/-! # The finite tests for representatives of isolated pairs -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

def touches (a : Request) (s : Mask) (i v : ℕ) :=
  same a s (endpoint a i).1 v || same a s (endpoint a i).2 v

def compatible (a : Request) (s : Mask) (i j : ℕ) :=
  let b := touches a s i (endpoint a j).1
  let c := touches a s i (endpoint a j).2
  met a j s || (if b || c then b && c && !(earlier a j i)
    else decide (3 / 40 < variation a i j))

def good (a : Request) (s : Mask) (i : ℕ) :=
  !(met a i s) &&
  decide (armLoad a s (endpoint a i).1 ≤ 1 + 3/40) &&
  decide (armLoad a s (endpoint a i).2 ≤ 1 + 3/40) &&
  decide (3 / 20 ≤ mass a i) &&
  (List.range a.1.1.2.length).all (compatible a s i)

def wanted (a : Request) (i : ℕ) := (history a).any fun p => good a p.1 i

def buy (a : Request) : Mask :=
  (List.range a.1.2.length).map fun e => (List.range a.1.1.2.length).any fun i =>
    wanted a i && (shortest a.1.1 a.1.2 i).getD e false

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {i j : I → ℕ}

theorem touches_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => touches (a z) (s z) (i z) (j z)) input encBool := by
  have b := endpoint_time ha hi
  exact bool_or.comp ((same_time ha hs b.fst' hj).prod (same_time ha hs b.snd' hj))

theorem compatible_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => compatible (a z) (s z) (i z) (j z)) input encBool := by
  have e := endpoint_time ha hj
  have b := touches_time ha hs hi e.fst'
  have c := touches_time ha hs hi e.snd'
  have ord := bool_not.comp (earlier_time ha hj hi)
  have link := bool_and.comp ((bool_and.comp (b.prod c)).prod ord)
  have far := rat_lt' (const (3/40)) (variation_time ha hi hj)
  have pass := (bool_or.comp (b.prod c)).ite link far
  exact bool_or.comp ((met_time ha hj hs).prod pass)

theorem good_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => good (a z) (s z) (i z)) input encBool := by
  have b := endpoint_time ha hi
  have live := bool_not.comp (met_time ha hi hs)
  have l := rat_le' (armLoad_time ha hs b.fst') (const (1 + 3/40))
  have r := rat_le' (armLoad_time ha hs b.snd') (const (1 + 3/40))
  have th := rat_le' (const (3/20)) (mass_time ha hi)
  let x := fst input encUnary
  have chk := compatible_time (ha.comp x) (hs.comp x) (hi.comp x) (snd input encUnary)
  have all := allWith chk id' (range.comp (length_list' ha.fst'.fst'.snd'))
  have q := bool_and.comp ((bool_and.comp (live.prod l)).prod r)
  exact bool_and.comp ((bool_and.comp (q.prod th)).prod all)

theorem wanted_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => wanted (a z) (i z)) input encBool := by
  let x := fst input slotEnc
  exact anyWithInput (test := fun z (p : Slot) => good (a z) p.1 (i z)) (history_time.comp ha)
    (good_time (ha.comp x) (snd input slotEnc).fst' (hi.comp x))

theorem buy_time : ComputableInPolyTime buy requestEnc maskEnc := by
  let x := fst requestEnc encUnary
  let p := fst (encProd requestEnc encUnary) encUnary
  let i := snd (encProd requestEnc encUnary) encUnary
  have a := p.fst'
  have path := shortest_time a.fst'.fst' a.fst'.snd' i
  have check := bool_and.comp ((wanted_time a i).prod (listGetDWithInput path p.snd' false))
  have h := anyWith check id' (range.comp (length_list' x.fst'.fst'.snd'))
  exact listTabulate (length_list' (fst sourceEnc _).snd') h

end Time
end ForestBCR.Poly
