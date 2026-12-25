import ForestBCR.PolyFixProof

/-!
# First center trial on a supplied polynomial-size menu

An entry is the mask of a proposed center purchase. The probability
matrix specifies the independent null-or-center law of each demand.
The theorem charges the full menu, the construction of the score table,
the deterministic selection, and the computation of all attachments.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev menuEnc := encList maskEnc

def netBid (a : Request) (t : Mask) (i : ℕ) := bestBid a t i - score a.1.2 t

def tables (a : Request) (l : List Mask) : Table :=
  let ids := List.range a.1.1.2.length
  (l.length,ids.map (fun i => l.map (fun t => netBid a t i)),
    ids.map (fun i => l.map (fun t => bestBid a t i)))

def used (l : List Mask) (m : ProbMatrix) (i e : ℕ) :=
  (List.range l.length).any fun j =>
    decide (0 < (weightRow m i).2.getD j 0) && (l.getD j []).getD e false

def centersMask (a : Request) (l : List Mask) (m : ProbMatrix) : Mask :=
  (List.range a.1.2.length).map fun e =>
    (List.range a.1.1.2.length).any fun i => used l m i e

def chooseCenters (a : Request) (l : List Mask) (m : ProbMatrix) :=
  centersMask a l (derandomize (tables a l) m)

def centerPurchase (a : Request) (l : List Mask) (m : ProbMatrix) :=
  buyAttachments a (chooseCenters a l m)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → List Mask}
    {m : I → ProbMatrix} {i e : I → ℕ}

theorem netBid_time {t : I → Mask} (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => netBid (a z) (t z) (i z)) input encRat :=
  rat_sub' (bestBid_time ha ht hi) (score_time.comp (ha.fst'.snd'.prod ht))

theorem tables_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input menuEnc) :
    ComputableInPolyTime (fun z => tables (a z) (l z)) input tableEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) maskEnc
  let t := snd (encProd input encUnary) maskEnc
  have b := bestBid_time (ha.comp q.fst') t q.snd'
  have f := mapWithInput
    (f:=fun (z : I × ℕ) (t : Mask) => netBid (a z.1) t z.2)
    (hl.comp p) (netBid_time (ha.comp q.fst') t q.snd')
  have g := mapWithInput (f:=fun (z : I × ℕ) (t : Mask) => bestBid (a z.1) t z.2) (hl.comp p) b
  have d := length_list' ha.fst'.fst'.snd'
  exact (length_list' hl).prod ((listTabulate
    (g := fun z i => (l z).map (fun t => netBid (a z) t i)) d f).prod
      (listTabulate (g := fun z i => (l z).map (fun t => bestBid (a z) t i)) d g))

theorem used_time (hl : ComputableInPolyTime l input menuEnc)
    (hm : ComputableInPolyTime m input probEnc)
    (hi : ComputableInPolyTime i input encUnary) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun z => used (l z) (m z) (i z) (e z)) input encBool := by
  let p := fst input encUnary
  let j := snd input encUnary
  have x := listGetDWithInput ((weightRow_time hm hi).snd'.comp p) j 0
  have b := listGetDWithInput (listGetDWithInput (hl.comp p) j []) (he.comp p) false
  exact anyWith (bool_and.comp ((rat_lt' (const 0) x).prod b)) id' (range.comp (length_list' hl))

theorem centersMask_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input menuEnc) (hm : ComputableInPolyTime m input probEnc) :
    ComputableInPolyTime (fun z => centersMask (a z) (l z) (m z)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  let i := snd (encProd input encUnary) encUnary
  have chk := used_time (hl.comp q.fst') (hm.comp q.fst') i q.snd'
  exact listTabulate (length_list' ha.fst'.snd')
    (anyWith chk id' (range.comp (length_list' (ha.comp p).fst'.fst'.snd')))

theorem centerPurchase_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input menuEnc) (hm : ComputableInPolyTime m input probEnc) :
    ComputableInPolyTime (fun z => centerPurchase (a z) (l z) (m z)) input maskEnc :=
  buyAttachments_time ha (centersMask_time ha hl (derandomize_time (tables_time ha hl) hm))

theorem centerPurchase_bits :
    BitTime (fun z : Request × List Mask × ProbMatrix =>
      centerPurchase (unpack z.1) z.2.1 z.2.2)
      (encProd binaryRequest (encProd menuEnc probEnc)) :=
  bit_time (centerPurchase_time (unpack_time.comp (fst _ _)) (snd _ _).fst' (snd _ _).snd')

end Time
end ForestBCR.Poly
