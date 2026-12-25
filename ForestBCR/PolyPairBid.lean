import ForestBCR.PolyDualProof

/-!
# Executable offers for the paired-center trial

An entry carries a demand identifier, a root identifier, and the mask
of the union of the two owner paths. Entries may be repeated. Realizing
one offer is a shortest-path problem with the paid edges free. As in the
first center trial we subtract only the additional edges.
-/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Node := (ℕ × ℕ) × Mask
abbrev nodeEnc := encProd linkEnc maskEnc
abbrev catalogEnc := encList nodeEnc
abbrev Catalog := List Node
abbrev DataSet := Catalog × ProbMatrix
abbrev dataSetEnc := encProd catalogEnc probEnc

def ownerPhase (a : Request) (s : Mask) (i v : ℕ) :=
  let u := endpoint a i
  let far := !(same a s v u.1) && !(same a s v u.2)
  if met a i s then 0 else
    1 - (priorAt a s i u.1 + priorAt a s i u.2 + if far then priorAt a s i v else 0)

def fixed (a : Request) (y : Node) :=
  2 * integralSum (clock a) (fun s => ownerPhase a s y.1.1 y.1.2) - score a.1.2 y.2

def common (a : Request) (u : Tip) (i : ℕ) : ℚ :=
  2 * integralSum (clock a) fun s => if !(met a i s) && primary a s u then 1 else 0

def cord (a : Request) (u : Tip) (y : Node) :=
  strip a y.2 (spoke (discounted a y.2) (address a u) (endpoint a y.1.1).1)

def gain (a : Request) (u : Tip) (y : Node) :=
  let b := cord a u y
  if same a (merge a.1.2.length y.2 b) (address a u) (endpoint a y.1.1).1 then
    max (common a u y.1.1 - score a.1.2 b) 0
  else 0

def dual (a : Request) (l : Catalog) : Dual :=
  let ids := List.range a.1.1.2.length
  (l.length,ids.map (fun _ => l.map (fixed a)),ids.map (fun i => l.map (gain a (i,false))),
    ids.map (fun i => l.map (gain a (i,true))))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {i v : I → ℕ}
    {u : I → Tip} {y : I → Node} {l : I → Catalog}

theorem ownerPhase_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => ownerPhase (a z) (s z) (i z) (v z)) input encRat := by
  have e := endpoint_time ha hi
  have far := bool_and.comp ((bool_not.comp (same_time ha hs hv e.fst')).prod
    (bool_not.comp (same_time ha hs hv e.snd')))
  have both := rat_add' (priorAt_time ha hs hi e.fst') (priorAt_time ha hs hi e.snd')
  have less := rat_add' both (far.ite (priorAt_time ha hs hi hv) (const 0))
  exact (met_time ha hi hs).ite (const 0) (rat_sub' (const 1) less)

theorem fixed_time (ha : ComputableInPolyTime a input requestEnc)
    (hy : ComputableInPolyTime y input nodeEnc) :
    ComputableInPolyTime (fun z => fixed (a z) (y z)) input encRat := by
  let p := fst input maskEnc
  have h := ownerPhase_time (ha.comp p) (snd _ _) (hy.fst'.fst'.comp p) (hy.fst'.snd'.comp p)
  have f := integralSum_time (f:=fun z s => ownerPhase (a z) s (y z).1.1 (y z).1.2)
    (clock_time.comp ha) h
  exact rat_sub' (rat_mul' (const 2) f) (score_time.comp (ha.fst'.snd'.prod hy.snd'))

theorem common_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input tipEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => common (a z) (u z) (i z)) input encRat := by
  let p := fst input maskEnc
  let b := snd input maskEnc
  have chk := bool_and.comp ((bool_not.comp (met_time (ha.comp p) (hi.comp p) b)).prod
    (primary_time (ha.comp p) b (hu.comp p)))
  exact rat_mul' (const 2) (integralSum_time
    (f:=fun z s => if !(met (a z) (i z) s) && primary (a z) s (u z) then 1 else 0)
    (clock_time.comp ha) (chk.ite (const 1) (const 0)))

theorem cord_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input tipEnc) (hy : ComputableInPolyTime y input nodeEnc) :
    ComputableInPolyTime (fun z => cord (a z) (u z) (y z)) input maskEnc :=
  strip_time ha hy.snd' (spoke_time (discounted_time ha hy.snd') (address_time ha hu)
    (endpoint_time ha hy.fst'.fst').fst')

theorem gain_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input tipEnc) (hy : ComputableInPolyTime y input nodeEnc) :
    ComputableInPolyTime (fun z => gain (a z) (u z) (y z)) input encRat := by
  have b := cord_time ha hu hy
  have chk := same_time ha (merge_time (length_list' ha.fst'.snd') hy.snd' b)
    (address_time ha hu) (endpoint_time ha hy.fst'.fst').fst'
  have v := rat_sub' (common_time ha hu hy.fst'.fst') (score_time.comp (ha.fst'.snd'.prod b))
  exact chk.ite (rat_max.comp (v.prod (const 0))) (const 0)

theorem dual_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input catalogEnc) :
    ComputableInPolyTime (fun z => dual (a z) (l z)) input dualEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) nodeEnc
  let y := snd (encProd input encUnary) nodeEnc
  have d := length_list' ha.fst'.fst'.snd'
  have f := mapWithInput (f:=fun z => fixed (a z)) hl (fixed_time (ha.comp (fst _ _)) (snd _ _))
  have g (b : Bool) : ComputableInPolyTime (fun z => (List.range (a z).1.1.2.length).map
      (fun i => (l z).map (gain (a z) (i,b)))) input (encList costsEnc) := by
    have chk := gain_time (ha.comp q.fst') (q.snd'.prod (const b)) y
    exact listTabulate (g:=fun z i => (l z).map (gain (a z) (i,b))) d (mapWithInput (f:=fun z : I × ℕ => gain (a z.1) (z.2,b)) (hl.comp p) chk)
  exact (length_list' hl).prod ((listTabulate (g:=fun z _ => (l z).map (fixed (a z))) d (f.comp p)).prod ((g false).prod (g true)))

end Time
end ForestBCR.Poly.Paired
