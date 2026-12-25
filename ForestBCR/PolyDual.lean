import ForestBCR.PolySix

/-!
# Conditional expectations for two independent attachment decisions

The choices of centers are shared by both endpoints of every unselected
demand. Their two maxima are added. Independence between these maxima
is neither used nor assumed. The extra table is evaluated by the same
rational layer computation as for the first center trial.
-/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Dual := ℕ × List Costs × List Costs × List Costs
abbrev dualEnc := encProd encUnary
  (encProd (encList costsEnc) (encProd (encList costsEnc) (encList costsEnc)))

def dualMean (m : ProbMatrix) (a : Dual) :=
  mean m a.2.1 a.2.2.1 + ((List.range m.length).map fun i =>
    bestMean m i (a.2.2.2.getD i [])).sum

theorem dualMean_time {I : Type} {input : I ↪ List Bool} {a : I → Dual} {m : I → ProbMatrix}
    (hm : ComputableInPolyTime m input probEnc)
    (ha : ComputableInPolyTime a input dualEnc) :
    ComputableInPolyTime (fun z => dualMean (m z) (a z)) input encRat := by
  let p := fst input encUnary
  let i := snd input encUnary
  have g := bestMean_time (hm.comp p) i (listGetDWithInput (ha.snd'.snd'.snd'.comp p) i [])
  exact rat_add' (mean_time hm ha.snd'.fst' ha.snd'.snd'.fst')
    (rat_sum.comp (listTabulate (length_list' hm) g))

def safeOption (a : Dual) (m : ProbMatrix) (i x : ℕ) :=
  decide (0 < probAt m i x) && decide (dualMean m a ≤
    dualMean (m.set i (pointRow a.1 x)) a)

def pick (a : Dual) (m : ProbMatrix) (i : ℕ) :=
  ((List.range (a.1+1)).filter (safeOption a m i)).getD 0 0

def commit (a : Dual) (m : ProbMatrix) (i : ℕ) :=
  m.set i (pointRow a.1 (pick a m i))

def derandomize (a : Dual) (m : ProbMatrix) : ProbMatrix :=
  (List.range m.length).foldl (commit a) m

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Dual} {m : I → ProbMatrix}
    {n i x : I → ℕ}

theorem safeOption_time (ha : ComputableInPolyTime a input dualEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => safeOption (a z) (m z) (i z) (x z)) input encBool := by
  have now := dualMean_time hm ha
  have row := pointRow_time ha.fst' hx
  have next := dualMean_time (listSetWithInput probRowEnc hm hi row) ha
  exact bool_and.comp ((rat_lt' (const 0) (probAt_time hm hi hx)).prod (rat_le' now next))

theorem commit_time (ha : ComputableInPolyTime a input dualEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => commit (a z) (m z) (i z)) input probEnc := by
  let p := fst input encUnary
  have ok := safeOption_time (ha.comp p) (hm.comp p) (hi.comp p) (snd _ _)
  have opts := filterWith ok id' (range.comp (unary_add' ha.fst' (const 1)))
  have j := listGetDWithInput opts (const 0) 0
  exact listSetWithInput probRowEnc hm hi (pointRow_time ha.fst' j)

theorem derandomize_time (ha : ComputableInPolyTime a input dualEnc)
    (hm : ComputableInPolyTime m input probEnc) :
    ComputableInPolyTime (fun z => derandomize (a z) (m z)) input probEnc := by
  let p := fst (encProd dualEnc probEnc) encUnary
  have hh := commit_time p.fst' p.snd' (snd _ _)
  refine foldlWith_of_bounded_growth (step:=commit) ha (range.comp (length_list' hm))
    hm hh (((PolyBounded.const 26).mul ha.fst'.polyBounded).add (PolyBounded.const 27)) ?_
  intro z state i _
  unfold commit
  have h := length_encList_set_le probRowEnc state i (pointRow (a z).1 (pick (a z) state i))
  have := pointRow_length (a z).1 (pick (a z) state i)
  unfold probEnc
  omega

end Time
end ForestBCR.Poly.Paired
