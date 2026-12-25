import ForestBCR.PolyMean

/-!
# Deterministic conditional expectations

At each row select the first positive-probability option whose conditional
mean is at least the current mean. Overwrite this row by the corresponding
point mass. The encoded length of each newly written row is linear in the
menu length, independently of all probabilities.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Table := ℕ × List Costs × List Costs
abbrev tableEnc := encProd encUnary (encProd (encList costsEnc) (encList costsEnc))

def bitRat (i j : ℕ) : ℚ := if decide (i = j) then 1 else 0
def pointRow (n x : ℕ) : ProbRow :=
  (bitRat 0 x,(List.range n).map fun j => bitRat (j+1) x)
def probAt (m : ProbMatrix) (i x : ℕ) : ℚ :=
  let v := weightRow m i
  (v.1 :: v.2).getD x 0

def safeOption (a : Table) (m : ProbMatrix) (i x : ℕ) :=
  decide (0 < probAt m i x) && decide (mean m a.2.1 a.2.2 ≤
    mean (m.set i (pointRow a.1 x)) a.2.1 a.2.2)

def pick (a : Table) (m : ProbMatrix) (i : ℕ) :=
  ((List.range (a.1+1)).filter (safeOption a m i)).getD 0 0

def commit (a : Table) (m : ProbMatrix) (i : ℕ) :=
  m.set i (pointRow a.1 (pick a m i))

def derandomize (a : Table) (m : ProbMatrix) : ProbMatrix :=
  (List.range m.length).foldl (commit a) m

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Table} {m : I → ProbMatrix}
    {n i x : I → ℕ}

theorem bitRat_time (hi : ComputableInPolyTime i input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => bitRat (i z) (x z)) input encRat :=
  (hi.decide_eq' hx).ite (const 1) (const 0)

theorem pointRow_time (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => pointRow (n z) (x z)) input probRowEnc :=
  (bitRat_time (const 0) hx).prod (listTabulate hn
    (bitRat_time (unary_add' (snd input encUnary) (const 1)) (hx.comp (fst _ _))))

theorem probAt_time (hm : ComputableInPolyTime m input probEnc)
    (hi : ComputableInPolyTime i input encUnary) (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => probAt (m z) (i z) (x z)) input encRat := by
  have v := weightRow_time hm hi
  exact listGetDWithInput (v.fst'.cons' v.snd') hx 0

theorem safeOption_time (ha : ComputableInPolyTime a input tableEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => safeOption (a z) (m z) (i z) (x z)) input encBool := by
  have now := mean_time hm ha.snd'.fst' ha.snd'.snd'
  have row := pointRow_time ha.fst' hx
  have next := mean_time (listSetWithInput probRowEnc hm hi row) ha.snd'.fst' ha.snd'.snd'
  exact bool_and.comp ((rat_lt' (const 0) (probAt_time hm hi hx)).prod (rat_le' now next))

theorem commit_time (ha : ComputableInPolyTime a input tableEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => commit (a z) (m z) (i z)) input probEnc := by
  let p := fst input encUnary
  have ok := safeOption_time (ha.comp p) (hm.comp p) (hi.comp p) (snd _ _)
  have opts := filterWith ok id' (range.comp (unary_add' ha.fst' (const 1)))
  have j := listGetDWithInput opts (const 0) 0
  exact listSetWithInput probRowEnc hm hi (pointRow_time ha.fst' j)

theorem bitRat_length (i x : ℕ) : (encRat (bitRat i x)).length ≤ 6 := by
  unfold bitRat
  split <;> decide

theorem pointRow_length (n x : ℕ) : (probRowEnc (pointRow n x)).length ≤ 13*n+13 := by
  have h (l : List ℕ) : (costsEnc (l.map (fun j => bitRat (j+1) x))).length ≤ 13*l.length := by
    induction l with
    | nil => simp [costsEnc]
    | cons j l ih =>
      unfold costsEnc at ih ⊢
      rw [List.map_cons,encList_cons,List.length_append,length_delimit,List.length_cons]
      have := bitRat_length (j+1) x
      omega
  have ht := h (List.range n)
  rw [List.length_range] at ht
  simp only [pointRow,probRowEnc,length_encProd]
  have := bitRat_length 0 x
  omega

theorem derandomize_time (ha : ComputableInPolyTime a input tableEnc)
    (hm : ComputableInPolyTime m input probEnc) :
    ComputableInPolyTime (fun z => derandomize (a z) (m z)) input probEnc := by
  let p := fst (encProd tableEnc probEnc) encUnary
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
end ForestBCR.Poly
