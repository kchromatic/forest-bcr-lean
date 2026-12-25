import ForestBCR.PolySeven

/-!
# Exact conditional expectations for ray groups on a binary machine

The input gives one column per group. It supplies each column's block,
one signed reward, ordered pair penalties and a proposed physical mask.
The algorithm fixes one option or the null choice per block. It uses
only row marginals, and treats distinct columns in the same block as
mutually exclusive. The state stores unmodified original rows or point
rows, so the bit-time bound holds even on malformed inputs.
-/
namespace ForestBCR.Poly.GroupTrial
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Table := ℕ × List ℕ × Costs × List Costs
abbrev tableEnc := encProd encUnary
  (encProd (encList encUnary) (encProd costsEnc (encList costsEnc)))

def block (a : Table) (i : ℕ) := a.2.1.getD i 0
def prob (m : ProbMatrix) (a : Table) (i : ℕ) :=
  (weightRow m (block a i)).2.getD i 0
def pair (m : ProbMatrix) (a : Table) (i j : ℕ) :=
  if decide (block a i = block a j) then 0 else prob m a i * prob m a j

def expected (m : ProbMatrix) (a : Table) :=
  ((List.range a.1).map fun i => a.2.2.1.getD i 0 * prob m a i).sum -
    ((List.range a.1).map fun i =>
      ((List.range a.1).map fun j => (a.2.2.2.getD i []).getD j 0 * pair m a i j).sum).sum

section
variable {I : Type} {input : I ↪ List Bool} {a : I → Table} {m : I → ProbMatrix}
    {i j : I → ℕ}

theorem prob_time (hm : ComputableInPolyTime m input probEnc)
    (ha : ComputableInPolyTime a input tableEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => prob (m z) (a z) (i z)) input encRat :=
  listGetDWithInput (weightRow_time hm (listGetDWithInput ha.snd'.fst' hi 0)).snd' hi 0

theorem pair_time (hm : ComputableInPolyTime m input probEnc)
    (ha : ComputableInPolyTime a input tableEnc) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => pair (m z) (a z) (i z) (j z)) input encRat := by
  let b := ha.snd'.fst'
  exact ((listGetDWithInput b hi 0).decide_eq' (listGetDWithInput b hj 0)).ite (const 0)
    (rat_mul' (prob_time hm ha hi) (prob_time hm ha hj))

theorem expected_time (hm : ComputableInPolyTime m input probEnc)
    (ha : ComputableInPolyTime a input tableEnc) :
    ComputableInPolyTime (fun z => expected (m z) (a z)) input encRat := by
  let p := fst input encUnary
  let i := snd input encUnary
  let q := fst (encProd input encUnary) encUnary
  let j := snd (encProd input encUnary) encUnary
  have h := rat_mul' (listGetDWithInput (ha.comp p).snd'.snd'.fst' i 0)
    (prob_time (hm.comp p) (ha.comp p) i)
  have f := listGetDWithInput (listGetDWithInput (ha.comp q.fst').snd'.snd'.snd' q.snd' []) j 0
  have g := rat_mul' f (pair_time (hm.comp q.fst') (ha.comp q.fst') q.snd' j)
  exact rat_sub' (rat_sum.comp (listTabulate ha.fst' h))
    (rat_sum.comp (listTabulate ha.fst' (rat_sum.comp (listTabulate (ha.comp p).fst' g))))

end

def safeOption (a : Table) (m : ProbMatrix) (i x : ℕ) :=
  decide (0 < probAt m i x) && decide (expected m a ≤
    expected (m.set i (pointRow a.1 x)) a)

def pick (a : Table) (m : ProbMatrix) (i : ℕ) :=
  ((List.range (a.1+1)).filter (safeOption a m i)).getD 0 0

def commit (a : Table) (m : ProbMatrix) (i : ℕ) :=
  m.set i (pointRow a.1 (pick a m i))

def derandomize (a : Table) (m : ProbMatrix) : ProbMatrix :=
  (List.range m.length).foldl (commit a) m

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Table} {m : I → ProbMatrix}
    {n i x : I → ℕ}

theorem safeOption_time (ha : ComputableInPolyTime a input tableEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun z => safeOption (a z) (m z) (i z) (x z)) input encBool := by
  have now := expected_time hm ha
  have row := pointRow_time ha.fst' hx
  have next := expected_time (listSetWithInput probRowEnc hm hi row) ha
  exact bool_and.comp ((rat_lt' (const 0) (probAt_time hm hi hx)).prod (rat_le' now next))

theorem commit_time (ha : ComputableInPolyTime a input tableEnc)
    (hm : ComputableInPolyTime m input probEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => commit (a z) (m z) (i z)) input probEnc := by
  let p := fst input encUnary
  have ok := safeOption_time (ha.comp p) (hm.comp p) (hi.comp p) (snd _ _)
  have opts := filterWith ok id' (range.comp (unary_add' ha.fst' (const 1)))
  have j := listGetDWithInput opts (const 0) 0
  exact listSetWithInput probRowEnc hm hi (pointRow_time ha.fst' j)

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



abbrev Data := Table × ProbMatrix × List Mask
abbrev dataEnc := encProd tableEnc (encProd probEnc menuEnc)

def purchase (n : ℕ) (b : Data) :=
  let v := derandomize b.1 b.2.1
  (List.range n).map fun e => (List.range b.1.1).any fun i =>
    decide (0 < prob v b.1 i) && (b.2.2.getD i []).getD e false

theorem purchase_time {b : I → Data} (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime b input dataEnc) :
    ComputableInPolyTime (fun z => purchase (n z) (b z)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  let i := snd (encProd input encUnary) encUnary
  have v := derandomize_time hb.fst' hb.snd'.fst'
  have test := rat_lt' (const 0) (prob_time (v.comp q.fst') (hb.comp q.fst').fst' i)
  have bit := listGetDWithInput (listGetDWithInput (hb.comp q.fst').snd'.snd' i []) q.snd' false
  exact listTabulate hn (anyWith (bool_and.comp (test.prod bit)) id'
    (range.comp (hb.comp p).fst'.fst'))

end Time

abbrev Builder := Request × Slot → Data
def Fast (Q : Builder) := ComputableInPolyTime Q (encProd requestEnc slotEnc) dataEnc
def trial (Q : Builder) : RayBuilder := fun z => purchase z.1.1.2.length (Q z)

theorem trial_time {Q : Builder} (hq : Fast Q) : FastRays (trial Q) :=
  purchase_time (length_list' (fst requestEnc slotEnc).fst'.snd') hq

end ForestBCR.Poly.GroupTrial

