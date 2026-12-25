import ForestBCR.PolyCenter

/-!
# Computing conditional expectations for center choices

A probability row contains the null probability followed by the
probabilities of the listed centers. For each demand an arbitrary
rational vector of gains is supplied. Distinct positive thresholds
are extracted exactly and the probabilities of no hit are multiplied
using binary rational arithmetic.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev ProbRow := ℚ × Costs
abbrev ProbMatrix := List ProbRow
abbrev probRowEnc := encProd encRat costsEnc
abbrev probEnc := encList probRowEnc

def appendNew (s : Costs) (x : ℚ) := if s.any (fun y => decide (x = y)) then s else x :: s

theorem appendNew_correct (l : Costs) : l.reverse.foldl appendNew [] = l.dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp [appendNew,List.dedup_cons]

theorem dedup_time : ComputableInPolyTime (@List.dedup ℚ _) costsEnc costsEnc := by
  have h : ComputableInPolyTime (fun z : Costs × ℚ => appendNew z.1 z.2)
      (encProd costsEnc encRat) costsEnc := by
    let x := snd costsEnc encRat
    let y := fst costsEnc encRat
    exact (anyWith ((fst encRat encRat).decide_eq' (snd _ _)) x y).ite y (x.cons' y)
  have he : (@List.dedup ℚ _) = fun l : Costs => l.reverse.foldl appendNew [] :=
    funext fun l => (appendNew_correct l).symm
  rw [he]
  have rev := listReverse encRat
  refine foldlWith_of_bounded_growth (step := fun (_ : Costs) => appendNew)
    id' rev (const []) (h.comp (by
      let p := fst (encProd costsEnc costsEnc) encRat
      exact p.snd'.prod (snd _ _))) (((PolyBounded.const 2).mul rev.polyBounded_length).add
      (PolyBounded.const 1)) ?_
  intro x state a ha
  have hl := length_le_encList_of_mem encRat ha
  unfold appendNew
  split
  · omega
  · simp only [costsEnc,encList_cons,List.length_append,length_delimit]
    omega

def positiveLevels (l : Costs) : Costs := (l.filter (fun t => decide (0 < t))).dedup

def layerWidth (l : Costs) (t : ℚ) : ℚ :=
  t - (l.filter fun v => decide (v < t)).foldl max 0

def chance (l w : Costs) (t : ℚ) : ℚ :=
  ((List.range l.length).map fun x =>
    if decide (t ≤ l.getD x 0) then w.getD x 0 else 0).sum

def weightRow (m : ProbMatrix) (i : ℕ) := m.getD i (0,[])

def success (m : ProbMatrix) (i : ℕ) (l : Costs) (t : ℚ) :=
  (weightRow m i).1 * (1 - ((List.range m.length).map fun j =>
    if decide (j = i) then 1 else 1 - chance l (weightRow m j).2 t).prod)

def bestMean (m : ProbMatrix) (i : ℕ) (l : Costs) :=
  ((positiveLevels l).map fun t => layerWidth l t * success m i l t).sum

def dot (l w : Costs) : ℚ :=
  ((List.range l.length).map fun x => l.getD x 0 * w.getD x 0).sum

def mean (m : ProbMatrix) (b g : List Costs) :=
  ((List.range m.length).map fun i =>
    dot (b.getD i []) (weightRow m i).2 + bestMean m i (g.getD i [])).sum

section Time
variable {I : Type} {input : I ↪ List Bool} {m : I → ProbMatrix}
    {l w : I → Costs} {t : I → ℚ} {i : I → ℕ} {b g : I → List Costs}

theorem levels_time : ComputableInPolyTime positiveLevels costsEnc costsEnc :=
  dedup_time.comp (filterWith (rat_lt' (const 0) (snd encRat encRat)) (const 0) id')

theorem layerWidth_time (hl : ComputableInPolyTime l input costsEnc)
    (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => layerWidth (l z) (t z)) input encRat := by
  have f := filterWith (rat_lt' (snd encRat encRat) (fst _ _)) ht hl
  exact rat_sub' ht (rat_listMaxD.comp ((const 0).prod f))

theorem chance_time (hl : ComputableInPolyTime l input costsEnc)
    (hw : ComputableInPolyTime w input costsEnc) (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => chance (l z) (w z) (t z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have chk := rat_le' (ht.comp p) (listGetDWithInput (hl.comp p) j 0)
  exact rat_sum.comp (listTabulate (length_list' hl)
    (chk.ite (listGetDWithInput (hw.comp p) j 0) (const 0)))

theorem weightRow_time (hm : ComputableInPolyTime m input probEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => weightRow (m z) (i z)) input probRowEnc :=
  listGetDWithInput hm hi (0,[])

theorem success_time (hm : ComputableInPolyTime m input probEnc)
    (hi : ComputableInPolyTime i input encUnary) (hl : ComputableInPolyTime l input costsEnc)
    (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => success (m z) (i z) (l z) (t z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have pw := (weightRow_time (hm.comp p) j).snd'
  have miss := rat_sub' (const 1) (chance_time (hl.comp p) pw (ht.comp p))
  have chk := j.decide_eq' (hi.comp p)
  exact rat_mul' (weightRow_time hm hi).fst' (rat_sub' (const 1)
    (rat_prod.comp (listTabulate (length_list' hm) (chk.ite (const 1) miss))))

theorem bestMean_time (hm : ComputableInPolyTime m input probEnc)
    (hi : ComputableInPolyTime i input encUnary) (hl : ComputableInPolyTime l input costsEnc) :
    ComputableInPolyTime (fun z => bestMean (m z) (i z) (l z)) input encRat := by
  let p := fst input encRat
  let x := snd input encRat
  have r := success_time (hm.comp p) (hi.comp p) (hl.comp p) x
  exact rat_sum.comp (mapWithInput
    (f := fun z t => layerWidth (l z) t * success (m z) (i z) (l z) t)
    (levels_time.comp hl) (rat_mul' (layerWidth_time (hl.comp p) x) r))

theorem dot_time (hl : ComputableInPolyTime l input costsEnc)
    (hw : ComputableInPolyTime w input costsEnc) :
    ComputableInPolyTime (fun z => dot (l z) (w z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  exact rat_sum.comp (listTabulate (length_list' hl) (rat_mul'
    (listGetDWithInput (hl.comp p) j 0) (listGetDWithInput (hw.comp p) j 0)))

theorem mean_time (hm : ComputableInPolyTime m input probEnc)
    (hb : ComputableInPolyTime b input (encList costsEnc))
    (hg : ComputableInPolyTime g input (encList costsEnc)) :
    ComputableInPolyTime (fun z => mean (m z) (b z) (g z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have r := dot_time (listGetDWithInput (hb.comp p) j []) (weightRow_time (hm.comp p) j).snd'
  have y := bestMean_time (hm.comp p) j (listGetDWithInput (hg.comp p) j [])
  exact rat_sum.comp (listTabulate (length_list' hm) (rat_add' r y))

end Time
end ForestBCR.Poly
