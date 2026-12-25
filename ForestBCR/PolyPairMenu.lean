import ForestBCR.PolyPairBidProof

/-! # Constructing the actual network for a paired-center catalog -/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM ComputableInPolyTime

def blank : Node := ((0,0),[])

def marked (w : ProbMatrix) (j : ℕ) :=
  w.any fun r => decide (0 < r.2.getD j 0)

def active (l : Catalog) (w : ProbMatrix) :=
  ((List.range l.length).filter (marked w)).map fun j => l.getD j blank

def best (a : Request) (b : Catalog) (w : ProbMatrix) (u : Tip) :=
  if decide (0 < (weightRow w u.1).1) then (b.map (gain a u)).foldl max 0 else 0

def connection (a : Request) (b : Catalog) (w : ProbMatrix) (u : Tip) :=
  let v := best a b w u
  if decide (0 < v) then cord a u ((b.filter fun y => decide (gain a u y = v)).getD 0 blank)
  else []

def physical (a : Request) (l : Catalog) (w : ProbMatrix) :=
  let b := active l w
  (List.range a.1.2.length).map fun e =>
    (b.any fun y => y.2.getD e false) ||
      (Deletion.labels a.1.1.2.length).any fun u => (connection a b w u).getD e false

def buy (a : Request) (z : DataSet) := physical a z.1 (derandomize (dual a z.1) z.2)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l b : I → Catalog}
    {w : I → ProbMatrix} {u : I → Tip} {j : I → ℕ}

theorem marked_time (hw : ComputableInPolyTime w input probEnc)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => marked (w z) (j z)) input encBool := by
  let r := snd encUnary probRowEnc
  have x := listGetDWithInput r.snd' (fst _ _) 0
  exact anyWith (rat_lt' (const 0) x) hj hw

theorem active_time (hl : ComputableInPolyTime l input catalogEnc)
    (hw : ComputableInPolyTime w input probEnc) :
    ComputableInPolyTime (fun z => active (l z) (w z)) input catalogEnc := by
  let p := fst input encUnary
  let j := snd input encUnary
  have m := filterWith (marked_time (hw.comp p) j) id' (range.comp (length_list' hl))
  exact mapWithInput (f:=fun z i => (l z).getD i blank) m (listGetDWithInput (hl.comp p) j blank)

theorem best_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input catalogEnc) (hw : ComputableInPolyTime w input probEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => best (a z) (b z) (w z) (u z)) input encRat := by
  let p := fst input nodeEnc
  have g := gain_time (ha.comp p) (hu.comp p) (snd _ _)
  have f := mapWithInput (f:=fun z => gain (a z) (u z)) hb g
  exact (rat_lt' (const 0) (weightRow_time hw hu.fst').fst').ite
    (rat_listMaxD.comp ((const 0).prod f)) (const 0)

theorem connection_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input catalogEnc) (hw : ComputableInPolyTime w input probEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => connection (a z) (b z) (w z) (u z)) input maskEnc := by
  let p := fst input nodeEnc
  have g := gain_time (ha.comp p) (hu.comp p) (snd _ _)
  have v := best_time ha hb hw hu
  have f := filterWith (g.decide_eq' (v.comp p)) id' hb
  exact (rat_lt' (const 0) v).ite (cord_time ha hu (listGetDWithInput f (const 0) blank)) (const [])

theorem physical_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input catalogEnc) (hw : ComputableInPolyTime w input probEnc) :
    ComputableInPolyTime (fun z => physical (a z) (l z) (w z)) input maskEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  let u := snd (encProd input encUnary) tipEnc
  let y := snd encUnary nodeEnc
  have b := active_time hl hw
  have pre := anyWith (listGetDWithInput y.snd' (fst _ _) false) (snd input encUnary) (b.comp p)
  have c := connection_time (ha.comp q.fst') (b.comp q.fst') (hw.comp q.fst') u
  have post := anyWith (listGetDWithInput c q.snd' false) id'
    (Deletion.labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd'))
  exact listTabulate (length_list' ha.fst'.snd') (bool_or.comp (pre.prod post))

theorem buy_time {z : I → DataSet} (ha : ComputableInPolyTime a input requestEnc)
    (hz : ComputableInPolyTime z input dataSetEnc) :
    ComputableInPolyTime (fun x => buy (a x) (z x)) input maskEnc :=
  physical_time ha hz.fst' (derandomize_time (dual_time ha hz.fst') hz.snd')

theorem buy_bits :
    BitTime (fun z : Request × DataSet => buy (unpack z.1) z.2)
      (encProd binaryRequest dataSetEnc) :=
  bit_time (buy_time (unpack_time.comp (fst _ _)) (snd _ _))

end Time
end ForestBCR.Poly.Paired
