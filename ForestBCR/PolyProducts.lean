import ForestBCR.PolyRollProof

/-!
# From path lists to both center menus

The first trial needs only the public undirected masks. For the paired
trial take the product of the two weights divided by the common owner
increment on that demand and root. Mismatching labels receive weight zero.
Masks are normalized to the exact edge count, including on malformed inputs.
-/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM ComputableInPolyTime

def singleKey (m : ℕ) (u : Weighted) : Keyed Mask := ((u.1.1.1,merge m u.1.2 []),u.2)

def singleList (a : Request) (l : Paths) := l.map (singleKey a.1.2.length)

def firstData (a : Request) (l : Paths) : Menu :=
  let v := singleList a l
  (book [] v,matrix [] v a.1.1.2.length)

def denominator (a : Request) (u : ℕ × ℕ) :=
  let x := service a u.1 u.2
  x - min x (previous a u.1 u.2)

def pairKey (a : Request) (u v : Weighted) : Keyed Node :=
  ((u.1.1.1,(u.1.1,merge a.1.2.length u.1.2 v.1.2)),
    if decide (u.1.1 = v.1.1) then u.2 * v.2 / denominator a u.1.1 else 0)

def pairList (a : Request) (l r : Paths) := l.flatMap fun u => r.map (pairKey a u)

def pairData (a : Request) (l r : Paths) : DataSet :=
  let v := pairList a l r
  (book blank v,matrix blank v a.1.1.2.length)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l r : I → Paths}
    {u v : I → Weighted}

theorem firstData_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input pathsEnc) :
    ComputableInPolyTime (fun z => firstData (a z) (l z)) input menuDataEnc := by
  let p := fst input weightedEnc
  let x := snd input weightedEnc
  have b := merge_time (length_list' (ha.comp p).fst'.snd') x.fst'.snd' (const [])
  have f : ComputableInPolyTime (fun z => singleList (a z) (l z)) input
      (encList (keyedEnc maskEnc)) :=
    mapWithInput (f:=fun z => singleKey (a z).1.2.length) hl
      ((x.fst'.fst'.fst'.prod b).prod x.snd')
  exact (book_time [] f).prod (matrix_time [] f (length_list' ha.fst'.fst'.snd'))

theorem denominator_time {x : I → ℕ × ℕ} (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input linkEnc) :
    ComputableInPolyTime (fun z => denominator (a z) (x z)) input encRat := by
  have p := service_time ha hx.fst' hx.snd'
  have r := previous_time ha hx.fst' hx.snd'
  exact rat_sub' p (rat_min.comp (p.prod r))

theorem pairKey_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input weightedEnc) (hv : ComputableInPolyTime v input weightedEnc) :
    ComputableInPolyTime (fun z => pairKey (a z) (u z) (v z)) input (keyedEnc nodeEnc) := by
  have b := merge_time (length_list' ha.fst'.snd') hu.fst'.snd' hv.fst'.snd'
  have chk := hu.fst'.fst'.decide_eq' hv.fst'.fst'
  have r := rat_div' (rat_mul' hu.snd' hv.snd') (denominator_time ha hu.fst'.fst')
  exact (hu.fst'.fst'.fst'.prod (hu.fst'.fst'.prod b)).prod (chk.ite r (const 0))

theorem pairList_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input pathsEnc) (hr : ComputableInPolyTime r input pathsEnc) :
    ComputableInPolyTime (fun z => pairList (a z) (l z) (r z)) input
      (encList (keyedEnc nodeEnc)) := by
  let p := fst input weightedEnc
  let q := fst (encProd input weightedEnc) weightedEnc
  have chk := pairKey_time (ha.comp q.fst') q.snd' (snd _ _)
  have f := mapWithInput (f:=fun z : I × Weighted => pairKey (a z.1) z.2) (hr.comp p) chk
  exact flatMapWithInput (f:=fun z u => (r z).map (pairKey (a z) u)) hl f

theorem pairData_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input pathsEnc) (hr : ComputableInPolyTime r input pathsEnc) :
    ComputableInPolyTime (fun z => pairData (a z) (l z) (r z)) input dataSetEnc := by
  have f := pairList_time ha hl hr
  exact (book_time blank f).prod (matrix_time blank f (length_list' ha.fst'.fst'.snd'))

end Time
end ForestBCR.Poly.Paired
