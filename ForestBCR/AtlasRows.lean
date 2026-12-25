import ForestBCR.AtlasCuts
import ForestBCR.ScanGrid
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

open RayIndex (Key key keyEnc allKeys allKeys_time mem_allKeys key_injective)

def pack (b : Mask) (j : Key) (l : Costs) (t : ℚ) : Row := ((b,j),Chart.back l t,t)

def segment (a : Request) (l : Costs) (b : Mask) (j : Key) :=
  if primary a b j.2 then (points a l b).map (pack b j (points a l b)) else []

def rowset (a : Request) (l : Costs) : List Row :=
  ((clock a).flatMap fun t => (allKeys a).flatMap (segment a l t.1)).dedup

def table (a : Request) (s : Slot) := rowset a (Scan.grid a s)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → Costs}
    {b : I → Mask} {j : I → Key} {z : I → ℚ}

theorem segment_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input costsEnc) (hb : ComputableInPolyTime b input maskEnc)
    (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun i => segment (a i) (l i) (b i) (j i)) input rowsEnc := by
  let p := fst input encRat
  let q := snd input encRat
  have y := points_time ha hl hb
  have h := mapWithInput (f:=fun i => pack (b i) (j i) (points (a i) (l i) (b i)))
    y (((hb.prod hj).comp p).prod ((Chart.back_time (y.comp p) q).prod q))
  exact (primary_time ha hb hj.snd').ite h (const [])

def keepNew (s : List Row) (x : Row) :=
  if s.any (fun y => decide (x = y)) then s else x :: s

theorem keepNew_correct (l : List Row) : l.reverse.foldl keepNew [] = l.dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp [keepNew,List.dedup_cons]

theorem dedup_time : ComputableInPolyTime (@List.dedup Row _) rowsEnc rowsEnc := by
  have h : ComputableInPolyTime (fun z : List Row × Row => keepNew z.1 z.2)
      (encProd rowsEnc rowEnc) rowsEnc := by
    let x := snd rowsEnc rowEnc
    let y := fst rowsEnc rowEnc
    exact (anyWith ((fst rowEnc rowEnc).decide_eq' (snd _ _)) x y).ite y (x.cons' y)
  have he : (@List.dedup Row _) = fun l : List Row => l.reverse.foldl keepNew [] :=
    funext fun l => (keepNew_correct l).symm
  rw [he]
  have rev := listReverse rowEnc
  refine foldlWith_of_bounded_growth (step := fun (_ : List Row) => keepNew)
    id' rev (const []) (h.comp (by
      let p := fst (encProd rowsEnc rowsEnc) rowEnc
      exact p.snd'.prod (snd _ _))) (((PolyBounded.const 2).mul rev.polyBounded_length).add
      (PolyBounded.const 1)) ?_
  intro x state a ha
  have hl := length_le_encList_of_mem rowEnc ha
  unfold keepNew
  split
  · omega
  · simp only [rowsEnc,encList_cons,List.length_append,length_delimit]
    omega

theorem rowset_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input costsEnc) :
    ComputableInPolyTime (fun i => rowset (a i) (l i)) input rowsEnc := by
  let e := encProd maskEnc encRat
  let p := fst input e
  let q := fst (encProd input e) keyEnc
  have t := segment_time (ha.comp q.fst') (hl.comp q.fst') q.snd'.fst' (snd _ _)
  have f := flatMapWithInput (f:=fun i : I × (Mask × ℚ) =>
    segment (a i.1) (l i.1) i.2.1) ((allKeys_time ha).comp p) t
  exact dedup_time.comp (flatMapWithInput (f:=fun i (t : Mask × ℚ) =>
    (allKeys (a i)).flatMap (segment (a i) (l i) t.1)) (clock_time.comp ha) f)

theorem table_time : ComputableInPolyTime (fun z : Request × Slot => table z.1 z.2)
    (encProd requestEnc slotEnc) rowsEnc :=
  rowset_time (fst _ _) (Scan.grid_time (fst _ _) (snd _ _))
end Time

