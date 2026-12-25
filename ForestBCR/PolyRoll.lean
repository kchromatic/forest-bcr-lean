import ForestBCR.PolyInputPaths

/-!
# Grouping possibly repeated entries in a finite path list

The public key is either a network mask or a tagged pair of paths. Duplicate
keys are allowed. Contributions go to the first occurrence of that key in
the menu. An extra entry with zero initial mass ensures that even a totally
empty input list has a menu index for formal paths of zero probability.
-/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Keyed (K : Type) := (ℕ × K) × ℚ
abbrev keyedEnc {K : Type} (e : K ↪ List Bool) := encProd (encProd encUnary e) encRat

variable {K : Type} (z : K) (l : List (Keyed K))

def book := z :: l.map fun u => u.1.2

def rowWeight (i : ℕ) (u : Keyed K) :=
  if decide (u.1.1 = i) then (1/12) * u.2 else 0

def shareAt [DecidableEq K] (i j : ℕ) :=
  (l.map fun u => if decide ((book z l).idxOf u.1.2 = j) then rowWeight i u else 0).sum

def row [DecidableEq K] (i : ℕ) : ProbRow :=
  (1 - (l.map (rowWeight i)).sum, (List.range (book z l).length).map (shareAt z l i))

def matrix [DecidableEq K] (d : ℕ) := (List.range d).map (row z l)

section Time
variable {I : Type} {input : I ↪ List Bool} {e : K ↪ List Bool}
    {r : I → List (Keyed K)} {u : I → Keyed K} {i j d : I → ℕ}

theorem book_time (hr : ComputableInPolyTime r input (encList (keyedEnc e))) :
    ComputableInPolyTime (fun x => book z (r x)) input (encList e) := by
  let v := snd input (keyedEnc e)
  exact (const z).cons' (mapWithInput (f:=fun _ y => y.1.2) hr v.fst'.snd')

theorem rowWeight_time (hi : ComputableInPolyTime i input encUnary)
    (hu : ComputableInPolyTime u input (keyedEnc e)) :
    ComputableInPolyTime (fun x => rowWeight (i x) (u x)) input encRat :=
  (hu.fst'.fst'.decide_eq' hi).ite (rat_mul' (const (1/12)) hu.snd') (const 0)

variable [DecidableEq K]

theorem shareAt_time (hr : ComputableInPolyTime r input (encList (keyedEnc e)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => shareAt z (r x) (i x) (j x)) input encRat := by
  let p := fst input (keyedEnc e)
  let v := snd input (keyedEnc e)
  have f := (idxOfWithInput ((book_time z hr).comp p) v.fst'.snd').decide_eq' (hj.comp p)
  exact rat_sum.comp (mapWithInput
    (f:=fun x y => if decide ((book z (r x)).idxOf y.1.2 = j x) then rowWeight (i x) y else 0)
    hr (f.ite (rowWeight_time (hi.comp p) v) (const 0)))

theorem row_time (hr : ComputableInPolyTime r input (encList (keyedEnc e)))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => row z (r x) (i x)) input probRowEnc := by
  let p := fst input encUnary
  have value := rowWeight_time (hi.comp (fst input (keyedEnc e))) (snd _ _)
  have idle := rat_sub' (const 1) (rat_sum.comp (mapWithInput (f:=fun x => rowWeight (i x)) hr value))
  have g := shareAt_time z (hr.comp p) (hi.comp p) (snd _ _)
  exact idle.prod (listTabulate (length_list' (book_time z hr)) g)

theorem matrix_time (hr : ComputableInPolyTime r input (encList (keyedEnc e)))
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x => matrix z (r x) (d x)) input probEnc :=
  listTabulate hd (row_time z (hr.comp (fst _ _)) (snd _ _))

end Time
end ForestBCR.Poly.Paired
