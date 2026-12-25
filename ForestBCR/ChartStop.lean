import ForestBCR.ChartMatch

/-! # Exact first overshoot, using all prefixes in parallel -/
namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime
open Scan (Anchor anchorEnc)

def fraction (p q : ℚ) := (0-p)/(q-p)
def shorten (u : Anchor) (v : Piece) (s : ℚ) : Piece :=
  (s*v.1,v.2.1,v.2.2.1,(1-s)*u.2.2+s*v.2.2.2)

def test (i : ℕ) (g : PathData → ℚ) (l : PathData) (v : Piece) : Bool × PathData :=
  let p := g l
  let q := g (l ++ [v])
  let s := fraction p q
  (decide (0 < q), if decide (s = 0) then l else l ++ [shorten (readAt i l l.length) v s])

def options (i : ℕ) (g : PathData → ℚ) (l w : PathData) : List (Bool × PathData) :=
  (List.range w.length).map fun t => test i g (l ++ w.take t) (w.getD t (0,0,0,0))

def pass (i : ℕ) (g : PathData → ℚ) (l w : PathData) :=
  (((options i g l w).filter Prod.fst).map Prod.snd).getD 0 (l++w)

theorem options_cons (i : ℕ) (g : PathData → ℚ) (l w : PathData) (v : Piece) :
    options i g l (v::w) = test i g l v :: options i g (l++[v]) w := by
  simp [options,List.range_succ_eq_map,List.map_map,Function.comp_def,List.getD]

theorem pass_cons (i : ℕ) (g : PathData → ℚ) (l w : PathData) (v : Piece) :
    pass i g l (v::w) = if 0 < g (l ++ [v]) then (test i g l v).2 else pass i g (l++[v]) w := by
  rw [pass,options_cons,List.filter_cons]
  by_cases h : 0 < g (l++[v])
  · rw [ite_eq_left (show (test i g l v).1 = true from decide_eq_true h),ite_eq_left h];rfl
  · rw [ite_eq_right (show ¬(test i g l v).1 = true from mt of_decide_eq_true h),ite_eq_right h]
    simp only [pass,List.append_assoc,List.singleton_append]

@[simp] theorem pass_nil (i : ℕ) (g : PathData → ℚ) (l : PathData) : pass i g l [] = l := by
  simp [pass,options]

section Time
variable {I : Type} {input : I ↪ List Bool} {i t : I → ℕ} {l w : I → PathData}
  {g : I → PathData → ℚ} {u : I → Anchor} {v : I → Piece} {s : I → ℚ}

theorem readAt_time (hi : ComputableInPolyTime i input encUnary)
    (hl : ComputableInPolyTime l input pathEnc) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun z => readAt (i z) (l z) (t z)) input anchorEnc :=
  listGetDWithInput ((hi.prod (hi.prod (const 0))).cons'
    ((map (snd encRat anchorEnc)).comp hl)) ht (0,0,0)

theorem shorten_time (hu : ComputableInPolyTime u input anchorEnc)
    (hv : ComputableInPolyTime v input pieceEnc) (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun z => shorten (u z) (v z) (s z)) input pieceEnc := by
  have t := rat_add' (rat_mul' (rat_sub' (const 1) hs) hu.snd'.snd') (rat_mul' hs hv.snd'.snd'.snd')
  exact (rat_mul' hs hv.fst').prod (hv.snd'.fst'.prod (hv.snd'.snd'.fst'.prod t))

theorem test_time (hi : ComputableInPolyTime i input encUnary)
    (hg : ComputableInPolyTime (fun z : I × PathData => g z.1 z.2) (encProd input pathEnc) encRat)
    (hl : ComputableInPolyTime l input pathEnc) (hv : ComputableInPolyTime v input pieceEnc) :
    ComputableInPolyTime (fun z => test (i z) (g z) (l z) (v z)) input (encProd encBool pathEnc) := by
  have p := hg.comp (id'.prod hl)
  have q := hg.comp (id'.prod (listAppend' hl (hv.cons' (const []))))
  have s := rat_div' (rat_sub' (const 0) p) (rat_sub' q p)
  have x := shorten_time (readAt_time hi hl (length_list' hl)) hv s
  exact (rat_lt' (const 0) q).prod ((s.decide_eq' (const 0)).ite hl
    (listAppend' hl (x.cons' (const []))))

theorem pass_time (hi : ComputableInPolyTime i input encUnary)
    (hg : ComputableInPolyTime (fun z : I × PathData => g z.1 z.2) (encProd input pathEnc) encRat)
    (hl : ComputableInPolyTime l input pathEnc) (hw : ComputableInPolyTime w input pathEnc) :
    ComputableInPolyTime (fun z => pass (i z) (g z) (l z) (w z)) input pathEnc := by
  let p := fst input encUnary
  let q := snd input encUnary
  let r := fst (encProd input encUnary) pathEnc
  let b := encProd encBool pathEnc
  have f := test_time (g:=fun z : I × ℕ => g z.1) (hi.comp p)
    (hg.comp (r.fst'.prod (snd _ _))) (listAppend' (hl.comp p) (listTakeWithInput (hw.comp p) q))
    (listGetDWithInput (hw.comp p) q (0,0,0,0))
  have a : ComputableInPolyTime (fun z => options (i z) (g z) (l z) (w z)) input (encList b) :=
    listTabulate (g:=fun z t => test (i z) (g z) (l z ++ (w z).take t) ((w z).getD t (0,0,0,0)))
      (length_list' hw) f
  have d := filterWith (snd input b).fst' id' a
  have h := listGetDWithInput (listAppend' ((map (snd encBool pathEnc)).comp d) ((listAppend' hl hw).cons' (const []))) (const 0) []
  have he (x : List PathData) (y : PathData) : (x ++ [y]).getD 0 [] = x.getD 0 y := by cases x <;> rfl
  simp only [he] at h
  exact h

end Time
end ForestBCR.Poly.Chart
