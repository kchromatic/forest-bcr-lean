import ForestBCR.FlowIndex

/-! # Extracting a directed path in at most n steps -/
namespace ForestBCR.Flow
open Turing.MultiTapeTM ComputableInPolyTime ForestBCR.Poly
open scoped Classical

abbrev StepIn := (ℕ × ℕ) × Links × Weights
abbrev stepEnc := encProd linkEnc (encProd linksEnc weightsEnc)
abbrev posEnc := encProd encUnary maskEnc

def good (l : Links) (w : Weights) (v e : ℕ) :=
  decide ((l.getD e (0,0)).1 = v) && decide (0 < w.getD e 0)

def nextArc (l : Links) (w : Weights) (v : ℕ) :=
  ((List.range l.length).find? (good l w v)).getD 0

def hop (z : StepIn) (u : ℕ × Mask) :=
  let e := nextArc z.2.1 z.2.2 u.1
  let v := (z.2.1.getD e (0,0)).2
  if decide (u.1 = z.1.2) then u else
  (min z.1.1 v,merge z.2.1.length u.2 (seed z.2.1.length e))

def walk (n r : ℕ) (l : Links) (w : Weights) (v : ℕ) :=
  ((hop ((n,r),l,w))^[n] (v,[])).2

section Time
variable {X : Type} {input : X ↪ List Bool} {n r v : X → ℕ} {l : X → Links} {w : X → Weights}

theorem nextArc_time (hl : ComputableInPolyTime l input linksEnc)
    (hw : ComputableInPolyTime w input weightsEnc)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun x => nextArc (l x) (w x) (v x)) input encUnary := by
  let p := fst input encUnary
  let i := snd input encUnary
  have a := (listGetDWithInput (hl.comp p) i (0,0)).fst'.decide_eq' (hv.comp p)
  have b := binary_lt' (const 0) (listGetDWithInput (hw.comp p) i 0)
  exact optionGetDWithInput (findWithInput (test:=fun x => good (l x) (w x) (v x))
    (range.comp (length_list' hl)) (bool_and.comp (a.prod b))) (const 0)

theorem hop_time : ComputableInPolyTime (fun z : StepIn × (ℕ × Mask) => hop z.1 z.2)
    (encProd stepEnc posEnc) posEnc := by
  let z := fst stepEnc posEnc
  let u := snd stepEnc posEnc
  have e := nextArc_time z.snd'.fst' z.snd'.snd' u.fst'
  have len := length_list' z.snd'.fst'
  have v := (listGetDWithInput z.snd'.fst' e (0,0)).snd'
  have eq (a b : ℕ) : min a b = if decide (a < b) then a else b := by split <;> simp_all; omega
  simp only [hop,eq]
  exact (u.fst'.decide_eq' z.fst'.snd').ite u
    (((unary_lt' z.fst'.fst' v).ite z.fst'.fst' v).prod (merge_time len u.snd' (seed_time.comp (len.prod e))))

theorem hop_bound (z : StepIn) (u : ℕ × Mask) :
    (posEnc (hop z u)).length ≤ (posEnc u).length + (2*z.1.1+3*z.2.1.length+2) := by
  unfold hop
  dsimp only
  split
  · omega
  · simp only [posEnc,length_encProd,encUnary_apply,List.length_replicate,mask_length,merge,
      List.length_map,List.length_range]
    omega

theorem walk_time (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime r input encUnary)
    (hl : ComputableInPolyTime l input linksEnc)
    (hw : ComputableInPolyTime w input weightsEnc)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun x => walk (n x) (r x) (l x) (w x) (v x)) input maskEnc := by
  have h := ((PolyBounded.const 2).mul hn.polyBounded).add
    ((PolyBounded.const 3).mul (length_list' hl).polyBounded)
  exact (iterateWith_of_bounded_growth (step:=hop) ((hn.prod hr).prod (hl.prod hw))
    hn (hv.prod (const [])) hop_time (h.add (PolyBounded.const 2)) (fun _ _ => hop_bound _ _)).snd'

end Time
end ForestBCR.Flow
