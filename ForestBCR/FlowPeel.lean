import ForestBCR.FlowFollow
/-!
# Polynomial-time extraction by subtracting bottlenecks

Both state arrays decrease coordinatewise. We compute the record at step
k by replaying the first k steps, so the state needs no growing output log.
-/
namespace ForestBCR.Flow
open Turing.MultiTapeTM ComputableInPolyTime ForestBCR.Poly

abbrev Args := (ℕ × ℕ) × Links × List ℕ
abbrev Pair := Weights × Weights
abbrev Record := (ℕ × Mask) × ℕ
abbrev inEnc := encProd linkEnc (encProd linksEnc (encList encUnary))
abbrev pairEnc := encProd weightsEnc weightsEnc
abbrev recordEnc := encProd posEnc encNat

def choose (d : Weights) :=
  ((List.range d.length).find? fun i => decide (0 < d.getD i 0)).getD 0

def marked (w : Weights) (p : Mask) :=
  ((List.range w.length).filter fun i => p.getD i false).map fun i => w.getD i 0

def record (z : Args) (y : Pair) : Record :=
  let j := choose y.2
  let p := walk z.1.1 z.1.2 z.2.1 y.1 (z.2.2.getD j 0)
  ((j,p),(marked y.1 p).foldl min (y.2.getD j 0))

def lower (w : Weights) (p : Mask) (t : ℕ) :=
  (List.range w.length).map fun i => w.getD i 0 - (if p.getD i false then t else 0)

def peel (z : Args) (y : Pair) :=
  let u := record z y
  (lower y.1 u.1.2 u.2,lower y.2 (seed y.2.length u.1.1) u.2)

def runAt (z : Args) (y : Pair) (k : ℕ) := record z ((peel z)^[k] y)

section Time
variable {X : Type} {input : X ↪ List Bool} {z : X → Args} {y : X → Pair} {k : X → ℕ}
    {w : X → Weights} {p : X → Mask} {t : X → ℕ}

theorem choose_time : ComputableInPolyTime choose weightsEnc encUnary := by
  let h := listGetDWithInput (fst weightsEnc encUnary) (snd _ _) 0
  exact optionGetDWithInput (findWithInput (test:=fun d i => decide (0 < d.getD i 0))
    (range.comp (length_list encNat)) (binary_lt' (const 0) h)) (const 0)

theorem marked_time (hw : ComputableInPolyTime w input weightsEnc)
    (hp : ComputableInPolyTime p input maskEnc) :
    ComputableInPolyTime (fun x => marked (w x) (p x)) input weightsEnc := by
  let a := fst input encUnary
  let i := snd input encUnary
  have f := listGetDWithInput (hp.comp a) i false
  exact mapWithInput (f:=fun x j => (w x).getD j 0)
    (filterWithInput (test:=fun x j => (p x).getD j false) (range.comp (length_list' hw)) f)
    (listGetDWithInput (hw.comp a) i 0)

lemma bitmono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  simpa only [encNat_apply,← Nat.size_eq_bits_len] using Nat.size_le_size h

theorem limit_time (hw : ComputableInPolyTime w input weightsEnc)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => (w x).foldl min (t x)) input encNat := by
  refine foldlWith_of_bounded_growth (encA:=encNat) (step:=fun (_ : X) (v b : ℕ) => min v b)
    id' hw ht ?_ (PolyBounded.const 0)
    (fun _ _ _ _ => bitmono (min_le_left ..))
  simp only [min_def]
  exact ite_decide (binary_le' (fst _ _).snd' (snd _ _)) (fst _ _).snd' (snd _ _)

theorem record_time (hz : ComputableInPolyTime z input inEnc)
    (hy : ComputableInPolyTime y input pairEnc) :
    ComputableInPolyTime (fun x => record (z x) (y x)) input recordEnc := by
  have j := choose_time.comp hy.snd'
  have p := walk_time hz.fst'.fst' hz.fst'.snd' hz.snd'.fst' hy.fst'
    (listGetDWithInput hz.snd'.snd' j 0)
  exact (j.prod p).prod (limit_time (marked_time hy.fst' p) (listGetDWithInput hy.snd' j 0))

theorem lower_time (hw : ComputableInPolyTime w input weightsEnc)
    (hp : ComputableInPolyTime p input maskEnc)
    (ht : ComputableInPolyTime t input encNat) :
    ComputableInPolyTime (fun x => lower (w x) (p x) (t x)) input weightsEnc := by
  let a := fst input encUnary
  let i := snd input encUnary
  have f := listGetDWithInput (hp.comp a) i false
  exact listTabulate (length_list' hw)
    (binary_sub' (listGetDWithInput (hw.comp a) i 0) (f.ite (ht.comp a) (const 0)))

theorem peel_time : ComputableInPolyTime (fun x : Args × Pair => peel x.1 x.2)
    (encProd inEnc pairEnc) pairEnc := by
  let s := snd inEnc pairEnc
  have r := record_time (fst _ _) s
  exact (lower_time s.fst' r.fst'.snd' r.snd').prod
    (lower_time s.snd' (seed_time.comp ((length_list' s.snd').prod r.fst'.fst')) r.snd')

theorem lower_bound (w : Weights) (p : Mask) (t : ℕ) :
    (weightsEnc (lower w p t)).length ≤ (weightsEnc w).length := by
  unfold weightsEnc
  rw [Cslib.Encoding.length_encList,Cslib.Encoding.length_encList,lower,List.map_range_eq_ofFn,
    List.map_ofFn,List.sum_ofFn,List.length_ofFn]
  have hw : (w.map fun i => (encNat i).length).sum = ∑ i : Fin w.length,
      (encNat (w.get i)).length := by
    conv => lhs;rw [← List.ofFn_get w,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hw]
  gcongr with i
  simp only [Function.comp_apply,List.getD_eq_getElem w _ i.isLt]
  exact bitmono (Nat.sub_le ..)

theorem runAt_time (hz : ComputableInPolyTime z input inEnc)
    (hy : ComputableInPolyTime y input pairEnc)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => runAt (z x) (y x) (k x)) input recordEnc := by
  refine record_time hz (iterateWith_of_bounded_growth (step:=peel) hz hk hy peel_time
    (PolyBounded.const 0) ?_)
  intro x y
  simp only [peel,pairEnc,length_encProd,Nat.add_zero]
  have h := lower_bound y.1 (record (z x) y).1.2 (record (z x) y).2
  have g := lower_bound y.2 (seed y.2.length (record (z x) y).1.1) (record (z x) y).2
  omega

end Time
end ForestBCR.Flow
