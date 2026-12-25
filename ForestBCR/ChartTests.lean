import ForestBCR.RationalPL
import ForestBCR.ScanRegion

/-! # The common rational comparison points of a physical edge -/
namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Segments Pruning
open Aff Subdivision
open scoped Classical

def heightForm (a : Request) (x y v : ℕ) :=
  let z := sep a x y
  Aff.upper (0-z,sep a v x) (z,sep a v y-z)

def travelForm (a : Request) (x y r v : ℕ) :=
  let z := dist a (ceiling a r) v x
  linear (dist a (ceiling a r) v y-z,z)

def limits (a : Request) (x y r v N : ℕ) (l : ℚ) : Costs :=
  let u := heightForm a x y v
  let h := heightForm a x y r
  let t := scale (1/2) (sub (add (num (sep a r v)) u) h)
  let o := sub u t
  let w := travelForm a x y r v
  (h.2 ++ t.2) ++
    ((tests (add t (scale (Scan.gamma N) o)) (num l) ++ tests (add w o) (num (13/10*l))) ++
      (tests t (num (1188/1000*l)) ++ tests w (add (num (306/1000*l)) (sub t o))))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {x y r v N : I → ℕ} {l : I → ℚ}

theorem heightForm_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => heightForm (a z) (x z) (y z) (v z)) input formEnc := by
  have t := sep_time ha hx hy
  exact upper_time ((rat_sub' (const 0) t).prod (sep_time ha hv hx))
    (t.prod (rat_sub' (sep_time ha hv hy) t))

theorem travelForm_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hr : ComputableInPolyTime r input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => travelForm (a z) (x z) (y z) (r z) (v z)) input formEnc := by
  have w := ceiling_time ha hr
  have t := dist_time ha w hv hx
  exact linear_time ((rat_sub' (dist_time ha w hv hy) t).prod t)

theorem limits_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hr : ComputableInPolyTime r input encUnary) (hv : ComputableInPolyTime v input encUnary)
    (hN : ComputableInPolyTime N input encUnary) (hl : ComputableInPolyTime l input encRat) :
    ComputableInPolyTime (fun z => limits (a z) (x z) (y z) (r z) (v z) (N z) (l z))
      input costsEnc := by
  have u := heightForm_time ha hx hy hv
  have h := heightForm_time ha hx hy hr
  have t := scale_time (const (1/2)) (sub_time (add_time (num_time (sep_time ha hr hv)) u) h)
  have o := sub_time u t
  have w := travelForm_time ha hx hy hr hv
  have a₁ := tests_time (add_time t (scale_time (Scan.gamma_time.comp hN) o)) (num_time hl)
  have a₂ := tests_time (add_time w o) (num_time (rat_mul' (const (13/10)) hl))
  have b₁ := tests_time t (num_time (rat_mul' (const (1188/1000)) hl))
  have b₂ := tests_time w (add_time (num_time (rat_mul' (const (306/1000)) hl)) (sub_time t o))
  exact listAppend' (listAppend' h.snd' t.snd') (listAppend' (listAppend' a₁ a₂) (listAppend' b₁ b₂))
end Time

section Correct
open Restoration
attribute [local instance 5000] LinearOrder.toDecidableEq
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}
  (hw : observe (clock (request G c p)) = phases L)

include hw

theorem heightForm_eq (x y v : Fin n) :
    Models (heightForm (request G c p) x.val y.val v.val) (altitude G L x y v) := by
  unfold heightForm
  dsimp only
  refine Eq.mp ?_ (maximum (0-sep (request G c p) x.val y.val,sep (request G c p) v.val x.val) (sep (request G c p) x.val y.val,sep (request G c p) v.val y.val-sep (request G c p) x.val y.val))
  congr 1
  funext t
  simp only [altitude,Subdivision.val,Aff.cast,Rat.cast_sub,Rat.cast_zero,sep_eq G c p hw]
  congr 1 <;> ring

theorem travelForm_eq (hc : ∀ i, 0 ≤ c i) (x y r v : Fin n) :
    Models (travelForm (request G c p) x.val y.val r.val v.val)
      (travel G (realWeights c) L (ceiling (request G c p) r.val) x y v) := by
  unfold travelForm
  dsimp only
  let a := request G c p
  let w := ceiling a r.val
  let z := dist a w v.val x.val
  refine Eq.mp ?_ (Aff.line (dist a w v.val y.val-z,z))
  congr 1
  funext t
  simp only [z,w,a,travel,mix,Subdivision.val,Aff.cast,Rat.cast_sub,dist_eq G c p hw hc]
  ring

theorem limits_eq (hc : ∀ i, 0 ≤ c i) (x y r v : Fin n) (N : ℕ) (l : ℚ)
    (s t : ℝ) (hst : s < t)
    (h : Clear (limits (request G c p) x.val y.val r.val v.val N l) s t) :
    let M : ℝ := ceiling (request G c p) r.val
    Fixed (altitude G L x y r) s t ∧ Fixed (progress G L x y r v) s t ∧
      Stable (small G (realWeights c) L M x y r v N l) s t ∧
      Stable (big G (realWeights c) L M x y r v l) s t := by
  let a := request G c p
  let u := heightForm a x.val y.val v.val
  let g := heightForm a x.val y.val r.val
  let q := scale (1/2) (sub (add (num (sep a r.val v.val)) u) g)
  have hu := heightForm_eq G c p hw x y v
  have hg := heightForm_eq G c p hw x y r
  have hq : Models q (progress G L x y r v) := by
    have hz := (((constant (sep a r.val v.val)).add hu).sub hg).scale (1/2)
    rw [show (sep a r.val v.val : ℝ) = _ from sep_eq G c p hw r v] at hz
    refine Eq.mp ?_ hz
    congr 1
    funext w
    simp only [progress,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring
  have ho := hu.sub hq
  have hd := travelForm_eq G c p hw hc x y r v
  simp only [limits,clear_append] at h
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := h
  have hA := (hq.add (ho.scale (Scan.gamma N))).compare (constant l) hst h₃
  have hB := (hd.add ho).compare (constant (13/10*l)) hst h₄
  have hC := hq.compare (constant (1188/1000*l)) hst h₅
  have hD := hd.compare ((constant (306/1000*l)).add (hq.sub ho)) hst h₆
  refine ⟨hg.fixed hst h₁,hq.fixed hst h₂,?_,?_⟩
  · rw [Scan.gamma_eq] at hA
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hB
    exact hA.and hB
  have he : (1188/1000 : ℝ) = Params.a := by norm_num [Params.a,Params.ε]
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,he] at hC hD
  exact hC.and hD

end Correct
end ForestBCR.Poly.Chart
