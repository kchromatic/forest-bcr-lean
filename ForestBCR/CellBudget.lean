import ForestBCR.ArcPieces

/-! # Charging the cells of a common directed subdivision -/
noncomputable section
namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r : V} {s t : ℝ}

def height (G : Network V E D) (L : List (Phase V E)) (r : V) (e : E ⊕ E) (t : ℝ) :=
  altitude G L (G.left (und e)) (G.right (und e)) r (start e t)

theorem lip (hist : G.History x P c L) (r : V) (e : E ⊕ E) (h : s ≤ t) :
    height G L r e s - height G L r e t ≤ (t-s)*arcCost c e := by
  let a := G.left (und e)
  let b := G.right (und e)
  have he : G.phi L a b ≤ arcCost c e := by
    have hu := priced hist (G:=G) (N:={und e}) (arc_eq (e:=Sum.inl (und e)) (mem_singleton_self _))
    cases e <;> simpa [price,src,dst,und,a,b,arcCost] using hu
  have hn := mul_nonneg (sub_nonneg.mpr h) (Window.phi_nn hist a b)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h))
  have h₁ : G.phi L r a - start e t * G.phi L a b ≤ height G L r e t := le_max_left ..
  have h₂ : G.phi L r b - (1-start e t) * G.phi L a b ≤ height G L r e t := le_max_right ..
  apply sub_le_iff_le_add.mpr
  change max (G.phi L r a - start e s * G.phi L a b)
    (G.phi L r b - (1-start e s)*G.phi L a b) ≤ _
  cases e <;> simp only [start,Sum.elim_inl,Sum.elim_inr] at h₁ h₂ ⊢ <;>
    exact max_le (by linarith only [hn,h₁]) (by linarith only [hn,h₂])

theorem Partition.raw_nn (z : Partition) (hist : G.History x P c L)
    (r : V) (e : E ⊕ E) (ht : t ∈ z.ticks) :
    0 ≤ z.raw G L r c e t := sub_nonneg.mpr (lip hist r e (z.left ht).2.1.le)

abbrev Mesh (E R : Type) := R → E ⊕ E → Partition

namespace Mesh
variable (z : Mesh E R)
abbrev Cell := Σ (r : R), Σ (e : E ⊕ E), ↥(z r e).ticks

def raw (G : Network V E D) (L : List (Phase V E)) (root : R → V) (c : E → ℝ)
    (u : z.Cell) := (z u.1 u.2.1).raw G L (root u.1) c u.2.1 u.2.2

variable {root : R → V} {y : Point E D R} [Fintype R]

omit [Fintype R] in
theorem raw_nonneg (hist : G.History x P c L) (root : R → V) (u : z.Cell) :
    0 ≤ z.raw G L root c u :=
  (z u.1 u.2.1).raw_nn hist _ _ u.2.2.property

def allot (G : Network V E D) (L : List (Phase V E)) (root : R → V) (c : E → ℝ)
    (y : Point E D R) (u : z.Cell) := z.raw G L root c u * arcs y u.1 u.2.1

theorem allot_nn (hist : G.History y.total P c L) (hv : G.Valid root y)
    (u : z.Cell) : 0 ≤ z.allot G L root c y u :=
  mul_nonneg (z.raw_nonneg hist _ _) (hv.arc_nn ..)

theorem total [Fintype D] (hist : G.History y.total P c L) (root : R → V) :
    ∑ u, z.allot G L root c y u = (G.stats root y c L).excess := by
  rw [← hist.excess root,Fintype.sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  simp only [allot,raw,← sum_mul]
  rw [sum_coe_sort,(z r e).raw_sum hist]
end Mesh
end ForestBCR.Subdivision
