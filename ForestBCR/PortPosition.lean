import ForestBCR.LocationTrace

/-! # Physical port positions up to the two endpoints of a location cell

The coordinate formula depends on the height of the cut and on the
oriented edge alone. This makes the one-sided limits of contacts from
different labels coincide without any topological assumptions.
-/
noncomputable section
namespace ForestBCR.Segments
open Network Finset Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i a b : V} {s t u : ℝ} {e : E ⊕ E}
    {y z : Node G L r} (hist : G.History x P c L)

namespace Node
include hist
theorem increasing (hy : OnPath r a b s y) (hz : OnPath r a b t z)
    (hst : s ≤ t) (hi : y.along i < z.along i) :
    0 < G.phi L a b ∧ y.shared i ≤ G.phi L r a - s*G.phi L a b ∧
    G.phi L r a - t*G.phi L a b ≤ z.shared i ∧
    G.stem L r a b ≤ z.shared i := by
  have hh : z.shared i < y.shared i := by unfold along at hi;linarith
  have h₀ := Window.phi_nn hist a b
  have ht := mul_le_mul_of_nonneg_right hst h₀
  have hd := G.sep_identity L r a b
  have h₁ := hy.height
  have h₂ := hz.height
  have h₃ : G.phi L r a - t*G.phi L a b ≤ z.z := by rw [h₂];exact le_max_left ..
  have h₄ : G.phi L r b - (1-t)*G.phi L a b ≤ z.z := by rw [h₂];exact le_max_right ..
  have h₅ : G.phi L r a - s*G.phi L a b ≤ y.z := by rw [h₁];exact le_max_left ..
  have h₆ : G.phi L r b - (1-s)*G.phi L a b ≤ y.z := by rw [h₁];exact le_max_right ..
  have ha := hist.branch r i a b
  have hb := hist.branch r i b a
  rw [stem_comm G L r b a] at hb
  have he : y.endpt = a ∧ y.z = G.phi L r a - s*G.phi L a b := by
    rcases hy.left with h|⟨he,hz'⟩
    · exact h
    exfalso
    apply hh.not_ge
    unfold shared;rw [he]
    rcases hz.left with ⟨hl,hl'⟩|⟨hl,hl'⟩
    · rw [hl]
      refine le_min ((min_le_left ..).trans (by linarith)) ?_
      apply le_trans _ hb
      rw [min_comm]
      exact min_le_min le_rfl (by linarith)
    rw [hl];exact min_le_min (by linarith) le_rfl
  have hl : y.shared i ≤ G.stem L r i a := by
    unfold shared;rw [he.1];exact min_le_right ..
  have hsb : G.stem L r a b ≤ z.z := by linarith only [h₃,h₄,hd]
  have hle : G.stem L r a b ≤ z.shared i := by
    by_contra! h
    apply hh.not_ge
    by_cases h' : y.shared i ≤ G.stem L r a b
    · unfold shared
      apply le_min (h'.trans hsb)
      rcases hz.left with ⟨h'',_⟩|⟨h'',_⟩
      · rw [h''];exact hl
      rw [h''];exact (le_min hl h').trans ha
    exfalso
    apply h.not_ge
    unfold shared
    apply le_min hsb
    have hu := (le_of_not_ge h').trans hl
    rcases hz.left with ⟨h'',_⟩|⟨h'',_⟩
    · rw [h''];exact hu
    rw [h''];exact (le_min hu le_rfl).trans ha
  have hlow : G.phi L r a - t*G.phi L a b ≤ z.shared i := by
    rcases hz.left with ⟨hz',_⟩|⟨_,hz'⟩
    · unfold shared
      rw [hz']
      have hn := hh.trans_le hl
      unfold shared at hn;rw [hz'] at hn
      exact le_min h₃ (h₃.trans (lt_of_not_ge (fun h => hn.ne (min_eq_right h))).le)
    exact le_trans (by linarith only [hd,hz',h₃]) hle
  have hhigh : y.shared i ≤ G.phi L r a - s*G.phi L a b :=
    (min_le_left ..).trans he.2.le
  exact ⟨lt_of_le_of_ne h₀ (by intro h;rw [← h] at hlow hhigh;linarith),hhigh,hlow,hle⟩
end Node

def fraction (G : Network V E D) (L : List (Phase V E)) (r : V) (e : E ⊕ E) (depth : ℝ) :=
  (G.phi L r (G.src e) - depth) / G.phi L (G.src e) (G.dst e)

def portPoint (G : Network V E D) (L : List (Phase V E)) (r : V) (e : E ⊕ E) (depth : ℝ) :=
  atEdge G (und e) (start e (fraction G L r e depth))

include hist
theorem arc_price (e : E ⊕ E) :
    G.phi L (G.src e) (G.dst e) ≤ arcCost c e := by
  rw [show arcCost c e = c (und e) by cases e <;> rfl]
  simpa only [price,sum_singleton] using
    (priced hist (N:={und e}) (arc_eq (G:=G) (e:=e) (mem_singleton_self _)))

theorem fraction_in (hy : Node.OnPath r (G.src e) (G.dst e) s y)
    (hz : Node.OnPath r (G.src e) (G.dst e) t z)
    (hst : s ≤ t) (hi : y.along i < z.along i)
    (hl : y.along i ≤ u) (hr : u ≤ z.along i) :
    let depth := G.phi L r i - u
    let w := fraction G L r e depth
    s ≤ w ∧ w ≤ t ∧
    y.z - depth ≤ (w-s)*arcCost c e ∧ depth - z.z ≤ (t-w)*arcCost c e := by
  obtain ⟨hpos,ha,hb,hc⟩ := Node.increasing hist hy hz hst hi
  unfold Node.along at hl hr
  let d := G.phi L r i - u
  let w := fraction G L r e d
  have hw : w * G.phi L (G.src e) (G.dst e) = G.phi L r (G.src e) - d :=
    div_mul_cancel₀ _ hpos.ne'
  have h₁ : s ≤ w := le_of_mul_le_mul_right (by unfold d at hw;linarith only [ha,hw,hl]) hpos
  have h₂ : w ≤ t := le_of_mul_le_mul_right (by unfold d at hw;linarith only [hb,hw,hr]) hpos
  refine ⟨h₁,h₂,le_trans ?_ (mul_le_mul_of_nonneg_left (arc_price hist e) (sub_nonneg.mpr h₁)),
    le_trans ?_ (mul_le_mul_of_nonneg_left (arc_price hist e) (sub_nonneg.mpr h₂))⟩
  · have hh := hy.height
    have he := G.sep_identity L r (G.src e) (G.dst e)
    change y.z - d ≤ (w-s)*_
    rcases max_choice (G.phi L r (G.src e) - s*G.phi L (G.src e) (G.dst e))
      (G.phi L r (G.dst e) - (1-s)*G.phi L (G.src e) (G.dst e)) with h|h <;>
      linarith only [hh,h,he,ha,hc,hw,show z.shared i < y.shared i by unfold Node.along at hi;linarith]
  · have hh := hz.height
    rw [eq_comm] at hh
    change d - z.z ≤ (t-w)*_
    linarith only [hw,(max_le_iff.mp hh.le).1]
end ForestBCR.Segments
