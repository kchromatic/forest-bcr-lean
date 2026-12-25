import ForestBCR.ScanMarks

/-!
# Identifying the physical edge used by a forward retained step

The real crossing lemma provides existence. Here the identity of
the chosen edge and the absence of additional cuts are recorded as
well, so that no geometric choice enters the machine input.
-/

noncomputable section
namespace ForestBCR.Segments.Crossing
open Network Finset Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V}
    {Q : Finset (E ⊕ E)} {e : E ⊕ E} {s t : ℝ} {hs : Blend s} {ht : Blend t}

lemma forward_step (hist : G.History x P c L)
    (hw : link G c ((t-s) * arcCost c e) (Sample.arc hist r e hs).paint (Sample.arc hist r e ht).paint)
    (hh : (Sample.arc hist r e hs).pt.z - (Sample.arc hist r e ht).pt.z ≤ (t-s) * arcCost c e)
    (he : e ∈ Q) (hst : s ≤ t)
    (hi : (Sample.arc hist r e hs).pt.along i < (Sample.arc hist r e ht).pt.along i) :
    ∃ p : Crossing G c L r i Q (Sample.arc hist r e hs) (Sample.arc hist r e ht)
      ((t-s) * arcCost c e) 0, p.cuts = ∅ ∧ ∀ u, p.pick u = some e := by
  have hy := Sample.arc_path hist r e hs
  have hz := Sample.arc_path hist r e ht
  let f (u) := fraction G L r e (G.phi L r i - u)
  have heq {a u} (hu : window ∅ ((Sample.arc hist r e hs).pt.along i) ((Sample.arc hist r e ht).pt.along i) a u) :=
    fraction_in hist hy hz hst hi hu.inside.2.2.1 hu.inside.2.2.2
  have hf {a u} (hu : window ∅ ((Sample.arc hist r e hs).pt.along i) ((Sample.arc hist r e ht).pt.along i) a u) : Blend (f u) :=
    ⟨hs.1.trans (heq hu).1,(heq hu).2.1.trans ht.2⟩
  refine ⟨⟨∅,fun _ => some e,fun _ u => (f u - s) * arcCost c e,hw,hh,?_,?_,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro a u e' hu he'
    obtain rfl := Option.some.inj he'
    refine ⟨he,fun d hd hd' => ?_⟩
    have hh := hu.inside
    obtain ⟨h₁,h₂,_⟩ := d.crossing hist hd hy hz hst
      (hd'.symm ▸ hh.2.2.1) (hd'.symm ▸ hh.2.2.2) hi
    exact ⟨h₁,h₂⟩
  · intro a u e' hu he'
    obtain rfl := Option.some.inj he'
    exact ⟨point_link hist r _ hs (hf hu) (heq hu).1,(heq hu).2.2.1⟩
  · intro a u e' hu he'
    obtain rfl := Option.some.inj he'
    rw [show (t-s)*arcCost c e - (f u-s)*arcCost c e = (t-f u)*arcCost c e by ring]
    exact ⟨point_link hist r _ (hf hu) ht (heq hu).2.1,(heq hu).2.2.2⟩
  · intro a b u v e' e'' hu hv h₁ h₂ _ huv
    obtain rfl := Option.some.inj h₁
    obtain rfl := Option.some.inj h₂
    rw [show (f v-s)*arcCost c e - (f u-s)*arcCost c e = (f v-f u)*arcCost c e by ring]
    have hle : f u ≤ f v :=
      div_le_div_of_nonneg_right (sub_le_sub_left (sub_le_sub_left huv _) _) (Window.phi_nn hist ..)
    exact point_link hist r e (hf hu) (hf hv) hle
  · intro I A l h a hd ha
    exact (sum_eq_zero fun j hj => by have h := (ha j hj).2.2.2.2.2;contradiction).le


end ForestBCR.Segments.Crossing
end
