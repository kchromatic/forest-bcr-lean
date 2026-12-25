import ForestBCR.PortPosition
import ForestBCR.Directed

/-! # First passages in an auxiliary trace

The selector is in the open interval whose combinatorial choices are
used. The coordinate may be either endpoint. Splitting at a vertex
assigns all lower selectors to the first trace, all higher selectors to
the second. This works even if the second trace initially turns back.
-/
noncomputable section
namespace ForestBCR.Segments
open Network Finset Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c : E → ℝ}
    {L : List (Phase V E)} {r i : V} {s t u v a b l h : ℝ} {e : E ⊕ E}
    {y z : Sample G L r} {Q : Finset (E ⊕ E)}

def window (cuts : Finset ℝ) (s t a u : ℝ) :=
  ∃ l h, s ≤ l ∧ h ≤ t ∧ l < a ∧ a < h ∧ l ≤ u ∧ u ≤ h ∧ Gap cuts l h

variable {F T : Finset ℝ}
namespace window
theorem inside (h : window F s t a u) : s < a ∧ a < t ∧ s ≤ u ∧ u ≤ t := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h
  exact ⟨h₁.trans_lt h₃,h₄.trans_le h₂,h₁.trans h₅,h₆.trans h₂⟩

theorem side (h : window (insert v (F ∪ T)) s t a u) :
    (a < v ∧ window F s v a u) ∨ (v < a ∧ window T v t a u) := by
  obtain ⟨l,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  rcases le_or_gt h v with hh|hh
  · exact Or.inl ⟨h₄.trans_le hh,l,h,h₁,hh,h₃,h₄,h₅,h₆,
      h₇.sub (subset_union_left.trans (subset_insert ..))⟩
  have hl : v ≤ l := le_of_not_gt fun h => h₇ _ h hh (mem_insert_self ..)
  exact Or.inr ⟨hl.trans_lt h₃,l,h,hl,h₂,h₃,h₄,h₅,h₆,
    h₇.sub (subset_union_right.trans (subset_insert ..))⟩
end window

def place (G : Network V E D) (L : List (Phase V E)) (r i : V) (e : E ⊕ E) (u : ℝ) :=
  portPoint G L r e (G.phi L r i - u)

structure Crossing (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (r i : V) (Q : Finset (E ⊕ E)) (y z : Sample G L r) (w m : ℝ) where
  cuts : Finset ℝ
  pick : ℝ → Option (E ⊕ E)
  time : ℝ → ℝ → ℝ
  walk : link G c w y.paint z.paint
  lip : y.pt.z - z.pt.z ≤ w
  forward : ∀ a u e, window cuts (y.pt.along i) (z.pt.along i) a u → pick a = some e →
    e ∈ Q ∧ ∀ d : Location G L, splits d.part i r → d.coord r i = u → d.forward r e
  pre : ∀ a u e, window cuts (y.pt.along i) (z.pt.along i) a u → pick a = some e →
    link G c (time a u) y.paint (place G L r i e u) ∧ y.pt.z - (G.phi L r i - u) ≤ time a u
  post : ∀ a u e, window cuts (y.pt.along i) (z.pt.along i) a u → pick a = some e →
    link G c (w - time a u) (place G L r i e u) z.paint ∧ (G.phi L r i - u) - z.pt.z ≤ w - time a u
  between : ∀ a b u v e e', window cuts (y.pt.along i) (z.pt.along i) a u →
    window cuts (y.pt.along i) (z.pt.along i) b v → pick a = some e → pick b = some e' →
    a ≤ b → u ≤ v → link G c (time b v - time a u) (place G L r i e u) (place G L r i e' v)
  loss : ∀ {I : Type} (A : Finset I) (l h a : I → ℝ), DisjointLevels l h →
    (∀ j ∈ A, y.pt.along i ≤ l j ∧ h j ≤ z.pt.along i ∧ l j < a j ∧ a j < h j ∧
      Gap cuts (l j) (h j) ∧ pick (a j) = none) → ∑ j ∈ A, (h j - l j) ≤ m

namespace Crossing
variable {w m : ℝ}

def jump (hw : link G c w y.paint z.paint) (hh : y.pt.z - z.pt.z ≤ w)
    (hm : max (z.pt.along i - y.pt.along i) 0 ≤ m) : Crossing G c L r i Q y z w m where
  cuts := ∅
  pick _ := none
  time _ _ := 0
  walk := hw
  lip := hh
  forward _ _ _ _ h := by contradiction
  pre _ _ _ _ h := by contradiction
  post _ _ _ _ h := by contradiction
  between _ _ _ _ _ _ _ _ h := by contradiction
  loss := by
    intro I A l h a hd ha
    rcases A.eq_empty_or_nonempty with h₀|⟨j,hj⟩
    · simpa [h₀] using (le_max_right ..).trans hm
    have hu := ha j hj
    exact (hd.bound A ((hu.1.trans (hu.2.2.1.trans hu.2.2.2.1).le).trans hu.2.1)
      (fun j hj => (ha j hj).1) (fun j hj => (ha j hj).2.1)
      (fun j hj => ((ha j hj).2.2.1.trans (ha j hj).2.2.2.1).le)).trans ((le_max_left ..).trans hm)

variable {x : E → ℝ} {P : Finset E}
theorem keep (hist : G.History x P c L) (hw : link G c w y.paint z.paint)
    (hh : y.pt.z - z.pt.z ≤ w) (hf : Trace.follows hist i Q y z w) :
    Nonempty (Crossing G c L r i Q y z w 0) := by
  by_cases hi : y.pt.along i < z.pt.along i
  case neg => exact ⟨jump hw hh (max_le (sub_nonpos.mpr (not_lt.mp hi)) le_rfl)⟩
  rcases hf with h|⟨e,he,s,t,hs,ht,hst,rfl,rfl,rfl⟩
  · exact (hi.ne h.1).elim
  have hy := Sample.arc_path hist r e hs
  have hz := Sample.arc_path hist r e ht
  let f (u) := fraction G L r e (G.phi L r i - u)
  have heq {a u} (hu : window ∅ ((Sample.arc hist r e hs).pt.along i) ((Sample.arc hist r e ht).pt.along i) a u) :=
    fraction_in hist hy hz hst hi hu.inside.2.2.1 hu.inside.2.2.2
  have hf {a u} (hu : window ∅ ((Sample.arc hist r e hs).pt.along i) ((Sample.arc hist r e ht).pt.along i) a u) : Blend (f u) :=
    ⟨hs.1.trans (heq hu).1,(heq hu).2.1.trans ht.2⟩
  refine ⟨∅,fun _ => some e,fun _ u => (f u - s) * arcCost c e,hw,hh,?_,?_,?_,?_,?_⟩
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

end Crossing
end ForestBCR.Segments
