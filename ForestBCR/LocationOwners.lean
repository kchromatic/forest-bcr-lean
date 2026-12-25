import ForestBCR.LocationSuffix
import ForestBCR.PortEnds
import ForestBCR.Passage

/-!
When an owner expires before its child, the contact is a descent on
the original A path. This deduction uses the actual primary, activity
and orientation tests at the child cell. The contact can be either
one-sided limit, even at the last instant of the owner's life.
-/
noncomputable section
namespace ForestBCR.Pruning.Run.Sheet
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {B : Finset ℝ} {i : C}
    {b : Sheet.Children w I} {d : b.Marks} {x θ : ℝ}

namespace Mosaic
variable (m : s.Mosaic B) (hist : H.G.History H.x.total P c L)
    (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (a : s.Owners l h) {t : T} {e : E ⊕ E} {j : D} {Q : AP E}

omit [Fintype I] [LinearOrder I] [Fintype T] [LinearOrder J] in
lemma support (h₁ : (a i).traffic (j,Q) e ≠ 0) :
    e ∈ Q ∧ Route H.G.src H.G.dst (H.root (s.row i))
      (seatLoc l h (s.row i) (a i).tag (a i).side j) Q := by
  obtain ⟨_,he,_,_,hp⟩ := (a i).supports _ _ h₁
  exact ⟨he,(a i).packing.support j Q (hp ▸ h₁)⟩

include hist hs hk
omit [Fintype I] [LinearOrder I] [Fintype T] [LinearOrder J] in
lemma expired {r u z y} (h₁ : (a i).traffic (j,Q) e ≠ 0) (hu : s.Along i r u)
    (hl : y ≤ m.lo i u) (hx : H.G.meetTime L j < y)
    (h₀ : m.lo i u ≤ z) (h₂ : z ≤ m.hi i u) :
    (a i).tag = none ∧ (a i).side = true ∧
      link H.G c (H.G.meetTime L j + H.excessPrice L (s.row i) c Q)
        (place H.G L (H.root r) (H.loc u) e z) (site (H.root (s.row i))) := by
  obtain ⟨hj,_,he,hf,_⟩ := (a i).supports _ _ h₁
  obtain ⟨hr,hsplit⟩ := hu
  subst r
  have hu : s.Along i (s.row i) u := ⟨rfl,hsplit⟩
  have hroot : H.root (s.row i) ∈ s.part i := by
    by_contra hn
    have hh := ((a i).other hn _ hj).1
    have ho := live_owner hist hs hk (i:=i) (s:=s) (j:=j) hh
    exact hx.not_ge (hl.trans ((m.strict i u).le.trans ((m.ascent hist hu hn).trans ho)))
  obtain ⟨ht,hs',hh⟩ := (a i).root hroot
  have ht' := hist.alive (j:=j) (Q:=s.phase i) (hh ▸ hj)
  have hd : H.G.phi L (H.root (s.row i)) (H.loc u) - z ≤ H.G.meetTime L j :=
    (sub_le_sub le_rfl h₀).trans ((m.descent hist hu hroot).trans ht')
  obtain ⟨he',hQ⟩ := support a h₁
  let d := m.location hist i
  have hv : d.forward (H.root (s.row i)) e := (d.forward_iff _ _).mpr ⟨he,hf⟩
  have hp := d.across hist hv.1 hv.2
  refine ⟨ht,hs',owner_suffix hist hQ he' hd (hp.1.trans hp.2)
    (d.within hist hv.1 hsplit hv.2 ?_ ?_)⟩
  · rw [show d.phase.prior = s.phase i from m.loc_phase hist i]
    exact (m.fits hu).1.trans h₀
  · rw [show d.phase.prior = s.phase i from m.loc_phase hist i]
    exact h₂.trans (m.fits hu).2

omit [Fintype I] in
theorem onOwners (z : Children.EndsAt d c x θ)
    (paint : ∀ i t e, b.Active x i t → b.hit i t = some e →
      s.Along i (w.row t) (w.label t) ∧ (v.v t).l ≤ m.lo i (w.label t) ∧
      ∃ u, m.lo i (w.label t) ≤ u ∧ u ≤ m.hi i (w.label t) ∧
        z.stop t = place H.G L (H.root (w.row t)) (H.loc (w.label t)) e u) :
    Children.OnOwners a z := by
  constructor
  · intro i t e j Q h₁ h₂ h₃ q _ _
    obtain ⟨hu,_,p,_,_,hp⟩ := paint i t e h₁ h₂
    obtain ⟨he,hQ⟩ := support a h₃
    rw [hp,← hu.1]
    exact owner_paint hQ he _ _ _
  · intro i t e j Q h₁ h₂ h₃ hm
    obtain ⟨hu,hl,p,hp,hp',he⟩ := paint i t e h₁ h₂
    rw [he];exact m.expired hist hs hk a h₃ hu hl hm hp hp'

end Mosaic
end ForestBCR.Pruning.Run.Sheet
