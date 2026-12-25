import ForestBCR.LocationPort
import ForestBCR.Advance

/-!
Physical realization of a retained crossing. Subdivide the traversed
piece at the port. Both halves admit links with exactly the original
total budget, and each separately pays the drop in height.
-/
noncomputable section
namespace ForestBCR
open Network Finset Segments Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i j a b : V} {s t : ℝ} {y z : Sample G L r}
    {Q : Finset (E ⊕ E)} {w : ℝ}

namespace Segments.Sample
variable (hist : G.History x P c L)

def arc (r : V) (e : E ⊕ E) (hs : Blend s) :=
  Sample.interior hist r (und e) (start_mem e hs)

theorem arc_path (r : V) (e : E ⊕ E) (hs : Blend s) :
    Node.OnPath r (G.src e) (G.dst e) s (arc hist r e hs).pt := by
  have hh : Node.OnPath r (G.left (und e)) (G.right (und e)) (start e s) (arc hist r e hs).pt :=
    (Node.edge_node hist _ _ _ (start_mem e hs)).choose_spec
  rcases e with e|e
  · exact hh
  have hv := hh.reverse
  simp only [start,Sum.elim_inr,sub_sub_cancel] at hv
  exact hv

theorem arc_step (r : V) (e : E ⊕ E) (hs : Blend s) (ht : Blend t) (hle : s ≤ t) :
    (arc hist r e hs).pt.z - (arc hist r e ht).pt.z ≤ (t-s)*arcCost c e ∧
    link G c ((t-s)*arcCost c e) (arc hist r e hs).paint (arc hist r e ht).paint := by
  constructor
  · have hh (t) (ht : Blend t) : (arc hist r e ht).pt.z = Subdivision.height G L r e t :=
      (Node.edge_node hist _ _ _ (start_mem e ht)).choose_spec.height
    rw [hh,hh];exact lip hist r e hle
  · rcases e with e|e
    · exact (Sample.step hist e hs ht hle r).2
    · have h' : start (Sum.inr e) t ≤ start (Sum.inr e) s :=
        sub_le_sub_left hle 1
      have hh := (Sample.step hist e (start_mem _ ht) (start_mem _ hs) h' r).2.symm
      rw [show start (Sum.inr e) s - start (Sum.inr e) t = t-s by
        simp only [start,Sum.elim_inr];ring] at hh
      exact hh
end Segments.Sample

namespace Network.Location
variable (d : Location G L) (hist : G.History x P c L)

def forward (d : Location G L) (r : V) (e : E ⊕ E) :=
  splits d.part (G.src e) r ∧ ¬splits d.part (G.dst e) r

def fraction (d : Location G L) (r : V) (e : E ⊕ E) := d.port r (G.src e) (G.dst e)

def place (d : Location G L) (r : V) (e : E ⊕ E) :=
  atEdge G (und e) (start e (d.fraction r e))

omit [Fintype E] in
theorem forward_iff (r : V) (e : E ⊕ E) :
    d.forward r e ↔
      G.src e ∈ (if r ∈ d.part then d.partᶜ else d.part) ∧
      G.dst e ∉ (if r ∈ d.part then d.partᶜ else d.part) := by
  by_cases hr : r ∈ d.part <;> simp [forward,splits,hr]

include hist
theorem arc_position {e} (hi : splits d.part i r) (he : d.forward r e) (hs : Blend s) :
    ((Sample.arc hist r e hs).pt.along i = d.coord r i ↔ s = d.fraction r e) :=
  (d.directed hist hi he.1 he.2 (Sample.arc_path hist r e hs)).2.1

theorem arc_hit {e} (hi : splits d.part i r) (he : d.forward r e) :
    ∃ hp : Blend (d.fraction r e), (Sample.arc hist r e hp).pt.along i = d.coord r i ∧
      (Sample.arc hist r e hp).pt.z = d.depth r i ∧ (Sample.arc hist r e hp).paint = d.place r e := by
  have hh := d.port_interior hist he.1 he.2
  have hp : Blend (d.fraction r e) := ⟨hh.1.le,hh.2.le⟩
  have hx := d.at_port hist hi he.1 he.2 (Sample.arc_path hist r e hp)
  exact ⟨hp,hx.1,hx.2.1,rfl⟩

theorem retained (hi : splits d.part i r) (h : Trace.follows hist i Q y z w)
    (hy : y.pt.along i ≤ d.coord r i) (hz : d.coord r i ≤ z.pt.along i)
    (hh : y.pt.along i < z.pt.along i) :
    ∃ e ∈ Q, d.forward r e ∧ ∃ w₁ w₂ : ℝ, w₁ + w₂ = w ∧
      link G c w₁ y.paint (d.place r e) ∧ link G c w₂ (d.place r e) z.paint ∧
      y.pt.z - d.depth r i ≤ w₁ ∧ d.depth r i - z.pt.z ≤ w₂ := by
  rcases h with h | ⟨e,he,s,t,hs,ht,hst,rfl,rfl,rfl⟩
  · exact (hh.ne h.1).elim
  obtain ⟨ha,hb,h₁,h₂⟩ := d.crossing hist hi (Sample.arc_path hist r e hs)
    (Sample.arc_path hist r e ht) hst hy hz hh
  obtain ⟨hp,_,h₃,h₄⟩ := d.arc_hit hist hi (e:=e) ⟨ha,hb⟩
  have hl := Sample.arc_step hist r e hs hp h₁
  have hr := Sample.arc_step hist r e hp ht h₂
  rw [h₃,h₄] at hl hr
  exact ⟨e,he,⟨ha,hb⟩,_,_,by ring,hl.2,hr.2,hl.1,hr.1⟩

end Network.Location
end ForestBCR
