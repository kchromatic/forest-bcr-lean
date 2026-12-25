import ForestBCR.Orientation

/-!
A finite flow description of each single-sink packing test.
The conservation equations have one index per vertex. Prove the
equivalence over the reals by summing simple paths in one direction
and by summing conservation equations on a shore in the other.
-/
noncomputable section
namespace ForestBCR.Routing
open Finset Pruning
open scoped Classical
variable {V A I : Type} {a b : A → V} {s : I → V} {r : V}
    {x f : A → ℝ} {d : I → ℝ} {w : I → Finset A → ℝ}

def delta (v u : V) : ℝ := if u = v then 1 else 0

variable [Fintype A] [Fintype I]

structure ArcFlow (a b : A → V) (x : A → ℝ) (r : V) (s : I → V) (d : I → ℝ)
    (f : A → ℝ) : Prop where
  nn : ∀ e, 0 ≤ f e
  bound : ∀ e, f e ≤ x e
  divergence : ∀ v, (∑ e, f e * (delta v (a e) - delta v (b e))) =
    ∑ i, d i * (delta v (s i) - delta v r)

def totalFlow (w : I → Finset A → ℝ) (e : A) :=
  ∑ i, ∑ P, if e ∈ P then w i P else 0

theorem Packing.arcFlow (h : Packing a b x r s d w) :
    ArcFlow a b x r s d (totalFlow w) := by
  refine ⟨fun e => sum_nonneg fun i _ => sum_nonneg fun P _ =>
    by split <;> first | apply h.nn | exact le_rfl,h.cap,fun v => ?_⟩
  simp only [totalFlow,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,← h.amount,sum_mul]
  refine sum_congr rfl fun P _ => ?_
  by_cases hn : w i P = 0
  · simp [hn]
  have hh := (h.support i P hn).telescope (delta v)
  rw [← hh,mul_sum]
  simp [ite_mul]

theorem ArcFlow.on_shore (h : ArcFlow a b x r s d f) (U : Finset V) :
    (∑ e, f e * ((if a e ∈ U then 1 else 0) - (if b e ∈ U then 1 else 0))) =
      ∑ i, d i * ((if s i ∈ U then 1 else 0) - (if r ∈ U then 1 else 0)) := by
  have hh := sum_congr (s₁:=U) rfl (fun v _ => h.divergence v)
  have he (u) : (∑ v ∈ U, delta v u) = if u ∈ U then 1 else 0 := by simp [delta]
  rw [sum_comm,sum_comm (s:=U)] at hh
  simpa only [← mul_sum,sum_sub_distrib,he] using hh

theorem ArcFlow.cuts (h : ArcFlow a b x r s d f) : Simultaneous a b x r s d := by
  intro U hr
  have hh := h.on_shore U
  simp only [hr,ite_false,sub_zero,mul_ite,mul_one,mul_zero] at hh
  rw [← hh]
  refine sum_le_sum fun e _ => ?_
  have hn := h.nn e
  have hb := h.bound e
  by_cases ha : a e ∈ U <;> by_cases hc : b e ∈ U <;>
    simp [leaves,ha,hc] <;> linarith

theorem flow_iff [Fintype V] (hx : ∀ e, 0 ≤ x e) (hd : ∀ i, 0 ≤ d i) :
    Simultaneous a b x r s d ↔ ∃ f, ArcFlow a b x r s d f := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := route_all h hx hd
    exact ⟨_,hw.arcFlow⟩
  exact fun ⟨_,h⟩ => h.cuts

end ForestBCR.Routing

namespace ForestBCR.Network
open Finset Routing Pruning
open scoped Classical
variable {V D E R : Type} [Fintype V] [Fintype E] [Fintype R]
    {G : Network V E D} {x : Point E D R} {root : R → V}

def pickEnd (G : Network V E D) (i : D) (b : Bool) :=
  if b then G.second i else G.first i

omit [Fintype V] [Fintype E] in
lemma meet_iff (G : Network V E D) (i) (U) :
    G.meet U i ↔ ∃ b, G.pickEnd i b ∈ U := by
  simp [meet,pickEnd]

structure Tests (G : Network V E D) (root : R → V) (x : Point E D R)
    (f : R → D → Bool → (E ⊕ E) → ℝ) : Prop where
  nn : ∀ r e, 0 ≤ arcs x r e
  p : ∀ i r, 0 ≤ x.p i r
  mass : ∀ i, ∑ r, x.p i r = 1
  flow : ∀ r i b, ArcFlow G.src G.dst (arcs x r) (root r)
    (fun _ : Unit => G.pickEnd i b) (fun _ => x.p i r) (f r i b)

theorem tests_iff : G.Valid root x ↔ ∃ f, G.Tests root x f := by
  constructor
  · intro h
    have hh (r i b) : ∃ f, ArcFlow G.src G.dst (arcs x r) (root r)
        (fun _ : Unit => G.pickEnd i b) (fun _ => x.p i r) f := by
      apply (flow_iff (h.arc_nn r) (fun _ => h.p i r)).mp
      intro U hr
      rw [arcs_out]
      by_cases hv : G.pickEnd i b ∈ U
      · simpa [hv] using h.cut r i U hr ((G.meet_iff _ _).mpr ⟨b,hv⟩)
      simpa [hv,arcs] using G.out_nn (arcs x r) (h.arc_nn r) U
    choose f hf using hh
    exact ⟨f,h.arc_nn,h.p,h.mass,hf⟩
  rintro ⟨f,h⟩
  refine ⟨fun r e => h.nn r (.inl e),fun r e => h.nn r (.inr e),h.p,h.mass,?_⟩
  intro r i U hr hm
  obtain ⟨b,hb⟩ := (G.meet_iff _ _).mp hm
  have hh := (h.flow r i b).cuts U hr
  simpa [hb,arcs_out] using hh

end ForestBCR.Network
