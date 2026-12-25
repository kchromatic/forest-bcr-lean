import ForestBCR.Location
import ForestBCR.ArcGrid

/-!
Physical ports. The edge map used here has constant speed between the
images of its endpoints and agrees with the affine-grid construction.
Each forward crossing has a unique parameter, independent of the label
whose route determines the projection. The statement includes partial
traversals of either orientation of an edge.
-/
noncomputable section
namespace ForestBCR
open Network Finset Segments Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i j a b : V} {s t : ℝ} {y z : Node G L r}

lemma Network.phi_swap (G : Network V E D) (L : List (Phase V E)) (a b : V) :
    G.phi L a b = G.phi L b a := by
  rw [sep_identity G L a a b,sep_identity G L a b a,stem_comm G L a b a];ring

lemma Segments.Node.OnPath.reverse (h : Node.OnPath r a b s y) :
    Node.OnPath r b a (1-s) y := by
  refine ⟨?_,?_,?_⟩
  · intro v
    have hh := h.dist v
    unfold mix at *;linarith
  · rw [h.height,phi_swap G L b a,sub_sub_cancel,max_comm]
  · rw [phi_swap G L b a,sub_sub_cancel,or_comm]
    exact h.left

namespace Network.Location

def port (d : Location G L) (r a b : V) := d.coord r a / G.phi L a b

variable [Fintype E] (d : Location G L) (hist : G.History x P c L)
include hist

theorem across (ha : splits d.part a r) (hb : ¬splits d.part b r) :
    0 < d.coord r a ∧ d.coord r a < G.phi L a b := by
  have hh := (d.side hist ha b).2 hb
  have he := G.sep_identity L r a b
  have ht := hist.stem_upper r b a
  rw [stem_comm G L r b a] at ht
  unfold projection at hh
  exact ⟨(d.interior_coord hist ha).1,by linarith⟩

theorem port_interior (ha : splits d.part a r) (hb : ¬splits d.part b r) :
    0 < d.port r a b ∧ d.port r a b < 1 := by
  obtain ⟨hl,hh⟩ := d.across hist ha hb
  exact ⟨div_pos hl (hl.trans hh),(div_lt_one (hl.trans hh)).mpr hh⟩

theorem directed (hi : splits d.part i r) (ha : splits d.part a r) (hb : ¬splits d.part b r)
    (hy : Node.OnPath r a b s y) :
    (y.along i < d.coord r i ↔ s < d.port r a b) ∧
    (y.along i = d.coord r i ↔ s = d.port r a b) ∧
    (d.coord r i < y.along i ↔ d.port r a b < s) := by
  have h₁ := (d.stem_side hist hi a).1 ha
  have h₂ := (d.stem_side hist hi b).2 hb
  have h₃ := (d.stem_side hist ha b).2 hb
  have he := d.depth_eq hist hi ha
  have hp := d.across hist ha hb
  have ht := hp.1.trans hp.2
  rw [port,lt_div_iff₀ ht,eq_div_iff ht.ne',div_lt_iff₀ ht]
  unfold Node.along Node.shared
  unfold depth at h₁ h₂ h₃ he
  rcases hy.left with ⟨hv,hz⟩|⟨hv,hz⟩
  · rw [hv,hz]
    rcases min_choice (G.phi L r a - s * G.phi L a b) (G.stem L r i a) with h|h <;>
      rw [h] <;> refine ⟨?_,?_,?_⟩ <;> constructor <;> intro hh <;>
        linarith only [h,hh,h₁,he,min_le_left (G.phi L r a - s * G.phi L a b) (G.stem L r i a)]
  · have hh := hy.height
    rw [hv]
    have hm := le_max_left (G.phi L r a - s*G.phi L a b)
      (G.phi L r b - (1-s)*G.phi L a b)
    have h₄ := G.sep_identity L r a b
    have hl := min_le_right y.z (G.stem L r i b)
    refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;>
      linarith only [h,hl,h₂,h₃,h₄,hh,hz,hm]

theorem same_far (hi : splits d.part i r) (ha : splits d.part a r) (hb : splits d.part b r)
    (hy : Node.OnPath r a b s y) : y.along i < d.coord r i := by
  have he := d.depth_eq hist hi ha
  have h := (d.stem_side hist ha b).1 hb
  have hh := hy.height
  have hz : G.stem L r a b ≤ y.z := by
    have hl := le_max_left (G.phi L r a - s*G.phi L a b)
      (G.phi L r b - (1-s)*G.phi L a b)
    have hr := le_max_right (G.phi L r a - s*G.phi L a b)
      (G.phi L r b - (1-s)*G.phi L a b)
    linarith only [hh,hl,hr,G.sep_identity L r a b]
  have hv : splits d.part y.endpt r := by
    rcases hy.left with ⟨hv,_⟩|⟨hv,_⟩
    · rwa [hv]
    rwa [hv]
  exact sub_lt_comm.mp (lt_min ((he ▸ h).trans_le hz) ((d.stem_side hist hi y.endpt).1 hv))

theorem same_near (hi : splits d.part i r) (ha : ¬splits d.part a r) (hb : ¬splits d.part b r)
    (hy : Node.OnPath r a b s y) : d.coord r i < y.along i := by
  have hv : ¬splits d.part y.endpt r := by
    rcases hy.left with ⟨hv,_⟩|⟨hv,_⟩
    · rwa [hv]
    rwa [hv]
  exact lt_sub_comm.mp ((min_le_right y.z _).trans_lt ((d.stem_side hist hi y.endpt).2 hv))

theorem crossing (hi : splits d.part i r) (hy : Node.OnPath r a b s y) (hz : Node.OnPath r a b t z)
    (hst : s ≤ t) (hl : y.along i ≤ d.coord r i) (hr : d.coord r i ≤ z.along i)
    (hh : y.along i < z.along i) :
    splits d.part a r ∧ ¬splits d.part b r ∧ s ≤ d.port r a b ∧ d.port r a b ≤ t := by
  by_cases ha : splits d.part a r <;> by_cases hb : splits d.part b r
  · exact (hr.not_gt (d.same_far hist hi ha hb hz)).elim
  · exact ⟨ha,hb,le_of_not_gt (fun h => hl.not_gt ((d.directed hist hi ha hb hy).2.2.mpr h)),
      le_of_not_gt (fun h => hr.not_gt ((d.directed hist hi ha hb hz).1.mpr h))⟩
  · obtain ⟨hy₁,hy₂,hy₃⟩ := d.directed hist hi hb ha hy.reverse
    obtain ⟨hz₁,hz₂,hz₃⟩ := d.directed hist hi hb ha hz.reverse
    have h₁ : 1-s ≤ d.port r b a := le_of_not_gt (fun h => hl.not_gt (hy₃.mpr h))
    have h₂ : d.port r b a ≤ 1-t := le_of_not_gt (fun h => hr.not_gt (hz₁.mpr h))
    exact (hh.ne ((hy₂.mpr (by linarith)).trans (hz₂.mpr (by linarith)).symm)).elim
  exact (hl.not_gt (d.same_near hist hi ha hb hy)).elim

theorem at_port (hi : splits d.part i r) (ha : splits d.part a r) (hb : ¬splits d.part b r)
    (hy : Node.OnPath r a b (d.port r a b) y) :
    y.along i = d.coord r i ∧ y.z = d.depth r i ∧ y.z - y.shared i = 0 := by
  have he := (d.directed hist hi ha hb hy).2.1.mpr rfl
  have h₁ : y.shared i = d.depth r i := by
    unfold Node.along at he;unfold depth;linarith
  have hh : y.z = d.depth r i := by
    rcases min_choice y.z (G.stem L r i y.endpt) with h|h
    · exact h.symm.trans h₁
    · have h' : G.stem L r i y.endpt = d.depth r i := h.symm.trans h₁
      rcases hy.left with ⟨hl,_⟩|⟨hl,_⟩
      · rw [hl] at h';exact ((d.stem_side hist hi a).1 ha).ne' h' |>.elim
      · rw [hl] at h';exact ((d.stem_side hist hi b).2 hb).ne h' |>.elim
  exact ⟨he,hh,by rw [hh,h₁,sub_self]⟩

theorem progress_port (hi : splits d.part i r) (ha : splits d.part a r)
    (hb : ¬splits d.part b r) (hs : Blend s) :
    (progress G L a b r i s = d.coord r i ↔ s = d.port r a b) := by
  obtain ⟨y,hy⟩ := Node.edge_node hist a b r hs
  rw [← (project hist hy i).1]
  exact (d.directed hist hi ha hb hy).2.1

theorem common_port (hi : splits d.part i r) (hj : splits d.part j r)
    (ha : splits d.part a r) (hb : ¬splits d.part b r) (hs : Blend s) (ht : Blend t)
    (h₁ : progress G L a b r i s = d.coord r i)
    (h₂ : progress G L a b r j t = d.coord r j) : s = t :=
  ((d.progress_port hist hi ha hb hs).mp h₁).trans ((d.progress_port hist hj ha hb ht).mp h₂).symm

theorem progress_crossing (hi : splits d.part i r) (hs : Blend s) (ht : Blend t) (hst : s ≤ t)
    (hl : progress G L a b r i s ≤ d.coord r i) (hr : d.coord r i ≤ progress G L a b r i t)
    (hh : progress G L a b r i s < progress G L a b r i t) :
    splits d.part a r ∧ ¬splits d.part b r ∧ s ≤ d.port r a b ∧ d.port r a b ≤ t := by
  obtain ⟨y,hy⟩ := Node.edge_node hist a b r hs
  obtain ⟨z,hz⟩ := Node.edge_node hist a b r ht
  rw [← (project hist hy i).1] at hl hh
  rw [← (project hist hz i).1] at hr hh
  exact d.crossing hist hi hy hz hst hl hr hh

end Network.Location
end ForestBCR
