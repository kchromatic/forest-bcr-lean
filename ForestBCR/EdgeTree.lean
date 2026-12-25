import ForestBCR.Interpolation

/-!
# Interior points of a price-tree geodesic

Represent a point on the path from a vertex to the root by a vertex
and a height. The two endpoints of a physical edge need not be at the
same height. Parameterize the path between them at uniform speed.
-/
noncomputable section
namespace ForestBCR.Segments
open Network Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {s M : ℝ} {a b u v r : V}

structure Node (G : Network V E D) (L : List (Phase V E)) (r : V) where
  endpt : V
  z : ℝ
  nn : 0 ≤ z
  upper : z ≤ G.phi L r endpt

namespace Node
def shared (y : Node G L r) (u : V) := min y.z (G.stem L r u y.endpt)
def fromNode (y : Node G L r) (u : V) := G.phi L r u + y.z - 2 * y.shared u
def along (y : Node G L r) (u : V) := G.phi L r u - y.shared u

variable (hist : G.History x P c L)
include hist

theorem triangle (u a b r : V) : G.phi L u a ≤ G.phi L u b + G.phi L a b := by
  have hh := hist.branch r u b a
  rw [stem_comm G L r b a] at hh
  have hi := hist.stem_upper r b u
  have hj := hist.stem_upper r b a
  rw [stem_comm G L r b u] at hi
  rw [stem_comm G L r b a] at hj
  rw [sep_identity G L r u a,sep_identity G L r u b,sep_identity G L r a b]
  rcases min_choice (G.stem L r u b) (G.stem L r a b) with h|h <;> linarith

theorem branches (y : Node G L r) (u v : V) :
    min (G.stem L r u v) (y.shared u) ≤ y.shared v ∧
    min (y.shared v) (y.shared u) ≤ G.stem L r u v := by
  have hh := hist.branch r v u y.endpt
  rw [stem_comm G L r v u] at hh
  have ht := hist.branch r u y.endpt v
  rw [stem_comm G L r y.endpt v] at ht
  unfold shared
  constructor
  · exact le_min ((min_le_right ..).trans (min_le_left ..))
      ((min_le_min le_rfl (min_le_right ..)).trans hh)
  · rw [min_comm]
    exact (min_le_min (min_le_right ..) (min_le_right ..)).trans ht

def contact (y : Node G L r) (v u : V) (d : ℝ)
    (hd : y.fromNode u ≤ d) : Restoration.Contact (G.projection L r u v) where
  proj := y.along u
  off := y.z - y.shared u
  dist := d
  r := G.phi L r u - y.shared v
  proj_nn := sub_nonneg.mpr ((min_le_right ..).trans (hist.stem_upper ..))
  off_nn := sub_nonneg.mpr (min_le_left ..)
  metric := by unfold along;unfold fromNode at hd;linarith
  r_lower := by unfold along;linarith only [show y.shared v ≤ y.z from min_le_left ..]
  r_upper := by
    unfold projection along
    rcases min_choice (G.stem L r u v) (y.shared u) with h|h
    · exact le_max_of_le_left (sub_le_sub le_rfl (h ▸ (branches hist y u v).1))
    · exact le_max_of_le_right (sub_le_sub le_rfl (h ▸ (branches hist y u v).1))
  before := by
    unfold along projection
    intro he
    obtain ⟨hl,hh⟩ := branches hist y u v
    rw [min_eq_left (by linarith)] at hl
    rcases min_choice (y.shared v) (y.shared u) with h|h <;> linarith

theorem convex (y : Node G L r) (he : y.endpt = a)
    (hz : y.z = G.phi L r a - s * G.phi L a b)
    (hle : G.stem L r a b ≤ y.z) (hs : Blend s) (u : V) :
    y.fromNode u ≤ mix s (G.phi L u a) (G.phi L u b) := by
  have h₁ : G.phi L u a - s * G.phi L a b ≤ mix s (G.phi L u a) (G.phi L u b) := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (triangle hist u a b r) hs.1]
  have h₂ : G.phi L u b - (1-s) * G.phi L a b ≤ mix s (G.phi L u a) (G.phi L u b) := by
    have hh := triangle hist u b a r
    rw [sep_identity G L r b a,stem_comm G L r b a,add_comm (G.phi L r b),
      ← sep_identity G L r a b] at hh
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs.2)]
  have hh := hist.branch r a u b
  rw [stem_comm G L r a u] at hh
  have ha := G.sep_identity L r u a
  have hb := G.sep_identity L r u b
  have hab := G.sep_identity L r a b
  unfold fromNode shared
  rw [he]
  rcases le_total (G.stem L r u a) y.z with h|h
  · rw [min_eq_right h];linarith only [h₁,ha,hz]
  rw [min_eq_left h]
  rcases min_choice (G.stem L r u a) (G.stem L r u b) with h'|h'
  · linarith only [h₁,ha,hz,h',hh,hle]
  · linarith only [h₂,hb,hz,h',hh,hab]

structure OnPath (r a b : V) (s : ℝ) (y : Node G L r) : Prop where
  dist : ∀ u, y.fromNode u ≤ mix s (G.phi L u a) (G.phi L u b)
  height : y.z = max (G.phi L r a - s * G.phi L a b) (G.phi L r b - (1-s) * G.phi L a b)
  left : (y.endpt = a ∧ y.z = G.phi L r a - s * G.phi L a b) ∨
    (y.endpt = b ∧ y.z = G.phi L r b - (1-s) * G.phi L a b)

theorem edge_node (a b r : V) (hs : Blend s) :
    ∃ y : Node G L r, OnPath r a b s y := by
  have h₁ := G.sep_identity L r a b
  have h₂ := G.sep_identity L r b a
  rw [stem_comm G L r b a] at h₂
  have hsym : G.phi L b a = G.phi L a b := by linarith
  have h₃ := hist.stem_lower r a b
  have hp := Window.phi_nn hist a b
  rcases le_total (G.phi L r b - (1-s)*G.phi L a b)
      (G.phi L r a - s*G.phi L a b) with h|h
  · let y : Node G L r := ⟨a,G.phi L r a - s*G.phi L a b,by linarith only [h,h₁,h₃],sub_le_self _ (mul_nonneg hs.1 hp)⟩
    refine ⟨y,fun u => convex hist y rfl rfl ?_ hs u, (max_eq_left h).symm,.inl ⟨rfl,rfl⟩⟩
    change _ ≤ G.phi L r a - s * G.phi L a b
    linarith only [h,h₁]
  · let y : Node G L r := ⟨b,G.phi L r b - (1-s)*G.phi L a b,by linarith only [h,h₁,h₃],
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr hs.2) hp)⟩
    refine ⟨y,fun u => ?_, (max_eq_right h).symm,.inr ⟨rfl,rfl⟩⟩
    have hh := convex hist (a:=b) (b:=a) (s:=1-s) y rfl (by rw [hsym])
      (by rw [stem_comm G L r b a];dsimp [y];linarith only [h,h₁])
      ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ u
    unfold mix at *
    linarith only [hh]

end Node
end ForestBCR.Segments
