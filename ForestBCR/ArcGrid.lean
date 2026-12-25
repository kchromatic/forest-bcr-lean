import ForestBCR.AffineGrid
/-! # Exact affine formulas for a physical edge, for every observer -/
noncomputable section
namespace ForestBCR
open Network Finset Segments Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {s : ℝ} {a b u v r : V}

def altitude (G : Network V E D) (L : List (Phase V E)) (a b u : V) (s : ℝ) :=
  max (G.phi L u a - s * G.phi L a b) (G.phi L u b - (1-s) * G.phi L a b)

omit [Fintype E] in
theorem altitude_pl (G : Network V E D) (L : List (Phase V E)) (a b u : V) :
    PL (altitude G L a b u) := by
  unfold altitude
  simp only [mul_comm _ (G.phi L a b)]
  exact ((PL.const _).sub (PL.id.scale _)).max
    ((PL.const _).sub (((PL.const _).sub PL.id).scale _))

namespace Segments.Node
variable (hist : G.History x P c L)
include hist

theorem travel (y : Node G L r) (u v) :
    G.phi L u v ≤ y.fromNode u + y.fromNode v := by
  have hh := (y.branches hist u v).2
  have he := G.sep_identity L r u v
  have hu : y.shared u ≤ y.z := min_le_left ..
  have hv : y.shared v ≤ y.z := min_le_left ..
  unfold fromNode
  rcases min_choice (y.shared v) (y.shared u) with h|h <;> linarith

theorem on_arm (y : Node G L r) (he : y.endpt = a)
    (hz : y.z = G.phi L r a - s * G.phi L a b)
    (hle : G.stem L r a b ≤ y.z) (u : V) :
    y.fromNode u ≤ altitude G L a b u s := by
  have hh := hist.branch r a u b
  rw [stem_comm G L r a u] at hh
  have ha := G.sep_identity L r u a
  have hb := G.sep_identity L r u b
  have hab := G.sep_identity L r a b
  unfold fromNode shared altitude
  rw [he]
  rcases le_total (G.stem L r u a) y.z with h|h
  · rw [min_eq_right h]
    exact le_max_of_le_left (by linarith only [ha,hz])
  rw [min_eq_left h]
  rcases min_choice (G.stem L r u a) (G.stem L r u b) with h'|h'
  · exact le_max_of_le_left (by linarith only [ha,hz,h',hh,hle])
  · exact le_max_of_le_right (by linarith only [hb,hz,h',hh,hab])

theorem on_edge {y : Node G L r} (hy : OnPath r a b s y) (u : V) :
    y.fromNode u = altitude G L a b u s := by
  have hsym : G.phi L b a = G.phi L a b := by
    rw [sep_identity G L r b a,sep_identity G L r a b,stem_comm G L r b a];ring
  have ht := G.sep_identity L r a b
  have hh : G.stem L r a b ≤ y.z := by
    have hu := hy.height
    rw [eq_comm] at hu
    have h₁ := (max_le_iff.mp hu.le).1
    have h₂ := (max_le_iff.mp hu.le).2
    linarith only [h₁,h₂,ht]
  apply le_antisymm
  · rcases hy.left with ⟨he,hz⟩|⟨he,hz⟩
    · exact on_arm hist y he hz hh u
    · have h := on_arm hist (a:=b) (b:=a) (s:=1-s) y he (by rw [hsym,hz])
        (by rwa [stem_comm G L r b a]) u
      unfold altitude at *
      rw [hsym,sub_sub_cancel,max_comm] at h
      exact h
  have ha := hy.dist a
  have hb := hy.dist b
  rw [mix,phi_root] at ha
  rw [mix,phi_root,hsym] at hb
  exact max_le (by linarith only [ha,travel hist y u a]) (by linarith only [hb,travel hist y u b])

end Segments.Node

namespace Subdivision
def progress (G : Network V E D) (L : List (Phase V E)) (a b r u : V) (t : ℝ) :=
  (G.phi L r u + altitude G L a b u t - altitude G L a b r t) / 2

def off (G : Network V E D) (L : List (Phase V E)) (a b r u : V) (t : ℝ) :=
  altitude G L a b u t - progress G L a b r u t

omit [Fintype E] in
theorem progress_pl (G : Network V E D) (L : List (Phase V E)) (a b r u : V) :
    PL (progress G L a b r u) := by
  have hh := (((PL.const (G.phi L r u)).add (altitude_pl G L a b u)).sub
    (altitude_pl G L a b r)).scale (1/2)
  simpa only [one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv] using! hh

omit [Fintype E] in
theorem off_pl (G : Network V E D) (L : List (Phase V E)) (a b r u : V) :
    PL (off G L a b r u) := (altitude_pl ..).sub (progress_pl ..)

theorem project {y : Node G L r} (hist : G.History x P c L) (hy : Node.OnPath r a b s y) (u) :
    y.along u = progress G L a b r u s ∧ y.z - y.shared u = off G L a b r u s := by
  have he := Node.on_edge hist hy u
  have hz : y.z = altitude G L a b r s := hy.height
  unfold Node.fromNode at he
  unfold Node.along off progress
  constructor <;> linarith
end Subdivision
end ForestBCR

namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {s M : ℝ} {a b u v r : V}

def travel (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (M : ℝ) (a b u : V) (t : ℝ) :=
  mix t (fee G c L M u a) (fee G c L M u b)

theorem travel_pl (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (M : ℝ) (a b u : V) : PL (travel G c L M a b u) := by
  let A := fee G c L M u a
  let B := fee G c L M u b
  have he : travel G c L M a b u = fun t => (B-A)*t+A := by
    funext t; unfold A B travel mix; ring
  rw [he];exact PL.affine ..

def small (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (M : ℝ) (a b r u : V)
    (N : ℕ) (l t : ℝ) : Prop :=
  progress G L a b r u t + γ N * off G L a b r u t ≤ l ∧
  travel G c L M a b u t + off G L a b r u t ≤ B' * l

def big (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (M : ℝ) (a b r u : V)
    (l t : ℝ) : Prop :=
  progress G L a b r u t ≤ Params.a*l ∧
  travel G c L M a b u t ≤ Params.b*l + (progress G L a b r u t - off G L a b r u t)

theorem interior_tests (hist : G.History x P c L) (hm : 0 ≤ M) (e : E) (hs : Blend s)
    (r i j : V) (N : ℕ) (l : ℝ) :
    let y := Sample.interior hist r e hs
    let h := Sample.contact hist hm y i j
    (h.Partial (γ N) l ↔ small G c L M (G.left e) (G.right e) r j N l s) ∧
    (h.Full l ↔ big G c L M (G.left e) (G.right e) r j l s) := by
  obtain ⟨he,hf⟩ := project hist (Node.edge_node hist (G.left e) (G.right e) r hs).choose_spec j
  dsimp only [Contact.Partial,Contact.Full,Contact.drop,Sample.contact,Node.contact,
    Sample.interior]
  rw [he,hf]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem single (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (M : ℝ) (a b r u : V) (N : ℕ) (l : ℝ) :
    ∃ S, ∀ x y, Gap S x y → Fixed (altitude G L a b r) x y ∧
      Fixed (progress G L a b r u) x y ∧ Stable (small G c L M a b r u N l) x y ∧
      Stable (big G c L M a b r u l) x y := by
  have hg := progress_pl G L a b r u
  have hd := off_pl G L a b r u
  have ht := travel_pl G c L M a b u
  obtain ⟨S,hS⟩ := (hg.add (hd.scale (γ N))).comparison (PL.const l)
  obtain ⟨T,hT⟩ := (ht.add hd).comparison (PL.const (B'*l))
  obtain ⟨U,hU⟩ := hg.comparison (PL.const (Params.a*l))
  obtain ⟨W,hW⟩ := ht.comparison ((PL.const (Params.b*l)).add (hg.sub hd))
  obtain ⟨A,_,hA⟩ := altitude_pl G L a b r
  obtain ⟨B,_,hB⟩ := hg
  refine ⟨(A ∪ B) ∪ ((S ∪ T) ∪ (U ∪ W)),fun x y h => ?_⟩
  have h₀ := h.sub subset_union_left
  have h₁ := (h.sub subset_union_right).sub subset_union_left
  have h₂ := (h.sub subset_union_right).sub subset_union_right
  obtain ⟨m,_,hm⟩ := hA _ _ (h₀.sub subset_union_left)
  obtain ⟨n,_,hn⟩ := hB _ _ (h₀.sub subset_union_right)
  exact ⟨⟨m,hm⟩,⟨n,hn⟩,(hS x y (h₁.sub subset_union_left)).and (hT x y (h₁.sub subset_union_right)),
    (hU x y (h₂.sub subset_union_left)).and (hW x y (h₂.sub subset_union_right))⟩

theorem grid {I : Type} [Fintype I] (G : Network V E D) (c : E → ℝ)
    (L : List (Phase V E)) (M : ℝ) (e : E) (r : V) (loc : I → V) (N : ℕ) (l : I → ℝ) :
    ∃ S : Finset ℝ, 0 ∈ S ∧ 1 ∈ S ∧ (∀ t ∈ S, Blend t) ∧ ∀ x y,
    0 ≤ x → y ≤ 1 → Gap S x y → ∀ i, Fixed (altitude G L (G.left e) (G.right e) r) x y ∧
      Fixed (progress G L (G.left e) (G.right e) r (loc i)) x y ∧
      Stable (small G c L M (G.left e) (G.right e) r (loc i) N (l i)) x y ∧
      Stable (big G c L M (G.left e) (G.right e) r (loc i) (l i)) x y := by
  choose S hS using fun i => single G c L M (G.left e) (G.right e) r (loc i) N (l i)
  let A := insert 0 (insert 1 ((univ.biUnion S).filter Blend))
  refine ⟨A,mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),?_,?_⟩
  · intro t h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,zero_le_one⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨zero_le_one,le_rfl⟩
    exact (mem_filter.mp h).2
  · intro x y hx hy hg i
    apply hS
    intro t ht ht' hm
    exact hg _ ht ht' (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨i,mem_univ _,hm⟩,hx.trans ht.le,ht'.le.trans hy⟩)))
end ForestBCR.Subdivision
