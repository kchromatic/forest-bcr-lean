import ForestBCR.EdgeTree
import ForestBCR.Restoration

/-! # Realization of contacts, including fractional edge positions -/
noncomputable section
namespace ForestBCR.Segments
open Network Finset Restoration Params
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r : V} {s M : ℝ}

structure Sample (G : Network V E D) (L : List (Phase V E)) (r : V) where
  a : V
  b : V
  tied : G.part univ a = G.part univ b
  t : ℝ
  ratio : Blend t
  pt : Node G L r
  short : ∀ i, pt.fromNode i ≤ mix t (G.phi L i a) (G.phi L i b)

namespace Sample
variable (hist : G.History x P c L)

def vertex (hist : G.History x P c L) (r v : V) : Sample G L r where
  a := v
  b := v
  tied := rfl
  t := 0
  ratio := ⟨le_rfl,zero_le_one⟩
  pt := ⟨v,G.phi L r v,Window.phi_nn hist r v,le_rfl⟩
  short i := by
    have hh := hist.stem_upper r v i
    rw [stem_comm G L r v i] at hh
    simp only [Node.fromNode,Node.shared,min_eq_right hh,mix,sub_zero,one_mul,zero_mul,add_zero]
    rw [← sep_identity]

def interior (hist : G.History x P c L) (r : V) (e : E) (hs : Blend s) : Sample G L r :=
  let n := Node.edge_node hist (G.left e) (G.right e) r hs
  ⟨G.left e,G.right e,arc_eq (e:=Sum.inl e) (mem_univ _),s,hs,n.choose,n.choose_spec.dist⟩

def paint (y : Sample G L r) := between y.a y.b y.t

@[simp] theorem vertex_paint (r v : V) :
    (vertex hist r v).paint = site v := by funext t; by_cases h : t ≤ 0 <;> simp [paint,vertex,between,site,h]

def distance (c : E → ℝ) (M : ℝ) (y : Sample G L r) (u : V) :=
  mix y.t (fee G c L M u y.a) (fee G c L M u y.b)

def contact (hist : G.History x P c L) (hm : 0 ≤ M) (y : Sample G L r) (i j : V) :
    Contact (G.projection L r j i) :=
  Node.contact hist y.pt i j (distance c M y j) ((y.short j).trans (mix_mono
    y.ratio.1 y.ratio.2 (fee_tree hist hm _ _) (fee_tree hist hm _ _)))

theorem drop (hm : 0 ≤ M) (y : Sample G L r) (i j : V) :
    (contact hist hm y i j).drop = G.phi L r j - y.pt.z := by
  simp only [contact,Node.contact,Node.along,Contact.drop]; ring

theorem coord (hm : 0 ≤ M) (y : Sample G L r) (i j : V) :
    (contact hist hm y i j).r = G.phi L r j - y.pt.shared i := rfl

theorem real (hm : 0 ≤ M) (y : Sample G L r) (i j : V)
    (h : (contact hist hm y i j).dist < M) :
    link G c (contact hist hm y i j).dist (site j) y.paint :=
  attain hist y.ratio y.tied h

theorem minimum (hm : 0 ≤ M) (y : Sample G L r) (i j : V) {b : ℝ}
    (h : link G c b (site j) y.paint) : (contact hist hm y i j).dist ≤ b :=
  link.minimum h y.ratio

include hist in
theorem height (y : Sample G L r) (v : V) :
    y.pt.z ≤ G.phi L r v + y.pt.fromNode v := by
  have hh : y.pt.shared v ≤ G.phi L r v := (min_le_right ..).trans (hist.stem_upper ..)
  unfold Node.fromNode; linarith

theorem step (e : E) {s t : ℝ} (hs : Blend s) (ht : Blend t) (hle : s ≤ t) (r : V) :
    (interior hist r e hs).pt.z - (interior hist r e ht).pt.z ≤ (t-s) * c e ∧
    link G c ((t-s) * c e) (interior hist r e hs).paint (interior hist r e ht).paint := by
  refine ⟨?_,link.edge G c e hs.1 hle ht.2⟩
  have h₀ : G.phi L (G.left e) (G.right e) ≤ c e := by
    have he := priced hist (G:=G) (N:={e}) (arc_eq (e:=Sum.inl e) (mem_singleton_self e))
    simpa [price,src,dst] using he
  have hh := Window.phi_nn hist (G.left e) (G.right e)
  unfold interior
  dsimp only
  rw [(Node.edge_node hist (G.left e) (G.right e) r hs).choose_spec.height,
    (Node.edge_node hist (G.left e) (G.right e) r ht).choose_spec.height]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hle))
  apply sub_le_iff_le_add.mpr
  rw [max_le_iff]
  obtain ha := le_max_left (G.phi L r (G.left e) - t * G.phi L (G.left e) (G.right e))
    (G.phi L r (G.right e) - (1-t) * G.phi L (G.left e) (G.right e))
  obtain hb := le_max_right (G.phi L r (G.left e) - t * G.phi L (G.left e) (G.right e))
    (G.phi L r (G.right e) - (1-t) * G.phi L (G.left e) (G.right e))
  constructor <;> linarith only [ha,hb,mul_nonneg (sub_nonneg.mpr hle) hh]
end Sample
end ForestBCR.Segments
