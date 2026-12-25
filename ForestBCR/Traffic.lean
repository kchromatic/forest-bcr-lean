import ForestBCR.ManyLinks
import ForestBCR.LocationWindows
import ForestBCR.PortEnds

/-! # Simultaneous ray offers in the common subdivision -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Restoration Params Segments ForestBCR.Window
open scoped Classical
variable {V E D R J T C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet k L C}


structure Traffic (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (S : Finset (D × Bool)) (v : Ray.Tokens J T) where
  reg : Register H k L S J
  name : T → J
  path : T → AP E
  unit : ∀ t, (v.v t).l = H.rayTime k L (reg.row (name t)) (reg.label (name t))
  cap : ∀ r u e, ∑ t with reg.row (name t) = r ∧ reg.label (name t) = u ∧ e ∈ path t,
    v.mass t ≤ arcs H.x r e
  visit : ∀ t, Visits H.G c L (H.root (reg.row (name t))) (H.loc (reg.label (name t))) (path t) (v.v t)
  nn : ∀ t, 0 ≤ (v.v t).v

def Register.traffic (b : H.Register k L S J) (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S) :
    Traffic H k L c S (b.tokens hist hs ho hk hp) where
  reg := b
  name t := t.1
  path := b.path
  unit _ := rfl
  cap := b.cap
  visit := b.visits hp hist hs ho hk
  nn := b.nonnegative hist hs ho hk hp

namespace Traffic
omit [Fintype J]
variable (d : H.Traffic k L c S v)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

def row (t : T) := d.reg.row (d.name t)
def loc (t : T) := d.reg.label (d.name t)
def dist (t : T) := H.G.phi L (H.root (d.row t)) (H.loc (d.loc t))
def breaks (t : T) := insert 0 (insert (v.v t).initial (insert (v.v t).l
  (insert (a*(v.v t).l) (insert ((v.v t).lastCoord (d.dist t)) (d.visit t).steps.cuts))))
def grid := univ.biUnion d.breaks
theorem sub (t) : d.breaks t ⊆ d.grid := subset_biUnion_of_mem d.breaks (mem_univ t)
theorem zero (t : T) : (0:ℝ) ∈ d.grid := d.sub t (mem_insert_self ..)
theorem init (t) : (v.v t).initial ∈ d.grid := d.sub t (mem_insert_of_mem (mem_insert_self ..))
theorem low (t) : (v.v t).l ∈ d.grid := d.sub t (by simp [breaks])
theorem high (t) : a*(v.v t).l ∈ d.grid := d.sub t (by simp [breaks])
theorem final (t) : (v.v t).lastCoord (d.dist t) ∈ d.grid := d.sub t (by simp [breaks])
theorem cuts (t) : (d.visit t).steps.cuts ⊆ d.grid := by
  intro u hu;apply d.sub t; simp [breaks,hu]

include hist in
theorem length (t) : (v.v t).l ≤ d.dist t := (d.unit t).le.trans (ray_start hist k ..)

omit [Fintype T] in
theorem initial_nn (t) : 0 ≤ (v.v t).initial := by
  unfold Token.initial;split
  · exact (v.v t).pos.le
  exact mul_nonneg (v.v t).t_nn (v.v t).pos.le

omit [Fintype T] in
theorem initial_le (t) : (v.v t).initial ≤ (v.v t).l := by
  unfold Token.initial;split
  · exact le_rfl
  exact mul_le_of_le_one_left (v.v t).pos.le (v.v t).short_spec.1

variable (m : s.Mosaic d.grid) {i : C} {t : T} {e : E ⊕ E}

def Parent (m : s.Mosaic d.grid) (i : C) (t : T) :=
  m.Inside i (d.row t) (d.loc t) 0 (v.v t).initial

def Child (m : s.Mosaic d.grid) (i : C) (t : T) :=
  (v.v t).full ∧ m.Inside i (d.row t) (d.loc t) (v.v t).l (a*(v.v t).l)

def Within (m : s.Mosaic d.grid) (i : C) (t : T) :=
  m.Inside i (d.row t) (d.loc t) 0 ((v.v t).lastCoord (d.dist t))

def pick (m : s.Mosaic d.grid) (i : C) (t : T) := (d.visit t).steps.pick (m.mid i (d.loc t))

include hist in
theorem parent_ok (h : d.Parent m i t) : d.Within m i t :=
  ⟨h.1,h.2.1,h.2.2.trans_le (((d.visit t).low (d.length hist t)).trans_eq (d.visit t).stop)⟩

include hist in
theorem child_ok (h : d.Child m i t) : d.Within m i t := by
  refine ⟨h.2.1,(v.v t).pos.trans h.2.2.1,?_⟩
  rw [Token.lastCoord,ite_eq_left h.1]
  exact lt_min h.2.2.2 ((m.interior _ _).2.trans_le (m.bounds hist h.2.1).2)

theorem inside (h : d.Within m i t) {u : ℝ} (hl : m.lo i (d.loc t) ≤ u)
    (hu : u ≤ m.hi i (d.loc t)) :
    window (d.visit t).steps.cuts ((d.visit t).start.pt.along (H.loc (d.loc t)))
      ((d.visit t).last.pt.along (H.loc (d.loc t))) (m.mid i (d.loc t)) u := by
  have hh := m.range (d.zero t) (d.final t) h
  erw [(d.visit t).init,(d.visit t).stop]
  exact ⟨_,_,hh.1,hh.2,(m.interior _ _).1,(m.interior _ _).2,hl,hu,(m.clear _ _).sub (d.cuts t)⟩

include hist in
theorem support (h : d.Within m i t) (he : d.pick m i t = some e) :
    e ∈ d.path t ∧ H.G.src e ∈ H.far (s.row i) (s.phase i) (s.label i) ∧
    H.G.dst e ∉ H.far (s.row i) (s.phase i) (s.label i) := by
  have hr := h.1.1
  have hw := d.inside m h (m.interior _ _).1.le (m.interior _ _).2.le
  obtain ⟨h₁,h₂⟩ := (d.visit t).steps.forward _ _ _ hw he
  refine ⟨h₁,?_⟩
  have ha := h₂ (m.location hist i) h.1.2 (by
    change (m.location hist i).coord (H.root (d.row t)) (H.loc (d.loc t)) = _
    rw [← hr];exact m.loc_coord hist i _)
  rw [← show s.row i = d.reg.row (d.name t) from hr] at ha
  exact ((m.location hist i).forward_iff _ _).mp ha

include hist hs ho hk in
def parents (d : H.Traffic k L c S v) (m : s.Mosaic d.grid) : s.Rays v where
  row := d.row
  label := d.loc
  raw := d.path
  cap := d.cap
  cross i t := if d.Parent m i t then d.pick m i t else none
  valid i t e he := by
    split at he
    next h =>
      have hh := (m.initial hist hs ho hk h.1).mp
        (h.2.2.trans_le ((initial_le (v:=v) t).trans_eq (d.unit t)))
      exact ⟨hh.1,h.1.1.symm,hh.2.symm,d.support hist m (d.parent_ok hist m h) he⟩
    contradiction

end Traffic
end ForestBCR.Pruning.Run
