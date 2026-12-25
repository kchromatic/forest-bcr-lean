import ForestBCR.ChildTraffic

/-! # The common physical contact of the two offers -/
noncomputable section
namespace ForestBCR.Pruning.Run.Traffic
open Network Finset Restoration Params Segments ForestBCR.Window
open scoped Classical
variable {V E D R J T C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
variable (d : H.Traffic k L c S v)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (m : s.Mosaic d.grid) {i : C} {t : T} {e : E ⊕ E}

omit [Fintype J]

def PointAt (i : C) (t : T) (e : E ⊕ E) (u : ℝ) :=
  d.Within m i t ∧ d.pick m i t = some e ∧ m.lo i (d.loc t) ≤ u ∧ u ≤ m.hi i (d.loc t)

def time (i : C) (t : T) (u : ℝ) := (d.visit t).steps.time (m.mid i (d.loc t)) u
def paint (t : T) (e : E ⊕ E) (u : ℝ) :=
  place H.G L (H.root (d.row t)) (H.loc (d.loc t)) e u

variable {u u' : ℝ} {e' : E ⊕ E} {i' : C}

theorem before (h : d.PointAt m i t e u) :
    link H.G c (d.time m i t u) (site (H.loc (d.loc t))) (d.paint t e u) ∧ u ≤ d.time m i t u := by
  obtain ⟨hl,hh⟩ := (d.visit t).steps.pre _ _ _ (d.inside m h.1 h.2.2.1 h.2.2.2) h.2.1
  rw [(d.visit t).first] at hl
  rw [(d.visit t).high] at hh
  exact ⟨hl,by rw [sub_sub_cancel] at hh;exact hh⟩

theorem after (h : d.PointAt m i t e u) :
    link H.G c ((d.visit t).cost - d.time m i t u) (d.paint t e u) (d.visit t).last.paint ∧
    ((v.v t).full → d.time m i t u ≤ u + (v.v t).v) := by
  obtain ⟨hl,hh⟩ := (d.visit t).steps.post _ _ _ (d.inside m h.1 h.2.2.1 h.2.2.2) h.2.1
  refine ⟨hl,fun hf => ?_⟩
  unfold time;linarith only [hh,(d.visit t).long hf]

theorem links (h : d.PointAt m i t e u) (h' : d.PointAt m i' t e' u')
    (ha : m.mid i (d.loc t) ≤ m.mid i' (d.loc t)) (hu : u ≤ u') :
    link H.G c (d.time m i' t u' - d.time m i t u) (d.paint t e u) (d.paint t e' u') :=
  (d.visit t).steps.between _ _ _ _ _ _ (d.inside m h.1 h.2.2.1 h.2.2.2)
    (d.inside m h'.1 h'.2.2.1 h'.2.2.2) h.2.1 h'.2.1 ha hu

include hist hs hk
theorem sorted (h : d.PointAt m i t e u) (h' : d.PointAt m i' t e' u')
    (he : i = i' → u = u') :
    link H.G c (d.time m i' t u' - d.time m i t u) (d.paint t e u) (d.paint t e' u') ∨
    link H.G c (d.time m i t u - d.time m i' t u') (d.paint t e' u') (d.paint t e u) := by
  by_cases hn : i = i'
  · exact Or.inl (d.links m h h' (by rw [hn]) (he hn).le)
  rcases m.apart hist hs hk hn h.1.1 h'.1.1 with h₁|h₁
  · exact Or.inl (d.links m h h' ((m.interior _ _).2.le.trans
      (h₁.trans (m.interior _ _).1.le)) (h.2.2.2.trans (h₁.trans h'.2.2.1)))
  exact Or.inr (d.links m h' h ((m.interior _ _).2.le.trans
    (h₁.trans (m.interior _ _).1.le)) (h'.2.2.2.trans (h₁.trans h.2.2.1)))

abbrev Index (C E : Type) := C × (E ⊕ E)
def atLo (p : Index C E) (t : T) := d.time m p.1 t (m.lo p.1 (d.loc t))
def atPoint (p : Index C E) (t : T) := d.paint t p.2 (m.lo p.1 (d.loc t))

theorem ordered (A : Finset (Index C E))
    (ha : ∀ p ∈ A, d.PointAt m p.1 t p.2 (m.lo p.1 (d.loc t))) :
    OrderedLinks H.G c A (fun p => d.atLo m p t) (fun p => d.atPoint m p t) := by
  constructor
  intro p hp q hq h
  rcases d.sorted hist hs hk m (ha p hp) (ha q hq) (by intro he;rw [he]) with hh|hh
  · exact hh
  exact hh.symm.up (by dsimp only [atLo] at h ⊢;linarith)

omit hs hk in
theorem equal {t' : T} (h : s.Along i (d.row t) (d.loc t))
    (h' : s.Along i (d.row t') (d.loc t')) (e : E ⊕ E)
    (ha : u - m.lo i (d.loc t) = u' - m.lo i (d.loc t')) :
    d.paint t e u = d.paint t' e u' := by
  have hh : m.depth i (d.loc t) = m.depth i (d.loc t') :=
    m.depth_eq hist h (by rw [← h.1,h'.1];exact h')
  have he : d.row t = d.row t' := h.1.symm.trans h'.1
  unfold Sheet.Mosaic.depth Sheet.base at hh
  unfold paint place
  rw [← h.1,← h'.1]
  congr 1
  linarith

end ForestBCR.Pruning.Run.Traffic
