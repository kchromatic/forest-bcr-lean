import ForestBCR.Traffic

/-! # Child windows and the simultaneous bound on missed length -/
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


def dur (j : J) := H.rayTime k L (d.reg.row j) (d.reg.label j)

def children : Sheet.Children (d.parents hist hs ho hk m) J where
  name := d.name
  loc := d.reg.label
  row := d.reg.row
  inj i j h := d.reg.unique i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  label _ := rfl
  atRow _ := rfl
  dur := d.dur
  nn j := (d.reg.positive j).le
  ordered i j h := by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact d.reg.order _ _ h
  term t := (d.unit t).symm
  hit i t := if d.Child m i t then d.pick m i t else none
  valid i t e he := by
    split at he
    next h =>
      exact ⟨h.1,h.2.1.1.symm,d.support hist m (d.child_ok hist m h) he⟩
    contradiction
  lo i j := m.winLo i (d.reg.row j) (d.reg.label j) (d.dur j)
  hi i j := m.winHi i (d.reg.row j) (d.reg.label j) (d.dur j)
  pieces j := m.pieces hist hs hk _ _ _
  window i t e he := by
    split at he
    next h =>
      have hh := m.window (v.v t).pos (d.low t) (d.high t) h.2
      rw [d.unit] at hh
      exact hh
    contradiction

omit [Fintype J] in
theorem par :
    (d.parents hist hs ho hk m).cross i t = some e ↔ d.Parent m i t ∧ d.pick m i t = some e := by
  by_cases h : d.Parent m i t <;> simp [parents,h]

omit [Fintype J] in
theorem hit :
    (d.children hist hs ho hk m).hit i t = some e ↔ d.Child m i t ∧ d.pick m i t = some e := by
  by_cases h : d.Child m i t <;> simp [children,h]

def pre (t : T) := ∑ i, if d.Parent m i t ∧ d.pick m i t = none then s.len i else 0
def miss (i : C) (t : T) := d.Child m i t ∧ d.pick m i t = none

omit [Fintype J] in
theorem total_pre (t : T) :
    (d.parents hist hs ho hk m).used t + d.pre m t = (v.v t).initial := by
  have hh := m.initial_mass hist hs hk (d.row t) (d.loc t) (d.init t) (initial_nn t)
    ((initial_le t).trans (d.length hist t))
  rw [← hh,sum_filter,Sheet.Rays.used,pre,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if (if d.Parent m i t then d.pick m i t else none).isSome then s.len i else 0) +
    _ = if d.Parent m i t then s.len i else 0
  by_cases h : d.Parent m i t <;> cases he : d.pick m i t <;> simp [h]

omit [Fintype J] in
include hist hs hk in
theorem total_loss (t : T) :
    d.pre m t + ∑ i, (if d.miss m i t then s.len i else 0) ≤
      if (v.v t).full then (v.v t).missed else 0 := by
  let A := univ.filter (fun i => (d.Parent m i t ∨ d.Child m i t) ∧ d.pick m i t = none)
  have he (i) (hi : i ∈ A) : d.Within m i t ∧ d.pick m i t = none := by
    obtain ⟨_,h,h'⟩ := mem_filter.mp hi
    exact ⟨h.elim (d.parent_ok hist m) (d.child_ok hist m),h'⟩
  have h₁ := (d.visit t).steps.loss A _ _ (fun i => m.mid i (d.loc t))
    (m.disjoint hist hs hk (d.row t) (d.loc t)) (fun i hi => by
      obtain ⟨hu,hp⟩ := he i hi
      obtain ⟨hl,hr⟩ := m.range (d.zero t) (d.final t) hu
      rw [m.top_eq hu.1,(d.visit t).init,(d.visit t).stop]
      exact ⟨hl,hr,(m.interior _ _).1,(m.interior _ _).2,(m.clear _ _).sub (d.cuts t),hp⟩)
  apply le_trans _ h₁
  rw [pre,← sum_add_distrib]
  unfold A
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  have hx : d.Parent m i t → ¬ d.Child m i t := fun h k =>
    (h.2.2.trans_le (initial_le t)).not_ge k.2.2.1.le
  by_cases h : (d.Parent m i t ∨ d.Child m i t) ∧ d.pick m i t = none
  · rw [ite_eq_left h,m.top_eq (he i (mem_filter.mpr ⟨mem_univ _,h⟩)).1.1,m.length]
    rcases h with ⟨hp|hc,h⟩
    · simp [miss,hp,hx hp,h]
    simp [miss,hc,show ¬d.Parent m i t from fun p => hx p hc,h]
  rw [ite_eq_right h]
  have hp : ¬ (d.Parent m i t ∧ d.pick m i t = none) :=
    fun hu => h ⟨Or.inl hu.1,hu.2⟩
  have hc : ¬ d.miss m i t := fun hu => h ⟨Or.inr hu.1,hu.2⟩
  simp [hp,hc]

def marks : (d.children hist hs ho hk m).Marks where
  pre := d.pre m
  offered t := by
    have hh := d.total_pre hist hs ho hk m t
    unfold Token.initial at hh
    by_cases h : (v.v t).full <;> simp only [h,↓reduceIte] at hh ⊢ <;> linarith
  miss := d.miss m
  hit i t h := ⟨by simp [children,h.1,h.2],h.1.1⟩
  window i t h := by
    have hh := m.window (v.v t).pos (d.low t) (d.high t) h.1.2
    rw [d.unit] at hh ⊢
    exact hh
  disjoint := d.total_loss hist hs hk m

end ForestBCR.Pruning.Run.Traffic
