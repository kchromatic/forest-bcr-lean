import ForestBCR.Contacts

/-! # The whole-walk and suffix purchases for the overlap estimate -/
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

def points (i : C) (e : E ⊕ E) :=
  if h : ∃ t, d.Child m i t ∧ d.pick m i t = some e then d.atPoint m (i,e) h.choose
  else site (s.base i)

def childList (t : T) : Finset (Index C E) :=
  univ.filter (fun p => d.Child m p.1 t ∧ d.pick m p.1 t = some p.2)

include hist
theorem common (h : d.Child m i t) (he : d.pick m i t = some e) :
    d.points m i e = d.atPoint m (i,e) t := by
  let hh : ∃ t, d.Child m i t ∧ d.pick m i t = some e := ⟨_,h,he⟩
  rw [points,dite_eq_left hh]
  exact d.equal hist m hh.choose_spec.1.2.1 h.2.1 _ (by simp)

theorem position (p : Index C E) (hp : p ∈ d.childList m t) :
    d.PointAt m p.1 t p.2 (m.lo p.1 (d.loc t)) := by
  obtain ⟨_,hh,he⟩ := mem_filter.mp hp
  exact ⟨d.child_ok hist m hh,he,le_rfl,(m.strict ..).le⟩

omit hist in
def cost (t : T) := if (v.v t).full then (d.visit t).cost else 0

include hs ho hk
theorem to_contact (h : (d.children hist hs ho hk m).hit i t = some e) :
    link H.G c ((1 + (d.children hist hs ho hk m).lo i (d.name t) + Params.b) * (v.v t).l)
      (site (H.loc (d.loc t))) (d.points m i e) := by
  obtain ⟨hc,he⟩ := (d.hit hist hs ho hk m).mp h
  have ha := d.position hist m (t:=t) (i,e) (mem_filter.mpr ⟨mem_univ _,hc,he⟩)
  rw [d.common hist m hc he]
  apply (d.before m ha).1.up
  have hu := (m.window_eq (v.v t).pos hc.2).1
  change _ ≤ (1+m.winLo i (d.row t) (d.loc t) (d.dur (d.name t)) + Params.b)*(v.v t).l
  rw [show d.dur (d.name t) = (v.v t).l from (d.unit t).symm,add_mul,hu]
  exact ((d.after m ha).2 hc.1).trans (add_le_add le_rfl ((v.v t).long_spec hc.1).1)

omit hs hk ho in
theorem bounded (p : Index C E) (hp : p ∈ d.childList m t) : d.atLo m p t ≤ d.cost t := by
  have hh := ((d.after m (d.position hist m p hp)).1).nn hist.cost_nonneg
  rw [cost,ite_eq_left (mem_filter.mp hp).2.1.1]
  exact sub_nonneg.mp hh

theorem whole (t : T) : funds c (d.cost t) (fun θ N =>
    ∀ i e, (d.children hist hs ho hk m).hit i t = some e →
      H.holder N (d.loc t) = H.G.part N (d.points m i e θ)) := by
  have hu := d.ordered hist hs hk m (d.childList m t) (d.position hist m)
  have hn : 0 ≤ d.cost t := by
    unfold cost; split
    · exact (d.visit t).steps.walk.nn hist.cost_nonneg
    exact le_rfl
  have hf := hu.whole hist.cost_nonneg (fun p hp => (d.before m (d.position hist m p hp)).1)
    (d.bounded hist m) hn
  refine hf.modify le_rfl fun θ N h i e he => ?_
  obtain ⟨h₁,h₂⟩ := (d.hit hist hs ho hk m).mp he
  rw [d.common hist m h₁ h₂]
  exact h (i,e) (mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩)

theorem tail (t : T) (h : ∃ i e, (d.children hist hs ho hk m).hit i t = some e) :
    funds c (d.cost t - (v.v t).l) (fun θ N =>
      ∀ i e, (d.children hist hs ho hk m).hit i t = some e →
        ∀ j f, (d.children hist hs ho hk m).hit j t = some f →
          H.G.part N (d.points m i e θ) = H.G.part N (d.points m j f θ)) := by
  have hu := d.ordered hist hs hk m (d.childList m t) (d.position hist m)
  obtain ⟨i,e,he⟩ := h
  have hn : (d.childList m t).Nonempty :=
    ⟨(i,e),mem_filter.mpr ⟨mem_univ _,(d.hit hist hs ho hk m).mp he⟩⟩
  have hl (p) (hp : p ∈ d.childList m t) : (v.v t).l ≤ d.atLo m p t :=
    (m.include_lo (d.low t) (mem_filter.mp hp).2.1.2.2.1).trans
      (d.before m (d.position hist m p hp)).2
  have hf := hu.suffix hist.cost_nonneg hn hl (d.bounded hist m)
  refine hf.modify le_rfl fun θ N h i e he j f hj => ?_
  obtain ⟨h₁,h₂⟩ := (d.hit hist hs ho hk m).mp he
  obtain ⟨h₃,h₄⟩ := (d.hit hist hs ho hk m).mp hj
  rw [d.common hist m h₁ h₂,d.common hist m h₃ h₄]
  exact h (i,e) (mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩) (j,f) (mem_filter.mpr ⟨mem_univ _,h₃,h₄⟩)

variable {l : Lists H.G H.root H.x} {h : Family.Supplements H}

def walks (z : s.Owners l h) : H.WindowWalks k L c S ((d.children hist hs ho hk m).chart z) :=
  (d.children hist hs ho hk m).walks z hist (fun t => d.reg.survives _)
    d.unit (fun t _ => d.nn t) d.cost (by
      intro t
      unfold cost Sheet.Children.surplus
      split
      next h => exact (d.visit t).cost_bound h
      exact add_nonneg (mul_nonneg (by norm_num [a,ε]) (v.v t).pos.le) le_rfl)
    (d.points m) (fun _ _ _ => d.to_contact hist hs ho hk m) (d.whole hist hs ho hk m)
    (d.tail hist hs ho hk m)

end ForestBCR.Pruning.Run.Traffic
