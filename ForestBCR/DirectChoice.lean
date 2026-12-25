import ForestBCR.WindowOffers
import ForestBCR.LocationOffset

/-! # The selected offset and direct attachment

Whenever the left boundary of the selected offset cell is strictly
before the root, exactly one child interval extends to its right.
This interval must contain the midpoint, since all its endpoints
belong to the offset axis. Equality at the root is allowed.
-/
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
    {axis : Ray.Axis} (hd : (d.marks hist hs ho hk m).fits axis) {n : ℕ} (h : n < axis.n)

omit [Fintype J]

theorem present_iff :
    (d.marks hist hs ho hk m).present i t ↔ d.Child m i t := by
  change ((d.children hist hs ho hk m).hit i t).isSome ∨ d.miss m i t ↔ _
  constructor
  · rintro (hh|hh)
    · obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp hh
      exact ((d.hit hist hs ho hk m).mp he).1
    exact hh.1
  intro hc
  cases he : d.pick m i t with
  | none => exact .inr ⟨hc,he⟩
  | some e => exact .inl (Option.isSome_iff_exists.mpr ⟨e,
      (d.hit hist hs ho hk m).mpr ⟨hc,he⟩⟩)

theorem active_iff {z} :
    (d.children hist hs ho hk m).Active z i t ↔
      m.winLo i (d.row t) (d.loc t) (v.v t).l < z ∧
        z < m.winHi i (d.row t) (d.loc t) (v.v t).l := by
  rw [d.unit];rfl

include hd h

theorem selected (ha : (d.children hist hs ho hk m).Active (axis.point n) i t)
    (he : (d.children hist hs ho hk m).hit i t = some e) :
    d.PointAt m i t e ((1+axis.cut n)*(v.v t).l) := by
  obtain ⟨hc,hp⟩ := (d.hit hist hs ho hk m).mp he
  obtain ⟨h₁,h₂⟩ := hd i t ((d.present_iff hist hs ho hk m).mpr hc)
  obtain ⟨h₃,h₄⟩ := axis.between h h₁ h₂ ha
  have hh := (d.active_iff hist hs ho hk m).mp ha
  have hl : m.winLo i (d.row t) (d.loc t) (v.v t).l ≤ axis.cut n := by
    rw [d.unit];exact h₃
  have hu := (axis.interior h).1.le.trans hh.2.le
  exact ⟨d.child_ok hist m hc,hp,m.window_position (v.v t).pos hc.2 hl hu⟩

theorem direct (t : T) (ht : (v.v t).full)
    (hnone : ∀ i, (d.children hist hs ho hk m).Active (axis.point n) i t →
      ¬ (d.marks hist hs ho hk m).present i t) :
    (d.visit t).last.paint = site (H.root (d.row t)) ∧
    (d.visit t).cost ≤ (1+axis.cut n)*(v.v t).l + (v.v t).v := by
  have hn := (axis.bounds (x:=axis.cut n) ⟨n,h.le,rfl⟩).1
  have hx : axis.cut n < Params.ε := (axis.strict _ _ h le_rfl).trans_eq axis.stop
  have ha : (v.v t).l ≤ (1+axis.cut n)*(v.v t).l :=
    le_mul_of_one_le_left (v.v t).pos.le (le_add_of_nonneg_right hn)
  have hb : (1+axis.cut n)*(v.v t).l < Params.a*(v.v t).l :=
    mul_lt_mul_of_pos_right (add_lt_add_right hx _) (v.v t).pos
  have he : d.dist t ≤ (1+axis.cut n)*(v.v t).l := by
    by_contra! hφ
    obtain ⟨i,hi,h₁,h₂⟩ := m.cover hist hs hk (d.row t) (d.loc t) ((v.v t).pos.le.trans ha) hφ
    have hl := (m.miss (d.low t) i (d.loc t)).resolve_left (ha.trans_lt h₂).not_ge
    have hu := (m.miss (d.high t) i (d.loc t)).resolve_right (h₁.trans_lt hb).not_ge
    have hc : d.Child m i t := ⟨ht,hi,hl.trans_lt (m.interior i _).1,(m.interior i _).2.trans_le hu⟩
    have hp := (d.present_iff hist hs ho hk m).mpr hc
    obtain ⟨h₃,h₄⟩ := m.window_eq (v.v t).pos hc.2
    rw [← h₃] at h₁
    rw [← h₄] at h₂
    have hv := le_of_add_le_add_left (le_of_mul_le_mul_right h₁ (v.v t).pos)
    have hw := lt_of_add_lt_add_left (lt_of_mul_lt_mul_right h₂ (v.v t).pos.le)
    have h₅ : axis.contains (m.winHi i (d.row t) (d.loc t) (v.v t).l) := by
      rw [d.unit];exact (hd i t hp).2
    have h₆ := (axis.boundary h h₅).resolve_left hw.not_ge
    apply hnone i _ hp
    exact (d.active_iff hist hs ho hk m).mpr
      ⟨hv.trans_lt (axis.interior h).1,(axis.interior h).2.trans_le h₆⟩
  refine ⟨(d.visit t).direct ht (he.trans hb.le),?_⟩
  rw [(d.visit t).long ht,add_comm]
  exact add_le_add ((sub_le_self _ (d.visit t).last.pt.nn).trans he) le_rfl

end ForestBCR.Pruning.Run.Traffic
