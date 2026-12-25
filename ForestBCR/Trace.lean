import ForestBCR.Sample
/-! # Constructing the prefix data for a subdivided physical path -/
noncomputable section
namespace ForestBCR.Segments
open Network Finset Restoration Params
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r : V} {s M : ℝ} {a b : V}

structure Trace (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (r i : V) where
  n : ℕ
  p : ℕ → Sample G L r
  start : (p 0).paint = site i
  init : (p 0).pt.z = G.phi L r i
  length : ℕ → ℝ
  steps : ∀ t < n, link G c (length t) (p t).paint (p (t+1)).paint
  lip : ∀ t < n, (p t).pt.z - (p (t+1)).pt.z ≤ length t

namespace Trace
variable {i : V} (f : Trace G c L r i)

/-- The scan is indexed by the same label type for all paths. An inactive
index has no contact with the path. -/
def unused (hist : G.History x P c L) (y : Sample G L r) (i : V) : Contact 1 where
  proj := y.pt.along i + 1
  off := y.pt.z - y.pt.shared i
  dist := y.pt.along i + 1 + (y.pt.z - y.pt.shared i) + 2
  r := y.pt.along i + 1
  proj_nn := by
    have hh : 0 ≤ y.pt.along i :=
      sub_nonneg.mpr ((min_le_right ..).trans (hist.stem_upper ..))
    linarith
  off_nn := sub_nonneg.mpr (min_le_left ..)
  metric := by linarith
  r_lower := sub_le_self _ (sub_nonneg.mpr (min_le_left ..))
  r_upper := le_max_right ..
  before := by
    have hh : 0 ≤ y.pt.along i :=
      sub_nonneg.mpr ((min_le_right ..).trans (hist.stem_upper ..))
    intro hl; linarith

def bounded (q : Rule) : Prop :=
  ∀ {m l} (x : Contact m), 0 < l → q.member x l → x.dist ≤ 2*l

theorem bounded_first (N) : bounded (firstRule N) := by
  intro m l y hl h
  change y.Partial _ _ at h
  have hh := h.2
  unfold B' at hh
  linarith only [hh,hl,y.off_nn]

theorem bounded_second : bounded secondRule := by
  intro m l y hl h
  change y.Full _ at h
  obtain ⟨h₁,h₂⟩ := h
  unfold Params.b Contact.drop at h₂
  unfold Params.a ε at h₁
  linarith only [h₁,h₂,hl,y.off_nn]

structure Earlier (G : Network V E D) (L : List (Phase V E)) (r i : V) (J : Type) (M : ℝ) where
  active : Finset J
  loc : J → V
  dur : J → ℝ
  pos : ∀ j ∈ active, 0 < dur j
  early : ∀ j ∈ active, dur j ≤ G.projection L r (loc j) i
  high : ∀ j ∈ active, 2 * dur j < M

variable (hist : G.History x P c L) (hm : 0 ≤ M) (d : Earlier G L r i J M)
def frame (j : J) : Σ m, ℕ → Contact m :=
  if j ∈ d.active then
    ⟨G.projection L r (d.loc j) i, fun t => Sample.contact hist hm (f.p t) i (d.loc j)⟩
  else ⟨1,fun t => unused hist (f.p t) i⟩

def time (j : J) := if j ∈ d.active then d.dur j else 1

include hist hm in
def profile : Prefix J where
  n := f.n
  height t := (f.p t).pt.z
  source t := (f.p t).pt.along i
  length := f.length
  dur := time d
  meet j := (frame f hist hm d j).1
  pos j := by
    unfold time;split
    next hj => exact d.pos _ hj
    exact zero_lt_one
  early j := by
    by_cases hj : j ∈ d.active
    · simpa only [time,frame,ite_eq_left hj] using d.early j hj
    · simp [time,frame,hj]
  c j := (frame f hist hm d j).2
  height_diff := by
    intro j t u
    by_cases hj : j ∈ d.active
    · rw [frame,ite_eq_left hj];simp [Sample.drop]
    · rw [frame,ite_eq_right hj];simp [unused,Contact.drop,Node.along]
      ring
  source_diff := by
    intro j t u
    by_cases hj : j ∈ d.active
    · rw [frame,ite_eq_left hj];simp [Sample.coord,Node.along]
    · rw [frame,ite_eq_right hj];simp [unused,Node.along]
  lipschitz := f.lip


theorem real_contact (q : Rule) (hq : bounded q) (j t)
    (h : q.member ((f.profile hist hm d).c j t) ((f.profile hist hm d).dur j)) :
    link G c ((f.profile hist hm d).c j t).dist (site (d.loc j)) (f.p t).paint := by
  have hh := hq _ ((f.profile hist hm d).pos j) h
  change ((frame f hist hm d j).2 t).dist ≤ 2 * time d j at hh
  change link G c ((frame f hist hm d j).2 t).dist _ _
  by_cases hj : j ∈ d.active
  · rw [frame,ite_eq_left hj] at hh ⊢
    rw [time,ite_eq_left hj] at hh
    exact Sample.real hist hm (f.p t) i (d.loc j) (hh.trans_lt (d.high j hj))
  rw [frame,ite_eq_right hj,time,ite_eq_right hj] at hh
  have hl : 0 ≤ (f.p t).pt.along i :=
    sub_nonneg.mpr ((min_le_right ..).trans (hist.stem_upper ..))
  have ho : 0 ≤ (f.p t).pt.z - (f.p t).pt.shared i := sub_nonneg.mpr (min_le_left ..)
  change (f.p t).pt.along i + 1 + ((f.p t).pt.z - (f.p t).pt.shared i) + 2 ≤ _ at hh
  linarith

theorem physical (q : Rule) (hq : bounded q) :
    ((f.profile hist hm d).geom q).physical (fun t => (f.p t).paint) d.loc G c := by
  refine ⟨f.steps,fun j t ht => ?_⟩
  exact ⟨(f.real_contact hist hm d q hq j t ht.1).symm,
    f.real_contact hist hm d q hq j _ ((f.profile hist hm d).last_contact q j ht.2).2⟩

include hist in
theorem direct : link G c (∑ t ∈ range f.n, f.length t) (site i) (f.p f.n).paint := by
  have hh (n) (hn : n ≤ f.n) :
      link G c (∑ t ∈ range n, f.length t) (site i) (f.p n).paint := by
    induction n with
    | zero =>
      rw [f.start]
      exact funds.base ∅ (by simp [price]) (fun _ _ _ => rfl)
    | succ n ih =>
      rw [sum_range_succ]
      exact link.trans hist.cost_nonneg (ih (Nat.le_of_succ_le hn)) (f.steps _ hn)
  exact hh _ le_rfl

variable [LinearOrder J]
theorem shortened (q : Rule) (hq : bounded q) :
    link G c ((f.profile hist hm d).cost q d.active) (site i) (f.p f.n).paint := by
  have hh := (((f.profile hist hm d).geom q).end_link _ _ hist.cost_nonneg
    (f.physical hist hm d _ hq) (((f.profile hist hm d).data q).legal_run d.active)
    (Nat.zero_le _))
  rw [← f.start]
  exact hh

theorem first (N : ℕ) (hN : d.active.card ≤ N)
    (hp : (f.profile hist hm d).Packed (firstRule N) d.active)
    (l : ℝ) (hz : (f.p f.n).pt.along i + (f.profile hist hm d).discounted (firstRule N) d.active ≤ l) :
    (Sample.contact hist hm (f.p f.n) i i).Partial (γ N) l := by
  refine (f.profile hist hm d).first_contained _ hN hp ?_
    (Sample.minimum hist hm _ i i (f.direct hist))
    (Sample.minimum hist hm _ i i (f.shortened hist hm d _ (bounded_first _))) hz
  rw [Sample.drop,← f.init]
  rfl

theorem second (hp : (f.profile hist hm d).Packed secondRule d.active)
    (l : ℝ) (hz : (f.p f.n).pt.along i ≤ Params.a * l)
    (hw : (f.profile hist hm d).discounted secondRule d.active ≤ dstar * l) :
    (Sample.contact hist hm (f.p f.n) i i).Full l := by
  refine (f.profile hist hm d).second_contained _ hp ?_
    (Sample.minimum hist hm _ i i (f.shortened hist hm d _ bounded_second)) hz hw
  rw [Sample.drop,← f.init]
  rfl
end Trace
end ForestBCR.Segments
