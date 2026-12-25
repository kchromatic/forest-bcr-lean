import ForestBCR.GroupBitMatch
import ForestBCR.GroupBitStop

/-! # The common walk visits every offered point within its charge -/
namespace ForestBCR.Poly.GroupBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Atlas
noncomputable section
open Network Finset Pruning Pruning.Run Restoration Segments Scan LedgerBit Sheet.Children
open scoped Classical
attribute [local instance 5000] Deletion.Spine.klassSpine
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T C : Type} [LinearOrder J] [Fintype T] [Fintype C] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {q : H.Sheet k L C} {μ : q.Mosaic u.grid} {ws : List Row} {f : C → Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
  (hc : ∀ i, 0 ≤ c i)
  {x θ : ℚ}

local notation "A" => request G c p
local notation "X" => tagOf G c p u
local notation "B" => u.children hist hs ho hk μ
local notation "W" => u.parents hist hs ho hk μ
local notation "M₀" => u.marks hist hs ho hk μ
local notation "set₁" => u.requests hist hs ho hk μ x
local notation "time₁" => u.atTime μ θ
local notation "g₁" => u.contact μ θ
local notation "z₁" => u.offers hist hs ho hk μ x θ
local notation "key₁" => u.coord μ θ
local notation "Idx" => Traffic.Request C T (Fin m)

variable (hz : u.Chosen hist hs ho hk μ x θ)


local notation "entry₁" => stroll A s ws x θ
local notation "begin₁" => fun t : T => Segments.site (H.loc (u.loc t))

omit ord in
theorem paints_home (v : Fin n) : paints (Chart.home v.val) (Segments.site v) := by
  intro t
  simp [Chart.home,Segments.site]

include hg in
theorem origin (j : T) : paints (Chart.home (address A (X j).1.2)) ((begin₁) j) := by
  rw [show (X j).1.2 = stamp (u.loc j) from rfl,address_eq G c p hg]
  exact paints_home _

theorem to_hit (hθ : 0 ≤ (θ:ℝ)) (t : T) (i : C) (e : Fin m ⊕ Fin m)
    (hi : (B).Active x i t) (he : (B).hit i t = some e)
    (hz : u.Chosen hist hs ho hk μ x θ) (j : Idx) (hj : j ∈ set₁ t) :
    link H.G (realWeights c) (u.time μ i t ((1+(θ:ℝ))*(v.v t).l) - time₁ t j) (g₁ t j)
      (u.paint t e ((1+(θ:ℝ))*(v.v t).l)) := by
  obtain ⟨hl,_,h₁',h₂⟩ := u.position_parent hist hs ho hk μ hz j hj
  have hc' := ((u.hit hist hs ho hk μ).mp he).1
  exact u.links μ hl (hz _ _ _ hi he) (h₂.trans hc'.2.2.1).le
    (h₁'.trans (le_mul_of_one_le_left (v.v t).pos.le (by linarith)))

include h hw hg hr hf hist hs ho hk hc hz
theorem walk_hit (hθ : 0 ≤ (θ:ℝ)) (t : T) (i : C) (e : Fin m ⊕ Fin m)
    (hi : (B).Active x i t) (he : (B).hit i t = some e) :
    PortChain.Works G c p ((begin₁) t) (u.paint t e ((1+(θ:ℝ))*(v.v t).l)) (z₁ t)
      (u.time μ i t ((1+(θ:ℝ))*(v.v t).l)) (entry₁ (X t)) := by
  obtain ⟨b,hb,hv⟩ := last_hit h hw hg hr hf hist hs ho hk θ t i e hi he
  rw [stroll,hb]
  have hu := origin (p:=p) (c:=c) (u:=u) hg t
  have hd := deck_eq h hw hg hr hf hist hs ho hk t hz
  subst G
  exact hd.ended H.G c p hc (u.ordered_parent hist hs ho hk μ hz t) hu
    (u.from_start hist hs ho hk μ hz t) (to_hit hist hs ho hk hθ t i e hi he hz)
    (u.before μ (hz i t e hi he)).1 hv


theorem walk_return (t : T) (hn : ¬ ∃ i e, (B).Active x i t ∧ (B).hit i t = some e)
    (hf' : (v.v t).full) (ha : u.Absent hist hs ho hk μ x t)
    (hd : (u.visit t).last.paint = Segments.site (H.root (u.row t))) :
    PortChain.Works G c p ((begin₁) t) (u.visit t).last.paint (z₁ t)
      (u.visit t).cost (entry₁ (X t)) := by
  rw [stroll,last_miss h hw hg hr hf hist hs ho hk θ t hn,
    ite_eq_left (And.intro hf' ha)]
  have hu := origin (p:=p) (c:=c) (u:=u) hg t
  have hh := deck_eq h hw hg hr hf hist hs ho hk t hz
  have he := (u.visit t).steps.walk
  rw [(u.visit t).first] at he
  subst G
  exact hh.ended H.G c p hc (u.ordered_parent hist hs ho hk μ hz t) hu
    (u.from_start hist hs ho hk μ hz t) (u.to_end hist hs ho hk μ hz t)
    he (by rw [hd];exact paints_home _)

theorem walk_partial (t : T) (hn : ¬ ∃ i e, (B).Active x i t ∧ (B).hit i t = some e)
    (ha : ¬ ((v.v t).full ∧ u.Absent hist hs ho hk μ x t)) (w : ℝ)
    (hb : ∀ j ∈ set₁ t, time₁ t j ≤ w) (he : 0 ≤ w) :
    PortChain.Works G c p ((begin₁) t) ((begin₁) t) (z₁ t) w (entry₁ (X t)) := by
  rw [stroll,last_miss h hw hg hr hf hist hs ho hk θ t hn,ite_eq_right ha,List.append_nil]
  have hu := origin (p:=p) (c:=c) (u:=u) hg t
  have hh := deck_eq h hw hg hr hf hist hs ho hk t hz
  subst G
  exact hh.open_end H.G c p hc (u.ordered_parent hist hs ho hk μ hz t) hu
    (u.from_start hist hs ho hk μ hz t) hb he


theorem finish (hθ : 0 ≤ (θ:ℝ))
    (hd : ∀ t, (v.v t).full → u.Absent hist hs ho hk μ x t →
      (u.visit t).last.paint = Segments.site (H.root (u.row t)) ∧
      (u.visit t).cost ≤ (1+(θ:ℝ))*(v.v t).l + (v.v t).v) (t : T) :
    ∃ r w, w ≤ (if (v.v t).full then (1+(θ:ℝ))*(v.v t).l + (v.v t).v else Params.B'*(v.v t).l) ∧
      PortChain.Works G c p ((begin₁) t) r (z₁ t) w (entry₁ (X t)) ∧
      ((v.v t).full → u.Absent hist hs ho hk μ x t → r = Segments.site (H.root (u.row t))) ∧
      ∀ i e, (B).Active x i t → (B).hit i t = some e → r = u.paint t e ((1+(θ:ℝ))*(v.v t).l) := by
  by_cases hn : ∃ i e, (B).Active x i t ∧ (B).hit i t = some e
  · obtain ⟨i,e,hi,he⟩ := hn
    have hh := ((u.hit hist hs ho hk μ).mp he).1.1
    rw [ite_eq_left hh]
    refine ⟨_,_,(u.after μ (hz i t e hi he)).2 hh,
      walk_hit h hw hg hr hf hist hs ho hk hc hz hθ t i e hi he,fun _ ha => ?_,?_⟩
    · exact (ha i hi (Or.inl (by simp [he]))).elim
    intro j e' hj he'
    obtain rfl := (B).only_one x hi hj rfl
    obtain rfl := Option.some.inj (he.symm.trans he')
    rfl
  have hu (r : ℝ → Fin n) : ∀ i e, (B).Active x i t → (B).hit i t = some e →
      r = u.paint t e ((1+(θ:ℝ))*(v.v t).l) :=
    fun i e ha he => (hn ⟨i,e,ha,he⟩).elim
  by_cases hh : (v.v t).full
  · rw [ite_eq_left hh]
    by_cases ha : u.Absent hist hs ho hk μ x t
    · exact ⟨_,_,(hd t hh ha).2,walk_return h hw hg hr hf hist hs ho hk hc hz t hn hh ha
        (hd t hh ha).1,fun _ _ => (hd t hh ha).1,hu _⟩
    refine ⟨_,_,le_rfl,walk_partial h hw hg hr hf hist hs ho hk hc hz t hn
      (fun he => ha he.2) _ ?_ ?_,fun _ h => (ha h).elim,hu _⟩
    · intro j hj
      obtain ⟨h,_,hl,_⟩ := u.position_parent hist hs ho hk μ hz j hj
      exact ((u.after μ h).2 hh).trans (add_le_add (hl.trans
        (le_mul_of_one_le_left (v.v t).pos.le (by linarith))) le_rfl)
    exact add_nonneg (mul_nonneg (add_nonneg zero_le_one hθ) (v.v t).pos.le) (u.nn t)
  rw [ite_eq_right hh]
  refine ⟨_,_,(u.visit t).short hh,walk_partial h hw hg hr hf hist hs ho hk hc hz t hn
    (fun he => hh he.1) _ ?_ ((u.visit t).steps.walk.nn hist.cost_nonneg),fun he => (hh he).elim,hu _⟩
  intro j hj
  exact sub_nonneg.mp ((u.to_end hist hs ho hk μ hz t j hj).nn hist.cost_nonneg)

end
end ForestBCR.Poly.GroupBit

