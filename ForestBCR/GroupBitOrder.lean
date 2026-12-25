import ForestBCR.GroupBitWalk
import ForestBCR.Outcomes

/-! # Ordering contacts using the sum of midpoint and target coordinate -/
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

def rank (μ : q.Mosaic u.grid) (θ : ℚ) (j : T) (r : Idx) :=
  μ.mid r.1 (u.loc j) + u.coord μ θ j r

include hist hs hk in
theorem rank_mono (j : T) (r r' : Idx)
    (h₁ : u.PointAt μ r.1 j r.2.2 (key₁ j r))
    (h₂ : u.PointAt μ r'.1 j r'.2.2 (key₁ j r'))
    (he : rank μ θ j r ≤ rank μ θ j r') :
    time₁ j r ≤ time₁ j r' := by
  unfold rank at he
  suffices hh : μ.mid r.1 (u.loc j) ≤ μ.mid r'.1 (u.loc j) ∧ key₁ j r ≤ key₁ j r' by
    exact sub_nonneg.mp ((u.links μ h₁ h₂ hh.1 hh.2).nn hist.cost_nonneg)
  by_cases hr : r.1 = r'.1
  · rw [hr] at he ⊢
    exact ⟨le_rfl,le_of_add_le_add_left he⟩
  rcases μ.apart hist hs hk hr h₁.1.1 h₂.1.1 with h₃|h₃
  · exact ⟨(μ.interior ..).2.le.trans (h₃.trans (μ.interior ..).1.le),
      h₁.2.2.2.trans (h₃.trans h₂.2.2.1)⟩
  exact (he.not_gt (add_lt_add_of_lt_of_le ((μ.interior ..).2.trans_le (h₃.trans
    (μ.interior ..).1.le)) (h₂.2.2.2.trans (h₃.trans h₁.2.2.1)))).elim

omit [Fintype C] in
include h in
theorem level_eq (θ : ℚ) (t : T) :
    (level A θ (X t) : ℝ) = (1 + (θ:ℝ)) * (v.v t).l := by
  rw [level,Rat.cast_mul,Rat.cast_add,Rat.cast_one,h.duration t]

include h hw hg hr hf hist hs ho hk
theorem visit_eq (x : ℚ) (t : T) (i : C) :
    visit A s x (X t) (f i) = true ↔ (B).Active x i t ∧ ∃ e, (B).hit i t = some e := by
  rw [visit,Bool.and_eq_true,decide_eq_true_eq,active_eq h hw hg hr hf hist hs ho hk,
    h.cq_eq hw hg hr hf hist hs ho hk]
  cases (B).hit i t <;> simp [encodeArc]

theorem accepts_eq (x : ℚ) (j : T) (i : C) (t : T) :
    accepts A s x (X j) (f i) (X t) = true ↔ ∃ e, (i,t,e) ∈ u.requests hist hs ho hk μ x j := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq,visit_eq h hw hg hr hf hist hs ho hk,
    h.pq_eq hw hg hr hf hist hs ho hk,h.cq_eq hw hg hr hf hist hs ho hk,
    (encodeArc_inj G c p).eq_iff]
  constructor
  · rintro ⟨⟨ha,e,he⟩,hp⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,ha,he,hp.trans he⟩⟩
  rintro ⟨e,he⟩
  obtain ⟨_,ha,ht,hj⟩ := mem_filter.mp he
  exact ⟨⟨ha,e,ht⟩,hj.trans ht.symm⟩

end
end ForestBCR.Poly.GroupBit

