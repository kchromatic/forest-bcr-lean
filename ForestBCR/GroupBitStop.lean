import ForestBCR.GroupBitOrder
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

include h hw hg hr hf hist hs ho hk

theorem last_hit (θ : ℚ) (t : T) (i : C) (e : Fin m ⊕ Fin m)
    (hi : (B).Active x i t) (he : (B).hit i t = some e) :
    ∃ b, last A s ws x θ (X t) = [b] ∧ paints b (u.paint t e ((1+(θ:ℝ))*(v.v t).l)) := by
  have hm : visit A s x (X t) (f i) = true :=
    (visit_eq h hw hg hr hf hist hs ho hk x t i).mpr ⟨hi,e,he⟩
  have hv : f i ∈ ws.filter (visit A s x (X t)) :=
    List.mem_filter.mpr ⟨(hf.mem _).mpr ⟨i,rfl⟩,hm⟩
  cases hs' : ws.filter (visit A s x (X t)) with
  | nil => rw [hs'] at hv; contradiction
  | cons j l =>
    have hv' : j ∈ ws.filter (visit A s x (X t)) := hs'.symm ▸ List.mem_cons_self
    obtain ⟨hj,hj'⟩ := List.mem_filter.mp hv'
    obtain ⟨j,rfl⟩ := (hf.mem _).mp hj
    have hh := ((visit_eq h hw hg hr hf hist hs ho hk x t j).mp hj').1
    have hji : j = i := (B).only_one x hh hi rfl
    subst j
    have hd := h.cq_eq hw hg hr hf hist hs ho hk i t
    rw [he,encodeArc] at hd
    refine ⟨locatePort A (X t).1.1 (address A (X t).1.2) (Flow.number G c p e).val
      (level A θ (X t)),?_,?_⟩
    · simp [last,heads,hs',hd]
    rw [← level_eq h θ t]
    exact Logged.paints_at (u:=u) hw hg hr t e _


theorem back_eq (x : ℚ) (t : T) :
    back A s ws x (X t) = true ↔ (v.v t).full ∧ u.Absent hist hs ho hk μ x t := by
  rw [back,Bool.and_eq_true,(h.read t).full,Bool.not_eq_true',← Bool.not_eq_true,
    failed,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro hn i hi hp
    apply hn
    exact ⟨f i,(hf.mem _).mpr ⟨i,rfl⟩,Iff.mpr (Iff.of_eq (Bool.and_eq_true _ _)) ⟨
      (LedgerBit.active_eq h hw hg hr hf hist hs ho hk x i t).mpr hi,
      (LedgerBit.present_eq h hw hg hr hf hist hs ho hk i t).mpr hp⟩⟩
  rintro hO ⟨j,hj,hj'⟩
  obtain ⟨i,rfl⟩ := (hf.mem _).mp hj
  rw [Bool.and_eq_true,LedgerBit.active_eq h hw hg hr hf hist hs ho hk,
    LedgerBit.present_eq h hw hg hr hf hist hs ho hk] at hj'
  exact hO i hj'.1 hj'.2

theorem last_miss (θ : ℚ) (t : T)
    (hn : ¬ ∃ i e, (B).Active x i t ∧ (B).hit i t = some e) :
    last A s ws x θ (X t) =
       if (v.v t).full ∧ u.Absent hist hs ho hk μ x t then [Chart.home (H.root (u.row t)).val]
       else [] := by
  have he : ws.filter (visit A s x (X t)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨hj,hj'⟩ := List.mem_filter.mp hj
    obtain ⟨i,rfl⟩ := (hf.mem _).mp hj
    obtain ⟨hi,e,ht⟩ := (visit_eq h hw hg hr hf hist hs ho hk x t i).mp hj'
    exact hn ⟨i,e,hi,ht⟩
  have hg' : (X t).1.1 = (H.root (u.row t)).val := by rw [hr];rfl
  simp only [last,heads,he,List.map_nil,decide_eq_true_eq,ite_true,hg',
    back_eq h hw hg hr hf hist hs ho hk]

end
end ForestBCR.Poly.GroupBit

