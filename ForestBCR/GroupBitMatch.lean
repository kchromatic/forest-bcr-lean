import ForestBCR.GroupBitOrder

/-! # Exactness of the contact list on every input ray -/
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

include h hw hg hr hf hist hs ho hk
theorem ticket_eq (j t : T) (i : C) (e : Fin m ⊕ Fin m) (hrq : (i,t,e) ∈ set₁ j) (θ : ℚ) :
    assigned (rank μ θ j) (u.contact μ θ j) (ticket A s θ (X j) (f i) (X t)) (i,t,e) := by
  have hp : (W).cross i j = some e := (mem_filter.mp hrq).2.2.2
  have hc : pq A s (f i) (X j) - 1 = (Flow.number G c p e).val := by
    rw [h.pq_eq hw hg hr hf hist hs ho hk,hp]
    rfl
  let z := Atlas.lo A (f i) (X j).1.2 + (level A θ (X t) - Atlas.lo A (f i) (X t).1.2)
  have he : (z:ℝ) = u.coord μ θ j (i,t,e) := by
    unfold z
    rw [Rat.cast_add,Rat.cast_sub,level_eq h]
    exact congrArg₂ (· + ·) (Atlas.lo_eq G c p hg hr hw hf i (u.loc j))
      (congrArg (_ - ·) (Atlas.lo_eq G c p hg hr hw hf i (u.loc t)))
  refine ⟨?_,?_⟩
  · change ((Atlas.mid A (f i) (X j).1.2 + z:ℚ):ℝ) = _
    rw [Rat.cast_add,he]
    exact congrArg (· + _) (Atlas.mid_eq G c p hg hr hw hf i (u.loc j))
  · change paints (locatePort A (X j).1.1 (address A (X j).1.2)
      (pq A s (f i) (X j) - 1) z) (u.paint j e (u.coord μ θ j (i,t,e)))
    rw [hc,← he]
    exact Logged.paints_at (u:=u) hw hg hr j e z


theorem deck_eq (j : T) (hz : u.Chosen hist hs ho hk μ x θ) :
    Describes (set₁ j) (rank μ θ j) (time₁ j) (g₁ j) (deck A s ws x θ (X j)) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨r,hr',hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,rfl⟩ := (hf.mem _).mp hr'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    obtain ⟨ht,ha⟩ := List.mem_filter.mp ht
    obtain ⟨t,rfl⟩ := (h.keys _).mp ht
    obtain ⟨e,he⟩ := (accepts_eq h hw hg hr hf hist hs ho hk x j i t).mp ha
    exact ⟨(i,t,e),he,ticket_eq h hw hg hr hf hist hs ho hk j t i e he θ⟩
  · rintro ⟨i,t,e⟩ he
    have ha := (accepts_eq h hw hg hr hf hist hs ho hk x j i t).mpr ⟨e,he⟩
    refine ⟨_,?_,ticket_eq h hw hg hr hf hist hs ho hk j t i e he θ⟩
    exact List.mem_flatMap.mpr ⟨f i,(hf.mem _).mpr ⟨i,rfl⟩,
      List.mem_map.mpr ⟨X t,List.mem_filter.mpr ⟨(h.keys _).mpr ⟨t,rfl⟩,ha⟩,rfl⟩⟩
  · intro i hi r hr'
    exact rank_mono hist hs hk j i r
      (u.position_parent hist hs ho hk μ hz _ hi).1
      (u.position_parent hist hs ho hk μ hz _ hr').1

end
end ForestBCR.Poly.GroupBit

