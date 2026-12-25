import ForestBCR.ChartPair
/-! # The common batch of shortcut tests, with no supplied traces -/
namespace ForestBCR.Poly.Chart
open Network Finset Pruning Pruning.Run Restoration Segments RayIndex
open Deletion.Spine (index Inspected Catalog)
open scoped Classical
noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hc : ∀ e, 0 ≤ c e)
  {J : Type} [LinearOrder J] [Fintype J] {s : Slot}
  {e : H.Register k L (Deletion.survivors d s) J} {j : J}
  {keys : List Key} {rk : J ≃ Fin keys.length}
  (hA : Scan.Assignment (request G c p) e keys rk)
  {Q : Catalog} (hgood : Deletion.Spine.Good H k L (realWeights c) (Deletion.survivors d s)
    (index (Scan.catalog Scan.paths Q) m (request G c p) s))
local notation "A" => request G c p
local notation "D" => Register.earlier e j
local notation "V" => H.rayTime k L (e.row j) (e.label j)
local notation "N" => Fintype.card J
local notation "M" => Scan.name e j
local notation "X" => index (Scan.catalog Scan.paths Q) m A s

local notation "R" => H.root (e.row j)
local notation "Z" => partition H.G c p R N
local notation "pt" => H.loc (e.label j)

def ReadBack (u : e.Batch hist hs ho hk) :=
  ∀ t : e.Tag,
    let y := pathKey G c p k L s e t
    Matches (crop A true keys y) (u.pair t).f ∧
    Matches (crop A false keys y) (u.pair t).g

include hord hg hx hr hw hist hs ho hk hc hA hgood
theorem batch_generic
    (he : keys = ordered A s)
    (ht : ∀ t : e.Tag, pathKey G c p k L s e t ∈ tags A s) :
    ∃ u : e.Batch hist hs ho hk, u.Listed X ∧ ReadBack G c p hist hs ho hk (keys:=keys) u := by
  let Z' : Subdivision.Mesh (Fin m) (Fin n) := fun r => partition H.G c p (H.root r) N
  have hn : keys.length = N := by simpa using (Fintype.card_congr rk).symm
  have hh (t : e.Tag) : ∃ u : (e.earlier t.1).Pair hist hs ho hk N (Z' (e.row t.1)) (e.path t),
      u.examined X ∧ Matches (crop A true keys (pathKey G c p k L s e t)) u.f ∧
      Matches (crop A false keys (pathKey G c p k L s e t)) u.g := by
    let x := pathKey G c p k L s e t
    let l := RayIndex.travel A x
    have hu : ArcOrder.Sequence (Flow.number H.G c p) H.G.src H.G.dst (H.root (e.row t.1))
        (H.loc (e.label t.1)) (e.path t) l := by
      subst G
      rw [hr,id_eq]
      exact travel_eq H.G c p k L s e rfl hr t
    have ha : uncropped A x.1.1 keys.length l =
        uncropped (request H.G c p) (H.root (e.row t.1)).val N l := by
      rw [hr,id_eq,hg,hn]
      rfl
    have hp (b : Bool) (w : PathData)
        (hw : w ∈ Scan.menu A b (Scan.name e t.1) keys
          (uncropped (request H.G c p) (H.root (e.row t.1)).val N l)) :
        Scan.assemble A b (Scan.name e t.1) keys w ∈ Scan.paths (A,s) := by
      rw [← ha] at hw
      have hh : Scan.assemble A b (Scan.name e t.1) keys w ∈ Scan.offer A b keys x :=
        List.mem_map.mpr ⟨w,hw,rfl⟩
      rw [he] at hh ⊢
      refine List.mem_flatMap.mpr ⟨x,ht t,?_⟩
      cases b with
      | false => exact List.mem_append_right _ hh
      | true => exact List.mem_append_left _ hh
    obtain ⟨u,hx',hf,hg'⟩ := pair G c p hord hg hx hr hw hist hs ho hk hc hA hgood
      (j:=t.1) hp hu
    have heq (b : Bool) : crop A b keys x =
        pass (H.loc (e.label t.1)).val (Scan.margin A b (Scan.name e t.1) keys) []
          (uncropped (request H.G c p) (H.root (e.row t.1)).val N l) := by
      rw [crop,← ha,← Scan.location G c p hg e t.1]
      rfl
    exact ⟨u,hx',(heq true).symm ▸ hf,(heq false).symm ▸ hg'⟩
  choose v hv using hh
  exact ⟨⟨Z',v⟩,fun t => (hv t).1,fun t => (hv t).2⟩


omit hA
attribute [local instance 5000] Deletion.Spine.klassSpine
local notation "reg" => register G c p k L s hord hg hx hr hw hs hk
local notation "tab" => Flow.feed G c p reg
local notation "orderJ" => RayIndex.order G c p k L s H
local notation "perm" => RayIndex.rank G c p k L s hord hg hx hr hw hs hk

theorem batch :
    let _ := orderJ
    ∃ u : (tab).Batch hist hs ho hk,
      u.Listed X ∧ ReadBack G c p hist hs ho hk (keys:=ordered A s) u := by
  let _ := orderJ
  intro _
  have ha := Scan.assigned_feed G c p hord hg hx hr hw hs hk s
  exact batch_generic G c p hord hg hx hr hw hist hs ho hk hc ha hgood rfl
    (fun t => (mem_tags G c p k L s hord hg hx hr hw hs hk _).mpr ⟨t,rfl⟩)

end
end ForestBCR.Poly.Chart
