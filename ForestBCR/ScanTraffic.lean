import ForestBCR.ScanGrid

/-! # Constructing the traffic and its exact grid from the machine reports -/
namespace ForestBCR.Poly.Scan
open Chart Network Finset Pruning Pruning.Run Restoration Segments RayIndex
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
local notation "N" => Fintype.card J
local notation "M" => Scan.name e j
local notation "X" => index (Scan.catalog Scan.paths Q) m A s

local notation "R" => H.root (e.row j)
local notation "Z" => partition H.G c p R N
local notation "pt" => H.loc (e.label j)



include hord hg hx hr hw hist hs ho hk hc hA hgood
theorem live_traffic (u : e.Batch hist hs ho hk) (hu : u.Listed X)
    (hz : ReadBack G c p hist hs ho hk (keys:=keys) u)
    (he : keys = ordered A s)
    (ht : ∀ b, b ∈ tags A s ↔ ∃ t, pathKey G c p k L s e t = b)
    (hm : ∀ t, (RayIndex.mass A (pathKey G c p k L s e t) : ℝ) = e.mass t) :
    ∃ w : H.Traffic k L (realWeights c) (Deletion.survivors d s) (u.tokens hgood hu),
      Logged G c p w ∧ w.reg = e ∧ w.name = Sigma.fst ∧ w.path = e.path := by
  let v := u.tokens hgood hu
  have hh (t : e.Tag) :
      ∃ y : Visits H.G (realWeights c) L (H.root (e.xrow t)) (H.loc (e.name t)) (e.path t) (v.v t),
        ValidVisit H.G c p (ray A keys (pathKey G c p k L s e t)) (v.v t) y :=
    ray_visit G c p hord hg hx hr hw hist hs ho hk hc hA (j:=t.1) (e.valid t)
      (u.pair t) hgood (hu t) (hz t).1 (hz t).2
  choose Y hY using hh
  let w : H.Traffic k L (realWeights c) (Deletion.survivors d s) v :=
    ⟨e,fun t => t.1,e.path,fun _ => rfl,e.cap,Y,fun t => (u.pair t).surplus hgood (hu t)⟩
  refine ⟨w,⟨ht,pathKey_injective G c p k L s e,?_,hm,?_⟩,rfl,rfl,rfl⟩
  · intro t
    exact age G c p k L hord hg hx hr hw hs hk (e.xrow t,e.name t)
  intro t
  rw [← he]
  exact hY t

omit hA
attribute [local instance 5000] Deletion.Spine.klassSpine
local notation "reg" => register G c p k L s hord hg hx hr hw hs hk
local notation "tab" => Flow.feed G c p reg
local notation "orderJ" => RayIndex.order G c p k L s H
local notation "perm" => RayIndex.rank G c p k L s hord hg hx hr hw hs hk

theorem traffic :
    let _ := orderJ
    ∃ (u : (tab).Batch hist hs ho hk) (hu : u.Listed X)
      (w : H.Traffic k L (realWeights c) (Deletion.survivors d s) (u.tokens hgood hu)),
      Logged G c p w ∧ w.reg = (tab) ∧ w.name = Sigma.fst ∧ w.path = (tab).path := by
  let _ := orderJ
  intro _
  obtain ⟨u,hu,hz⟩ := Chart.batch G c p hord hg hx hr hw hist hs ho hk hc hgood
  have ha := assigned_feed G c p hord hg hx hr hw hs hk s
  exact ⟨u,hu,live_traffic G c p hord hg hx hr hw hist hs ho hk hc ha hgood u hu hz rfl
    (mem_tags G c p k L s hord hg hx hr hw hs hk) (weight_eq G c p k L s reg hg hx hr)⟩

end
end ForestBCR.Poly.Scan
