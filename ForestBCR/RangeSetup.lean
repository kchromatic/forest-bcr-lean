import ForestBCR.RangeChoice

/-! # The complete set of overlap tests and indexed owners on the computed history -/
namespace ForestBCR.Poly.RangeTrial
open Network Finset Pruning Deletion Deletion.Spine
open scoped Classical

def catalog : Catalog := Scan.catalog Scan.paths (Scan.overlap Atlas.table)

theorem catalog_time : Efficient catalog :=
  Scan.catalog_time Scan.paths_time (Scan.overlap_time Atlas.table_time)

attribute [local instance 5000] Deletion.Spine.klassSpine
set_option maxHeartbeats 800000 in
theorem setup {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)}
    {c : Fin m → ℚ} {p : RatPoint m d n} {L : List (Phase (Fin n) (Fin m))}
    (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    (hh : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    (b : Slot) (k : Finset (Fin m) → Finset (Fin n) → Fin d) :
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let S := survivors d b
    let X := index catalog m a b
    ∀ hk : ∀ j, H.Primary j (k (H.edges j)),
      ∀ h : Good H k L (realWeights c) S X,
        let hs := Run.sync_mkRun hh hp
        let ho := priority_ordered G c p hh hlog
        ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (e : H.Register k L S J)
          (r : e.Batch hh hs ho hk) (hx : r.Listed X)
          (u : H.Traffic k L (realWeights c) S (r.tokens h hx))
          (C : Type) (_ : Fintype C) (q : H.Sheet k L C) (μ : q.Mosaic u.grid)
          (f : C → Atlas.Row)
          (l : Window.Lists H.G H.root H.x) (y : Run.Family.Supplements H) (z : q.Owners l y),
          Scan.Logged G c p u ∧ Atlas.Represents μ (Atlas.table a b) f ∧
          OwnerIndex.Indexed G c p z ∧ u.reg = e ∧ u.name = Sigma.fst ∧
          ListedWalks (u.walks hh hs ho hk μ z) X := by
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  let S := survivors d b
  let X := index catalog m a b
  intro _ _ _ _ _ hk h
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho : H.G.Ordered L := priority_ordered G c p hh hlog
  have hw := clock_of_schedule G c p hp hc hh hlog
  let _ := RayIndex.order G c p k L b H
  obtain ⟨r,hx,u,hu,hreg,hname,_⟩ := Scan.traffic G c p (H:=H) (s:=b) (Q:=Scan.overlap Atlas.table)
    rfl rfl rfl rfl hw hh hs ho hk hc h
  let q := Run.Sheet.Refine.sheet (H:=H) hh k u.grid
  let μ := Run.Sheet.Refine.mosaic (H:=H) hh k u.grid
  obtain ⟨f,hf⟩ := Atlas.represents G c p (H:=H) rfl rfl hw hh hs hk (Scan.grid a b) u.grid hu.grid_eq
  let z := OwnerIndex.arrange G c p hp hh k hlog q
  exact ⟨_,_,_,_,r,hx,u,_,_,q,μ,f,_,_,z,hu,hf,
    OwnerIndex.indexed G c p hp hh hlog q,hreg,hname,
    hu.listed hw rfl rfl (rows:=Atlas.table) hf hh hs ho hk hc z⟩

end ForestBCR.Poly.RangeTrial
