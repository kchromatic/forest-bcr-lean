import ForestBCR.AtlasAxis
import ForestBCR.ScanOverlap
import ForestBCR.PolyGroupTasks
import ForestBCR.AtlasProof
import ForestBCR.FlowOwner

/-! # The finite list contains the offset selected in the charging proof. -/
namespace ForestBCR.Poly.RangeTrial
open Network Pruning Finset
open scoped Classical
noncomputable section

open Pruning.Run Deletion.Spine
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {P : Finset (Fin m)} {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {C : Type} [Fintype C] {q : H.Sheet k L C} {μ : q.Mosaic u.grid}
  {ws : List Atlas.Row} {f : C → Atlas.Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id) (hf : Atlas.Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
open Atlas
include h hw hg hr hf
omit [Fintype J] in
theorem choice {l : Window.Lists H.G H.root H.x} {y : Family.Supplements H}
    (z : q.Owners l y) :
    let data := allMarks A s ws
    let a := axis data
    let off := a.windows ((u.marks hist hs ho hk μ).loss z)
    (u.marks hist hs ho hk μ).fits a ∧
    ∃ b ∈ Atlas.portfolio data, (b.1:ℝ) = a.point (off.optimum v.fullLength) ∧
      (b.2:ℝ) = off.chosen v.fullLength := by
  intro data a off
  have ht : off.optimum v.fullLength ∈ range off.n :=
    ((range off.n).exists_min_image (off.objective v.fullLength) off.nonempty).choose_spec.1
  exact ⟨fits h hw hg hr hf hist hs ho hk,portfolio_covers data _ (mem_range.mp ht)⟩

