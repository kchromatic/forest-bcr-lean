import ForestBCR.ChartRoute
import ForestBCR.ScanMenu
/-! # The finite list of tests needed for the clipping argument -/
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

include hord hg hx hr hw hist hs ho hk hc hA
theorem inspection (b : Bool) {l : PathData}
    {f : Trace H.G (realWeights c) L (H.root (e.row j)) (H.loc (e.label j))}
    (z : Matches l f) (hp : Scan.assemble A b M keys l ∈ Scan.paths (A,s)) :
    Inspected D hist hs ho hk f (Scan.rule b N) X := by
  have hh := Scan.listed_assembled G c p hord hg hx hr hw hist hs ho hk hc b hA z hp
  have hb : Trace.bounded (Scan.rule b N) := by
    cases b
    · exact Trace.bounded_second
    exact Trace.bounded_first _
  exact Scan.inspected G c p (P:=Scan.paths) hg hc hb hh

include hgood
theorem fits_menu (b : Bool) {l : PathData}
    (t : Trace.Test hist Previous.cap_pos ((D).prior hist hs ho hk) (Scan.rule b N))
    (h₀ : t.l = V)
    (h₁ : t.scale = if b then 1 else 0)
    (h₂ : t.target = (if b then 1 else Params.a) * V)
    (h₃ : t.clip = (if b then 1 else Params.dstar) * V)
    (hp : Scan.assemble A b M keys l ∈ Scan.paths (A,s)) : Fits t l := by
  intro f z hz hw'
  have hv := inspection G c p hord hg hx hr hw hist hs ho hk hc hA (Q:=Q) b z hp
  have hpack := Deletion.Spine.check _ _ _ _ _ _ _ hgood hv
  rw [h₀]
  rw [Trace.Test.score,h₁,h₂] at hz
  rw [h₃] at hw'
  cases b
  · simp only [Bool.false_eq_true,ite_false,zero_mul,add_zero] at hz hw'
    exact f.second hist Previous.cap_pos ((D).prior hist hs ho hk) hpack _ hz hw'
  simp only [ite_true,one_mul] at hz
  exact f.first hist Previous.cap_pos ((D).prior hist hs ho hk) N (card_le_univ _) hpack _ hz


theorem checked (b : Bool) (w : PathData)
    (t : Trace.Test hist Previous.cap_pos ((D).prior hist hs ho hk) (Scan.rule b N))
    (h₀ : t.l = V)
    (h₁ : t.scale = if b then 1 else 0)
    (h₂ : t.target = (if b then 1 else Params.a) * V)
    (h₃ : t.clip = (if b then 1 else Params.dstar) * V)
    (hp : ∀ l ∈ Scan.menu A b M keys w, Scan.assemble A b M keys l ∈ Scan.paths (A,s)) :
    Checked t (Scan.margin A b M keys) w := by
  have fit (l : PathData) (hl : l ∈ Scan.menu A b M keys w) :=
    fits_menu G c p hord hg hx hr hw hist hs ho hk hc hA hgood b t h₀ h₁ h₂ h₃ (hp l hl)
  refine ⟨Scan.clipGap A b M keys,?_,?_,?_⟩
  · intro l f z
    rw [Scan.clipGap_eq G c p hord hg hx hr hw hist hs ho hk hc b hA z,h₃]
    rfl
  · rintro l u rfl
    exact fit _ (List.mem_append_left _ (List.mem_cons_of_mem _ (Scan.mem_borders _ _)))
  rintro l v u rfl
  have hm := Scan.location G c p hg e j
  constructor
  · rw [← hm]
    exact fit _ (List.mem_append_right _ (List.mem_append_left _ (Scan.mem_crossed ..)))
  rw [← hm]
  exact fit _ (List.mem_append_right _ (List.mem_append_right _ (Scan.mem_crossed ..)))

end
end ForestBCR.Poly.Chart
