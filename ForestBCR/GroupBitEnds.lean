import ForestBCR.GroupBitPiece
import ForestBCR.GroupBitFinal

/-! # Witnesses for a concrete rational offset -/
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

variable {l : Window.Lists H.G H.root H.x} {y : Family.Supplements H} {a : q.Owners l y}
  {axis : Ray.Axis} {j : ℕ} (hfit : (u.marks hist hs ho hk μ).fits axis) (hj : j < axis.n)
  (hx : (x:ℝ) = axis.point j) (hθ : (θ:ℝ) = axis.cut j)

include h hw hg hr hf hist hs ho hk hc hfit hj hx hθ
theorem ends (a : q.Owners l y) :
    ∃ z : EndsAt M₀ (realWeights c) (x:ℝ) (θ:ℝ), OnOwners a z ∧
      ∀ t, PortChain.Works G c p (Segments.site (H.loc (u.loc t))) (z.stop t)
        (z.offer t) (z.cost t) (stroll A s ws x θ (X t)) := by
  have hz : u.Chosen hist hs ho hk μ x θ := by
    rw [hx,hθ]
    exact fun _ _ _ => u.selected hist hs ho hk μ hfit hj
  have hn : 0 ≤ (θ:ℝ) := by rw [hθ];exact (axis.bounds ⟨j,hj.le,rfl⟩).1
  have hd := u.direct hist hs ho hk μ hfit hj
  rw [← hx,← hθ] at hd
  choose r w hw' hr' hd' hhit using finish h hw hg hr hf hist hs ho hk hc hz hn hd
  let z : EndsAt M₀ (realWeights c) (x:ℝ) (θ:ℝ) :=
    { stop := r
      offer := z₁
      cost := w
      price := hw'
      piece := by
        intro t
        subst G
        exact (hr' t).modify le_rfl (fun _ _ h => h.2)
      direct := hd'
      parent := fun i t e k ha he ht => by
        rw [hhit t i e ha he]
        exact u.serve hist hs ho hk μ hz ha he ht }
  refine ⟨z,μ.onOwners hist hs hk a z ?_,hr'⟩
  intro i t e ha he
  have hh := ((u.hit hist hs ho hk μ).mp he).1
  have hf' := hz i t e ha he
  exact ⟨hh.2.1,μ.include_lo (u.low t) hh.2.2.1,_,hf'.2.2.1,hf'.2.2.2,hhit t i e ha he⟩


omit hfit hj hx hθ in
theorem fixed [Fintype J] (hz : OwnerIndex.Indexed G c p a)
    (hInv : Inventory W (Deletion.survivors d s))
    (hfit : (u.marks hist hs ho hk μ).fits axis) (hj : j < axis.n)
    (hx : (x:ℝ) = axis.point j) (hθ : (θ:ℝ) = axis.cut j) :
    let F₀ := groups A s ws x θ
    ∃ (l' : Window.Lists H.G H.root H.x) (U : Type) (_ : Fintype U) (F : H.Family U)
      (o : F.Pieces l' k L (realWeights c) (Deletion.survivors d s) v (axis.cut j)),
      o.failures = (M₀).loss a (axis.point j) ∧
        ∃ (g : U ≃ Fin F₀.length) (R : U → Finset (Fin m)),
          RayChoice.Encodes F F₀ g R ∧ (∀ i, H.connects (R i) (F.tree i)) ∧
            (∀ i, price (realWeights c) (R i) ≤ o.bill i) := by
  obtain ⟨z,hz',hwalk⟩ := ends h hw hg hr hf hist hs ho hk hc hfit hj hx hθ a
  rw [← hθ, ← hx]
  exact complete h hw hg hr hf hist hs ho hk hc hz hInv x θ z hz' hwalk

end
end ForestBCR.Poly.GroupBit

