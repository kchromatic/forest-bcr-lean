import ForestBCR.LedgerBitLabel
import ForestBCR.GroupBitWalk
import ForestBCR.GroupBitFinish

/-! # The complete physical family at one offset -/
namespace ForestBCR.Poly.GroupBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex

def table (a : Request) (s : Slot) (ws : List Atlas.Row) (x θ : ℚ) :=
  LedgerBit.data a s ws x (info a s ws x θ)

def groups (a : Request) (s : Slot) (ws : List Atlas.Row) (x θ : ℚ) :=
  Bundle.groups a (Ledger.assemble (table a s ws x θ))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
  {x θ : I → ℚ} {ws : I → List Atlas.Row}

theorem table_time
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat) (hθ : ComputableInPolyTime θ input encRat) :
    ComputableInPolyTime (fun j => table (a j) (s j) (ws j) (x j) (θ j)) input Ledger.dataEnc := by
  let p := fst input pathKeyEnc
  exact LedgerBit.data_time (info:=fun j => info (a j) (s j) (ws j) (x j) (θ j)) ha hs hw hx
    (info_time (ha.comp p) (hs.comp p) (hw.comp p) (hx.comp p) (hθ.comp p) (snd _ _))

theorem groups_time
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat) (hθ : ComputableInPolyTime θ input encRat) :
    ComputableInPolyTime (fun j => groups (a j) (s j) (ws j) (x j) (θ j)) input RayChoice.familyEnc :=
  Bundle.groups_time ha (Ledger.assemble_time.comp (table_time ha hs hw hx hθ))
end Time

noncomputable section
open Network Finset Pruning Pruning.Run Restoration Segments
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T C : Type} [LinearOrder J] [Fintype J] [Fintype T] [Fintype C] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {q : H.Sheet k L C} {μ : q.Mosaic u.grid} {ws : List Atlas.Row} {f : C → Atlas.Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "φ" => Scan.tagOf G c p u
local notation "b" => u.children hist hs ho hk μ

open Sheet.Children
variable {l : Window.Lists H.G H.root H.x} {y : Family.Supplements H}
    {a : q.Owners l y}
local notation "M₀" => u.marks hist hs ho hk μ
local notation "S₀" => Deletion.survivors d s

include h hw hg hr hf hist hs ho hk
theorem complete (hc : ∀ i, 0 ≤ c i) (hz : OwnerIndex.Indexed G c p a)
    (hInv : Inventory (u.parents hist hs ho hk μ) S₀)
    (x θ : ℚ) (z : EndsAt M₀ (realWeights c) (x:ℝ) (θ:ℝ)) (hzo : OnOwners a z)
    (hwalk : ∀ t, PortChain.Works G c p (Segments.site (H.loc (u.loc t)))
      (z.stop t) (z.offer t) (z.cost t) (stroll A s ws x θ (φ t))) :
    let W := groups A s ws x θ
    ∃ (l' : Window.Lists H.G H.root H.x) (U : Type) (_ : Fintype U) (F : H.Family U)
      (o : F.Pieces l' k L (realWeights c) S₀ v θ),
      o.failures = (M₀).loss a x ∧
        ∃ (g : U ≃ Fin W.length) (R : U → Finset (Fin m)),
          RayChoice.Encodes F W g R ∧ (∀ i, H.connects (R i) (F.tree i)) ∧
            (∀ i, price (realWeights c) (R i) ≤ o.bill i) := by
  obtain ⟨tab,ht⟩ := LedgerBit.aligned h hw hg hr hf hist hs ho hk hz x (info A s ws x θ)
  have he : Ready G p tab z := by
    refine ⟨ht.own,fun t => ?_⟩
    rw [ht.tag]
    exact ⟨rfl,rfl,hwalk t⟩
  exact he.witness hInv hzo hg hc
end
end ForestBCR.Poly.GroupBit

