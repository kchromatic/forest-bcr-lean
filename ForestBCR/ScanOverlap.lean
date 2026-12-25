import ForestBCR.ScanContacts

/-! # The complete catalog of whole-walk and suffix tests from a rational atlas -/
namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Deletion.Spine

abbrev RowList := Request → Slot → List Atlas.Row
def childRecords (rows : RowList) : QueueBuilder :=
  fun z => records z.1.1 z.1.2 (rows z.1.1 z.1.2) z.2
def overlap (rows : RowList) := walkCatalog (arranged (childRecords rows))

theorem overlap_time {rows : RowList}
    (hrows : ComputableInPolyTime (fun z : Request × Slot => rows z.1 z.2)
      (encProd requestEnc slotEnc) Atlas.rowsEnc) :
    Efficient (overlap rows) := by
  let p := fst (encProd requestEnc slotEnc) pathKeyEnc
  exact walkCatalog_time (arranged_time (f:=childRecords rows)
    (records_time p.fst' p.snd' (hrows.comp p) (snd _ _)))

open Network Finset Pruning Pruning.Run Restoration Segments Chart RayIndex
open scoped Classical
noncomputable section
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {C : Type} [Fintype C] {q : H.Sheet k L C} {μ : q.Mosaic u.grid}
  {w : List Atlas.Row} {f : C → Atlas.Row}
  (h : Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) {rows : RowList}
  (hf : Atlas.Represents μ (rows (request G c p) s) f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "keyT" => tagOf G c p u

local notation "cc" => contactCode G c p f
local notation "K" => Traffic.Index C (Fin m)
include h hw hg hr hf hist hs ho hk
omit [Fintype J] in
theorem Logged.contacts (t : T) :
    ∃ r, Contacts c u μ t r
      ((queue (records A s (rows A s) (keyT t))).map (position A (keyT t))) := by
  obtain ⟨r,he,hr'⟩ := pull_list (h.record_mem hw hg hr hf hist hs ho hk t)
    (code_inj hw hg hr hf hist hs hk t)
  refine ⟨r,hr',?_,?_⟩
  · have hm := queue_order (records A s (rows A s) (keyT t))
    rw [he,List.pairwise_map] at hm
    exact hm.imp_of_mem fun {i j} hi hj hij =>
      code_time hw hg hr hf hist hs hk t ((hr' _).mp hi) ((hr' _).mp hj) hij
  · rw [he,List.map_map]
    clear he hr'
    induction r with
    | nil => exact .nil
    | cons i r ih => exact .cons (code_paint hw hg hr hf t i) ih

omit [Fintype J] in
theorem Logged.contactData :
    ContactData c u μ (arranged (childRecords rows) (A,s)) := by
  intro t
  obtain ⟨r,hc⟩ := h.contacts hw hg hr hf hist hs ho hk t
  refine ⟨home (address A (keyT t).1.2),_,r,
    List.mem_map.mpr ⟨keyT t,(h.keys _).mpr ⟨_,rfl⟩,rfl⟩,?_,hc⟩
  intro θ
  change (if θ ≤ ((0:ℚ):ℝ) then address A (stamp (u.loc t)) else address A (stamp (u.loc t))) = _
  rw [ite_self,address_eq G c p hg]
  rfl

theorem Logged.listed (hc : ∀ i, 0 ≤ c i) {l : Window.Lists H.G H.root H.x}
    {y : Family.Supplements H} (z : q.Owners l y) :
    ListedWalks (u.walks hist hs ho hk μ z) (index (catalog paths (overlap rows)) m A s) :=
  listed_windows c p u hist hs ho hk μ z hc hg (h.contactData hw hg hr hf hist hs ho hk)

end
end ForestBCR.Poly.Scan
