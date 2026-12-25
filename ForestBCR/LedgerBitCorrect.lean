import ForestBCR.LedgerBitRate
import ForestBCR.FlowOwner
import ForestBCR.PolyLedgerMatrix
namespace ForestBCR.Poly.LedgerBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Atlas
noncomputable section
open Network Finset Pruning Pruning.Run Restoration Segments
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T C : Type} [LinearOrder J] [Fintype J] [Fintype T] [Fintype C] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {q : H.Sheet k L C} {μ : q.Mosaic u.grid} {ws : List Row} {f : C → Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "φ" => Scan.tagOf G c p u
local notation "b" => u.children hist hs ho hk μ

variable {l : Window.Lists H.G H.root H.x} {y : Family.Supplements H}
    {z : q.Owners l y} (hz : OwnerIndex.Indexed G c p z)
local notation "ownerName" => OwnerIndex.named G c p
local notation "num" => Flow.number G c p
local notation "par₀" => u.parents hist hs ho hk μ
local notation "ready₀" => Sheet.Children.ready (w:=par₀) z

omit ord in
theorem decode (o : Option (Fin m ⊕ Fin m)) (e : Fin m ⊕ Fin m) :
    Scan.encodeArc G c p o = (num e).val + 1 ↔ o = some e := by
  change Scan.encodeArc G c p o = Scan.encodeArc G c p (some e) ↔ _
  exact (Scan.encodeArc_inj G c p).eq_iff

include h hw hg hr hf hist hs ho hk hz
omit [Fintype J] in
theorem single_eq (x : ℚ) (t : T) (i : C) (e : Fin m ⊕ Fin m) (r : Bool)
    (Q : Prop) [Decidable Q] (hr' : r = true ↔ Q) :
    (single A s x (φ t) (f i) (num e).val r : ℝ) =
      if (b).Active x i t ∧ Q then ((b).port z i e).share t else 0 := by
  have he : edges m (f i).1.1 = q.phase i := by rw [hf.phase,edges_mask]
  have hj : (OwnerIndex.capacity A (f i).1.1 (f i).1.2.2 (f i).1.2.1 (num e).val : ℝ)
      = q.cap i e := by rw [hf.row,hf.label,hz.cap i _ he]
  rw [single,apply_ite Rat.cast,Rat.cast_div,apply_ite Rat.cast,h.mass,hj,Rat.cast_zero]
  simp only [Bool.and_eq_true,active_eq h hw hg hr hf hist hs ho hk,hr',
    h.cq_eq hw hg hr hf hist hs ho hk,decide_eq_true_eq,decode,Ray.Port.share, Sheet.Children.port, Sheet.Children.traffic]
  split_ifs <;> rfl

omit [Fintype J] in
theorem account_eq (x : ℚ) (t : T) (up : Row → ℕ → Bool)
    (r : Sheet.Children.Parent (Fin n) (Fin d) (Fin m) T)
    (hr' : ∀ i e, up (f i) (num e).val = true ↔ (ready₀) i e r) :
    (account A s ws x up (φ t) : ℝ) = (b).transfer z x r t := by
  have hw' : ws.toFinset = univ.image f := by
    ext i
    simp only [List.mem_toFinset,hf.mem,mem_image,mem_univ,true_and]
  rw [account,← List.sum_toFinset _ hf.nodup,Rat.cast_sum,hw',sum_image hf.inj.injOn,
    Sheet.Children.transfer]
  refine sum_congr rfl fun i _ => ?_
  rw [List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,← Equiv.sum_comp (num)]
  exact sum_congr rfl fun e _ => single_eq h hw hg hr hf hist hs ho hk hz x t i e _ _
    (hr' i e)

omit [Fintype J] in
theorem owner_eq (x : ℚ) (o : Ledger.Positive l y) (t : T) :
    (account A s ws x (admitted A (ownerName o.val)) (φ t) : ℝ)
      = (b).transfer z x (.inl o.val) t := by
  apply account_eq h hw hg hr hf hist hs ho hk hz
  intro i e
  have he : edges m (f i).1.1 = q.phase i := by rw [hf.phase,edges_mask]
  rw [admitted,hf.row,hf.label]
  exact hz.ready i _ he e o.val o.property

omit [Fintype J] in
theorem ray_eq (x : ℚ) (r t : T) :
    (account A s ws x (crossed A s (φ r)) (φ t) : ℝ) = (b).transfer z x (.inr r) t := by
  apply account_eq h hw hg hr hf hist hs ho hk hz
  intro i e
  rw [crossed,decide_eq_true_eq,h.pq_eq hw hg hr hf hist hs ho hk,decode]
  rfl
end
end ForestBCR.Poly.LedgerBit

