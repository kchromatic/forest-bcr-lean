import ForestBCR.LedgerBitData
import ForestBCR.LedgerBitCorrect
/-! # Indexing source and destination columns -/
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

def label : J ↪ ℕ where
  toFun j := (allKeys A).idxOf (key (u.reg.row j,u.reg.label j))
  inj' := by
    intro i j hij
    have hh (t : J) : key (u.reg.row t,u.reg.label t) ∈ allKeys A :=
      (mem_allKeys G c p _).mpr ⟨_,rfl⟩
    have e : key (u.reg.row i,u.reg.label i) = key (u.reg.row j,u.reg.label j) := by
      have ei := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hh i))
      have ej := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hh j))
      rw [← ei,← ej]
      congr 1
    have w := key_injective e
    exact u.reg.unique i j (congrArg Prod.fst w) (congrArg Prod.snd w)

def lift {M E : Type} {l : List E} (g : E → Ledger.Source) (i : M ≃ Fin l.length) :
    M ≃ Fin (l.map g).length :=
  i.trans (finCongr (by simp))

theorem lift_eq {M E : Type} {l : List E} (g : E → Ledger.Source)
    (i : M ≃ Fin l.length) (j : M) :
    Ledger.terminal (l.map g) (lift g i j).val = g (l.get (i j)) := by
  rw [Ledger.terminal,List.getD_eq_getElem _ _ (lift g i j).isLt,List.getElem_map]
  rfl

local notation "B" => data A s ws
variable (x : ℚ) (info : PathKey → Bundle.Meta)
local notation "D₁" => B x info

structure Aligned (d₀ : Ledger.Lists (b) z x (D₁)) : Prop where
  own : ∀ o, (Ledger.terminal (D₁).1 (d₀.own o).val).1.1 = OwnerIndex.directory A (ownerName o.val)
  tag : ∀ t, (Ledger.terminal (D₁).2 (d₀.tag t).val).1.1 = info (φ t)

include h hw hg hr hf hist hs ho hk hz
omit [Fintype J] in
theorem aligned : ∃ d₀ : Ledger.Lists (b) z x (D₁), Aligned hist hs ho hk x info d₀ := by
  obtain ⟨oi,hoi⟩ := hz.index G c p
  let ti := ranks φ h.inj (RayIndex.tags_nodup A s) h.keys
  let a₁ := seat A s ws x
  let a₂ := station A s ws x info
  let own : Ledger.Positive l y ≃ Fin (D₁).1.length := lift a₁ oi
  let tag : T ≃ Fin (D₁).2.length := lift a₂ ti
  have ea (o) : Ledger.terminal (D₁).1 (own o).val = a₁ (ownerName o.val) :=
    (lift_eq a₁ oi o).trans (congrArg a₁ (hoi o))
  have eb (t) : Ledger.terminal (D₁).2 (tag t).val = a₂ (φ t) :=
    (lift_eq a₂ ti t).trans (congrArg a₂ (ranks_get _ _ _ _ t))
  have e (F : PathKey → ℚ) (t : T) : ((RayIndex.tags A s).map F).getD (tag t).val 0 = F (φ t) :=
    ranks_map φ h.inj (RayIndex.tags_nodup A s) h.keys t F 0
  have own' (o : Ledger.Positive l y) : Ledger.agrees (D:=D₁) (Ledger.terminal (D₁).1 (own o).val)
      tag (Owners.mass l y o.val) ((b).transfer z x (.inl o.val)) := by
    rw [ea]
    refine ⟨hz.mass _,by simp [a₁,seat,data],fun t => ?_⟩
    exact (congrArg (fun w : ℚ => (w:ℝ)) (e (account A s ws x (admitted A (ownerName o.val))) t)).trans
      (owner_eq h hw hg hr hf hist hs ho hk hz x o t)
  have ray' (r) : Ledger.agrees (D:=D₁) (Ledger.terminal (D₁).2 (tag r).val) tag
      (v.mass r) ((b).transfer z x (.inr r)) := by
    rw [eb]
    refine ⟨h.mass _,by simp [a₂,station,data],fun t => ?_⟩
    exact (congrArg (fun w : ℚ => (w:ℝ)) (e (account A s ws x (crossed A s (φ r))) t)).trans
      (ray_eq h hw hg hr hf hist hs ho hk hz x r t)
  refine ⟨⟨own,tag,label (G:=G) (c:=c) (p:=p) (u:=u),own',ray',?_,?_,?_⟩,?_⟩
  · intro o; rw [ea]; rfl
  · intro t; rw [eb]; rfl
  · intro t; rw [eb,(b).term]; exact h.duration t
  constructor
  · intro o; exact congrArg (fun a : Ledger.Source => a.1.1) (ea o)
  · intro t; exact congrArg (fun a : Ledger.Source => a.1.1) (eb t)
end
end ForestBCR.Poly.LedgerBit

