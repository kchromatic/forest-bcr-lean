import ForestBCR.PolyPortChain
import ForestBCR.ScanQueue
import ForestBCR.Outcomes

/-! # Constructing the physical group family from computed terminal data -/
namespace ForestBCR.Poly.GroupBit
open Finset Network Pruning Run Sheet.Children Scan Segments RayIndex
open scoped Classical
noncomputable section

variable {n m d : ℕ} {I J T C : Type} [LinearOrder (Fin d)]
  [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype T] [Fintype C]
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {l : Window.Lists H.G H.root H.x}
  {y : Family.Supplements H} {L : List (Phase (Fin n) (Fin m))}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {v : Ray.Tokens J T}
  {s : H.Sheet k L C} {w : s.Rays v} {b : Sheet.Children w I} {M : b.Marks}
  {a : s.Owners l y} {x θ : ℝ} {D : Ledger.Data} {c : Fin m → ℚ}
  {S : Finset (Fin d × Bool)} {p : RatPoint m d n} {G : Network (Fin n) (Fin m) (Fin d)}
variable (h : Ledger.Lists b a x D) (z : EndsAt M (realWeights c) x θ)
  (u : Inventory w S) (ho : OnOwners a z) (hc : ∀ i, 0 ≤ realWeights c i)

local notation "A" => request G c p
local notation "M₁" => Ledger.matrix D
local notation "D₁" => Ledger.directory D
local notation "plan₁" => plan a z u
local notation "routes₁" => z.routes u ho hc

structure Ready (G : Network (Fin n) (Fin m) (Fin d)) (p : RatPoint m d n)
    (h : Ledger.Lists b a x D) (z : EndsAt M (realWeights c) x θ) : Prop where
  own : ∀ o, (Ledger.terminal D.1 (h.own o).val).1.1 =
    OwnerIndex.directory (request G c p) (OwnerIndex.named G c p o.val)
  ray : ∀ t, ((Ledger.terminal D.2 (h.tag t).val).1.1).1 = ((w.row t).val,stamp (w.label t)) ∧
    ((Ledger.terminal D.2 (h.tag t).val).1.1).2.1 = false ∧
    PortChain.Works G c p (Segments.site (H.loc (w.label t))) (z.stop t) (z.offer t) (z.cost t)
      ((Ledger.terminal D.2 (h.tag t).val).1.1).2.2.2

variable {h z} (r : Ready G p h z)

omit [Fintype I] in
include r in
theorem Ready.own_eq (o : Ledger.O n d m) (hp : 0 < Owners.mass l y o) :
    Bundle.entry D₁ (h.name (.inl o)) = OwnerIndex.directory A (OwnerIndex.named G c p o) := by
  rw [Ledger.Lists.name,dite_eq_left hp,Ledger.owner_info]
  exact r.own ⟨o,hp⟩

omit [Fintype I] in
theorem ray_eq (t : T) (e : Bool) :
    Bundle.entry D₁ (h.name (.inr (t,e))) = (Ledger.terminal D.2 (h.tag t).val).1.1 := by
  rw [Ledger.Lists.name,Ledger.ray_info]

include r
theorem Ready.ray_covers (hg : H.G = G) (t : T) (e : Bool) :
    Bundle.Covers A (routes₁) (.inr (t,e)) (Bundle.entry D₁ (h.name (.inr (t,e)))) := by
  rw [ray_eq]
  subst G
  have hw := (r.ray t).2
  unfold Bundle.Covers
  refine hw.2.modify le_rfl ?_
  intro τ N hh q hq
  rw [Bundle.purchase,ite_eq_right (by rw [hw.1];decide),hh.1 q hq]
  exact ⟨Subset.rfl,fun _ h => (Option.some_ne_none _ h.symm).elim,fun _ => hh.2.1,hh.2.2⟩


