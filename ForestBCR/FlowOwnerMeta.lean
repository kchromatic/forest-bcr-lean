import ForestBCR.FlowSeatSheet
import ForestBCR.PolyBundleData
import ForestBCR.PortRoutes

/-!
Physical data for each positive owner of the matching. Its purchase is
the union of the physical images of the two directed masks. This choice
is independent of the common rounding threshold used for the rays.
-/
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Sheet.Children Flow Segments ForestBCR.Window
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def physical (a : Request) (o : Key) :=
  let m := a.1.2.length
  merge m (symmMask m o.2.2.2.1) (symmMask m o.2.2.2.2)

def directory (a : Request) (o : Key) : Bundle.Meta :=
  ((o.1,o.2.1,false),true,physical a o,[])

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {o : X → Key}

theorem physical_time (ha : ComputableInPolyTime a input requestEnc)
    (ho : ComputableInPolyTime o input keyEnc) :
    ComputableInPolyTime (fun j => physical (a j) (o j)) input maskEnc := by
  have m := length_list' ha.fst'.snd'
  exact merge_time m (symmMask_time m ho.snd'.snd'.snd'.fst')
    (symmMask_time m ho.snd'.snd'.snd'.snd')

theorem directory_time (ha : ComputableInPolyTime a input requestEnc)
    (ho : ComputableInPolyTime o input keyEnc) :
    ComputableInPolyTime (fun j => directory (a j) (o j)) input Bundle.metaEnc :=
  (ho.fst'.prod (ho.snd'.fst'.prod (const false))).prod
    ((const true).prod ((physical_time ha ho).prod (const [])))
end Time

noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (o : PairTag n d m)

theorem physical_eq :
    edges m (physical (request G c p) (named G c p o)) = holdings o := by
  have he : (request G c p).1.2.length = m := by simp [request,config]
  simp only [physical,he,edges_merge,named,symmMask_eq G c p,RayIndex.picked_pack,holdings]
  ext e; simp only [mem_union,mem_image]

theorem purchase_eq (v : ℚ) : edges m
    (Bundle.purchase (request G c p) (directory (request G c p) (named G c p o)) v) = holdings o :=
  physical_eq G c p o

section Abstract
local instance (priority := 5000) {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)
variable {C T J I : Type} [LinearOrder (Fin d)] [Fintype C] [Fintype T]
    [LinearOrder J] [LinearOrder I] [Fintype I] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
    {l : Lists H.G H.root H.x} {y : Family.Supplements H}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (Fin d × Bool)}
    {b : Sheet.Children w I} {m₀ : b.Marks} {x θ : ℝ} {a : s.Owners l y}
    (z : EndsAt m₀ (realWeights c) x θ) (u : Inventory w S) (h : OnOwners a z)
    (hc : ∀ e, 0 ≤ realWeights c e)

theorem covers (ho : 0 < Owners.mass l y o) :
    Bundle.Covers (request G c p) (z.routes u h hc) (.inl o)
      (directory (request G c p) (named G c p o)) := by
  unfold Bundle.Covers
  refine funds.base (holdings o) ?_ (fun t ht ht' q _ => ?_)
  · change price (realWeights c) (holdings o) ≤
      price (arcCost (realWeights c)) o.2.2.2.1 + price (arcCost (realWeights c)) o.2.2.2.2
    exact (price_union hc _ _).trans (add_le_add (arc_price hc _) (arc_price hc _))
  rw [purchase_eq]
  refine ⟨Subset.rfl,?_,fun h' => (Option.some_ne_none _ h').elim,fun f hf => hf t ht ht'⟩
  obtain ⟨ha,hb⟩ := Owners.pos l y ho
  have he := ((Family.source l y o.1 o.2.2.1).ends o.2.1).reach
    (ha.part (show _ ⊆ holdings o from subset_union_left)) (hb.part subset_union_right)
  rintro ⟨j,e⟩ hj
  change some o.2.1 = some j at hj
  rw [← Option.some.inj hj]
  cases e
  · exact he.1
  exact he.2
end Abstract

end
end ForestBCR.Poly.OwnerIndex
