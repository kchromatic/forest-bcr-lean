import ForestBCR.GroupBitData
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

variable {h z} (r : Ready G p h z)
include r

theorem Ready.physical (hg : H.G = G) :
    Bundle.Physical A (routes₁) (h.matching z) D₁ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (o|⟨t,e⟩) hp
    · change (Bundle.entry D₁ (h.name (.inl o))).1.1 = o.1.val
      rw [r.own_eq o hp];rfl
    change (Bundle.entry D₁ (h.name (.inr (t,e)))).1.1 = (w.row t).val
    rw [ray_eq,(r.ray t).1]
  · rintro (o|⟨t,e⟩) hp
    · change (Bundle.entry D₁ (h.name (.inl o))).2.1 = true
      rw [r.own_eq o hp];rfl
    change (Bundle.entry D₁ (h.name (.inr (t,e)))).2.1 = false
    rw [ray_eq,(r.ray t).2.1]
  · rintro (o|⟨t,e⟩) hp i hi
    · change (Bundle.entry D₁ (h.name (.inl o))).1.2.1 = i.val
      rw [r.own_eq o hp,← Option.some.inj (show some o.2.1 = some i from hi)]
      rfl
    exact (Option.some_ne_none _ hi.symm).elim
  · rintro (o|⟨t,e⟩) hp hi
    · exact (Option.some_ne_none _ hi).elim
    change (Bundle.entry D₁ (h.name (.inr (t,e)))).1.2 = stamp (w.label t)
    rw [ray_eq,(r.ray t).1]
  · rintro (o|⟨t,e⟩) hp
    · change Bundle.Covers A (routes₁) (.inl o) (Bundle.entry D₁ (h.name (.inl o)))
      rw [r.own_eq o hp]
      exact OwnerIndex.covers G c p o z u ho hc hp
    exact r.ray_covers u ho hc hg t e


include u ho in
theorem Ready.witness (hg : H.G = G) (hn : ∀ i, 0 ≤ c i) :
    let W := Bundle.groups A (Ledger.assemble D)
    ∃ (l' : Window.Lists H.G H.root H.x) (U : Type) (_ : Fintype U) (F : H.Family U)
      (o : F.Pieces l' k L (realWeights c) S v θ),
      o.failures = M.loss a x ∧
        ∃ (g : U ≃ Fin W.length) (R : U → Finset (Fin m)),
          RayChoice.Encodes F W g R ∧ (∀ i, H.connects (R i) (F.tree i)) ∧
            (∀ i, price (realWeights c) (R i) ≤ o.bill i) := by
  have hc : ∀ i, 0 ≤ realWeights c i := fun i => Rat.cast_nonneg.mpr (hn i)
  have he := r.physical u ho hc hg
  let f := Bundle.fibres (plan₁) (h.matching z)
  exact ⟨l,Bundle.Group M₁,inferInstance,f.family,f.pieces (z.routes u ho hc),
    z.failed_total u ho hc f,Bundle.index A (Ledger.assemble D),Bundle.network A D₁,
    Bundle.encoded he,Bundle.linked he,Bundle.paid he hn⟩

end
end ForestBCR.Poly.GroupBit

