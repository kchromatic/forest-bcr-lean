import ForestBCR.SpineTraces

/-!
# Restoring a batch of scans with just two listed spines per tag

The register can carry any family of raw paths satisfying the incidence
and load rules, and the mesh for charging them is arbitrary.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Register
open Network Finset Restoration Params Segments Routing ForestBCR.Window ForestBCR.Subdivision Previous
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] {b : H.Register k L S J}
    {hist : H.G.History H.x.total P c L} {hs : H.Sync L} {ho : H.G.Ordered L}
    {hk : ∀ t, H.Primary t (k (H.edges t))} {X : Finset (Finset E)}

structure Batch (b : H.Register k L S J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) where
  grid : Mesh E R
  pair : ∀ t : b.Tag, (b.earlier t.1).Pair hist hs ho hk (Fintype.card J)
    (grid (b.row t.1)) (b.path t)

namespace Batch
variable (d : b.Batch hist hs ho hk)

def Listed (X : Finset (Finset E)) := ∀ t, (d.pair t).examined X

theorem finite : ∃ Y : Finset (Finset E), Y.card ≤ 2 * Fintype.card b.Tag ∧
    ∀ X, Y ⊆ X → d.Listed X := by
  choose f g h using fun t => (d.pair t).masks
  refine ⟨univ.image f ∪ univ.image g,?_,fun X hX t => h t X
    (hX (mem_union_left _ (mem_image_of_mem f (mem_univ t))))
    (hX (mem_union_right _ (mem_image_of_mem g (mem_univ t))))⟩
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _))
    (card_image_le.trans (card_le_univ _)))

variable (hp : Poly.Deletion.Spine.Good H k L c S X) (hx : d.Listed X)
include hp hx

def tokens : Ray.Tokens J b.Tag where
  v t := (d.pair t).restored hp (hx t)
  mass := b.mass
  nn := b.nn

def traffic : H.Traffic k L c S (d.tokens hp hx) where
  reg := b
  name t := t.1
  path := b.path
  unit _ := rfl
  cap := b.cap
  visit t := Classical.choice ((d.pair t).visits_tested hp (hx t))
  nn t := (d.pair t).surplus hp (hx t)

theorem restored : Family.Restored H k L S (d.tokens hp hx) :=
  ⟨b.xrow,b.name,fun _ => rfl,fun t => b.survives t.1,b.amount⟩

theorem first_account :
    let v := d.tokens hp hx
    ∃ a : Account J b.Tag (d.grid.Cell) pT v.mass (fun t => (v.v t).wT),
      ∑ p, a.c p = (H.G.stats H.root H.x c L).excess := by
  let v := d.tokens hp hx
  refine b.account hist hs ho hk (firstRule (Fintype.card J)) d.grid
    (w:=fun t => (v.v t).wT) ?_ (fun t => (d.pair t).first)
  intro t
  exact ((v.v t).short.discounted_nonneg ..).trans (v.v t).first_visit

theorem second_account :
    let v := d.tokens hp hx
    ∃ a : Account J b.Tag (d.grid.Cell) pF v.mass (fun t => (v.v t).wF),
      ∑ p, a.c p = (H.G.stats H.root H.x c L).excess := by
  let v := d.tokens hp hx
  refine b.account hist hs ho hk secondRule d.grid
    (w:=fun t => (v.v t).wF) ?_ (fun t => (d.pair t).second)
  intro t
  have hh : 0 ≤ dstar := by norm_num [dstar,Λ_eq,ζ_eq,U,cstar_eq,B',y]
  exact le_min ((v.v t).long.discounted_nonneg ..) (mul_nonneg hh (v.v t).pos.le)


end Batch
end ForestBCR.Pruning.Run.Register
end

