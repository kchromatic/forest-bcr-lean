import ForestBCR.Charges
import ForestBCR.RayEstimate

/-! # Restoration on every valid growth history and every packed set -/
noncomputable section
namespace ForestBCR.Pruning.Run.Register
open Network Finset Restoration Params Segments Routing ForestBCR.Window ForestBCR.Subdivision Previous
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] (b : H.Register k L S J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S)

def mesh (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (N : ℕ) : Mesh E R :=
  fun r e => (mesh_exists H.G c L (Previous.cap H k L r) e (H.root r) H.loc N
    (H.rayTime k L r)).choose

theorem regular (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (N : ℕ) (r : R) : clean H k L c r N (mesh H k L c N r) :=
  fun e => (mesh_exists H.G c L (Previous.cap H k L r) e (H.root r) H.loc N
    (H.rayTime k L r)).choose_spec

abbrev Cells (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (J : Type) [Fintype J] :=
  (mesh H k L c (Fintype.card J)).Cell

include hp in
def pair (t : b.Tag) : (b.earlier t.1).Pair hist hs ho hk (Fintype.card J)
    (mesh H k L c (Fintype.card J) (b.row t.1)) (b.path t) :=
  Classical.choice ((b.earlier t.1).pair_exists hist hs ho hk hp
    (card_le_univ _) (regular H k L c (Fintype.card J) (b.row t.1)) (b.valid t))

include hp in
def tokens : Ray.Tokens J b.Tag where
  v t := (b.pair hist hs ho hk hp t).tokenize hp
  mass := b.mass
  nn := b.nn

theorem restored : Family.Restored H k L S (b.tokens hist hs ho hk hp) :=
  ⟨b.xrow,b.name,fun _ => rfl,fun t => b.survives t.1,b.amount⟩

theorem nonnegative (t : b.Tag) : 0 ≤ ((b.tokens hist hs ho hk hp).v t).v := by
  let p := b.pair hist hs ho hk hp t
  exact (b.earlier t.1).actual_excess hist hs ho hk hp p.f p.g (Fintype.card J) p.event p.endpoint

theorem first_account :
    let v := b.tokens hist hs ho hk hp
    ∃ a : Account J b.Tag (Cells H k L c J) pT v.mass (fun t => (v.v t).wT),
      ∑ p, a.c p = (H.G.stats H.root H.x c L).excess := by
  let v := b.tokens hist hs ho hk hp
  refine b.account hist hs ho hk (firstRule (Fintype.card J)) (mesh H k L c (Fintype.card J))
    (w:=fun t => (v.v t).wT) ?_ (fun t => (b.pair hist hs ho hk hp t).first)
  intro t
  exact ((v.v t).short.discounted_nonneg ..).trans (v.v t).first_visit

theorem second_account :
    let v := b.tokens hist hs ho hk hp
    ∃ a : Account J b.Tag (Cells H k L c J) pF v.mass (fun t => (v.v t).wF),
      ∑ p, a.c p = (H.G.stats H.root H.x c L).excess := by
  let v := b.tokens hist hs ho hk hp
  refine b.account hist hs ho hk secondRule (mesh H k L c (Fintype.card J))
    (w:=fun t => (v.v t).wF) ?_ (fun t => (b.pair hist hs ho hk hp t).second)
  intro t
  have hh : 0 ≤ dstar := by norm_num [dstar,Λ_eq,ζ_eq,U,cstar_eq,B',y]
  exact le_min ((v.v t).long.discounted_nonneg ..) (mul_nonneg hh (v.v t).pos.le)

theorem restore_all :
    let v := b.tokens hist hs ho hk hp
    (∑ t, v.mass t * (v.v t).charge) ≤
      y * H.rayTotal k L S + Params.Q * (H.G.stats H.root H.x c L).excess := by
  let v := b.tokens hist hs ho hk hp
  obtain ⟨f,hf⟩ := b.first_account hist hs ho hk hp
  obtain ⟨g,hg⟩ := b.second_account hist hs ho hk hp
  unfold rayTotal
  rw [Family.retained_total hist (b.restored hist hs ho hk hp)]
  exact restoration v.v v.mass v.nn f g hf.le hg.le

end ForestBCR.Pruning.Run.Register
