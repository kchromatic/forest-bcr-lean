import ForestBCR.RayOwners

/-!
# Attaching shortened pieces

Each ray pays for one physical prefix. Its start and all its retained
offers are connected to the stopping point in that prefix. No cost is
paid to join at a contact: a common threshold rounds the coincident points
to the same endpoint. Strict duration increase is required at ray-to-ray
contacts, but not at contacts with terminal mass.
-/

noncomputable section
namespace ForestBCR
open Network Finset Segments
open scoped Classical

variable {V E D R G I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]

omit [Fintype E] in
lemma Segments.funds.family {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (J : Finset I) (b : I → ℝ) (p : I → ℝ → Finset E → Prop)
    (mp : ∀ i t S T, S ⊆ T → p i t S → p i t T)
    (hp : ∀ i ∈ J, funds c (b i) (p i)) :
    funds c (∑ i ∈ J, b i) (fun t S => ∀ i ∈ J, p i t S) := by
  induction J using Finset.induction_on with
  | empty => exact funds.base ∅ (by simp [price]) (by simp)
  | @insert i J h ih =>
    rw [sum_insert h]
    refine funds.join hc (hp _ (mem_insert_self ..)) (ih (fun u hu => hp u (mem_insert_of_mem hu)))
      le_rfl ?_
    intro t S T hs ht u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mp _ _ _ _ subset_union_left hs
    · exact mp _ _ _ _ subset_union_right (ht _ hu)

namespace Pruning.Run.Family
variable {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {d : H.Family G}
    {i : G} {bill : ℝ} {cost : D × Bool → ℝ}

structure Attachment (d : H.Family G) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (i : G) (bill : ℝ) (cost : D × Bool → ℝ) where
  anchor : ℝ → V
  terminal : Set (ℝ → V)
  stop : D × Bool → ℝ → V
  offer : D × Bool → Set (ℝ → V)
  base : funds c bill (fun t N =>
    (∀ u : D × Bool, d.owner i = some u.1 → H.holder N u = H.G.part N (anchor t)) ∧
    ∀ f ∈ terminal, H.G.part N (f t) = H.G.part N (anchor t))
  piece : ∀ u ∈ d.labels i, funds c (cost u) (fun t N =>
    H.holder N u = H.G.part N (stop u t) ∧
    ∀ f ∈ offer u, H.G.part N (f t) = H.G.part N (stop u t))
  matched : ∀ u ∈ d.labels i, stop u ∈ terminal ∨
    ∃ v ∈ d.labels i, H.rayTime k L (d.row i) u < H.rayTime k L (d.row i) v ∧ stop u ∈ offer v

namespace Attachment

variable (a : d.Attachment k L c i bill cost)
/-- Accidental coincidence of painted points must never turn a ray
child into an owner child. Prefer any available longer ray. -/
def leader (u : D × Bool) :=
  a.stop u ∈ a.terminal ∧ ¬ ∃ v ∈ d.labels i,
    H.rayTime k L (d.row i) u < H.rayTime k L (d.row i) v ∧ a.stop u ∈ a.offer v

include a

lemma ascend (P : D × Bool → Prop)
    (h : ∀ u ∈ d.labels i, a.leader u → P u)
    (step : ∀ u ∈ d.labels i, ∀ v ∈ d.labels i,
      H.rayTime k L (d.row i) u < H.rayTime k L (d.row i) v →
      a.stop u ∈ a.offer v → P v → P u) :
    ∀ u ∈ d.labels i, P u := by
  intro u hu
  by_contra hn
  obtain ⟨x,hx,hm⟩ := ((d.labels i).filter (fun u => ¬ P u)).exists_max_image
    (H.rayTime k L (d.row i)) ⟨u,mem_filter.mpr ⟨hu,hn⟩⟩
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  apply hh
  by_cases hn : ∃ v ∈ d.labels i,
      H.rayTime k L (d.row i) x < H.rayTime k L (d.row i) v ∧ a.stop x ∈ a.offer v
  case neg => exact h _ hx ⟨(a.matched _ hx).resolve_right hn,hn⟩
  obtain ⟨v,hv,hl,he⟩ := hn
  apply step _ hx _ hv hl he
  by_contra h'
  exact hl.not_ge (hm _ (mem_filter.mpr ⟨hv,h'⟩))

lemma duration {x : ℝ}
    (h : ∀ u ∈ d.labels i, a.leader u → H.rayTime k L (d.row i) u ≤ x) :
    ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ x :=
  a.ascend _ h (fun _ _ _ _ hl _ hs => hl.le.trans hs)

theorem purchase (hc : ∀ e, 0 ≤ c e) :
    ∃ N, H.connects N (d.tree i) ∧ price c N ≤ bill + ∑ u ∈ d.labels i, cost u := by
  let p u t N := H.holder N u = H.G.part N (a.stop u t) ∧
    ∀ f ∈ a.offer u, H.G.part N (f t) = H.G.part N (a.stop u t)
  have hm (u t S T) (hs : S ⊆ T) (hh : p u t S) : p u t T :=
    ⟨enlarge hh.1 hs,fun f hf => enlarge (hh.2 _ hf) hs⟩
  have hh := funds.family hc (d.labels i) cost p hm a.piece
  have hn : funds c (bill + ∑ u ∈ d.labels i, cost u) (fun _ N => H.connects N (d.tree i)) := by
    refine funds.join hc a.base hh le_rfl ?_
    intro t S T hS hT
    have hr (u) (hu : u ∈ d.labels i) :
        H.holder (S ∪ T) u = H.G.part (S ∪ T) (a.anchor t) := by
      refine a.ascend (fun v => H.holder (S ∪ T) v = H.G.part (S ∪ T) (a.anchor t)) ?_ ?_ u hu
      · intro w hw he
        exact (enlarge (hT w hw).1 subset_union_right).trans
          (enlarge (hS.2 _ he.1) subset_union_left)
      · intro w hw v hv _ he hp
        exact (enlarge ((hT w hw).1.trans (((hT v hv).2 _ he).trans (hT v hv).1.symm))
          subset_union_right).trans hp
    have he (u) (hu : u ∈ d.tree i) :
        H.holder (S ∪ T) u = H.G.part (S ∪ T) (a.anchor t) := by
      rcases mem_union.mp hu with hu|hu
      · exact hr _ hu
      exact enlarge (hS.1 u (mem_filter.mp hu).2) subset_union_left
    exact fun u hu v hv => (he _ hu).trans (he _ hv).symm
  obtain ⟨_,_,_,N,hp,hN⟩ := hn.choose
  exact ⟨N,hN,hp⟩

end Attachment
end Pruning.Run.Family
end ForestBCR
end
