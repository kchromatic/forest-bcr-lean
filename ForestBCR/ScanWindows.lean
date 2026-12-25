import ForestBCR.ScanJoined
import ForestBCR.WindowOffers

/-!
# Networks for child-window overlaps

The contacts of each token are listed in path order, with duplicated
positions permitted. Both purchases use only this list. The suffix
purchase omits the initial link, which saves the lifetime of the label.
-/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Deletion.Spine ForestBCR.Window
open scoped Classical
variable {n m k : ℕ} (c : Fin m → ℚ) (w : RatPoint m k n)
    [LinearOrder (Fin k)] {H : Run (Fin n) (Fin m) (Fin k) (Fin n)}
    {L : List (Phase (Fin n) (Fin m))} {K : Finset (Fin m) → Finset (Fin n) → Fin k}
    {P : Finset (Fin m)} {S : Finset (Fin k × Bool)}
    {J T C : Type} [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet K L C}
    (d : H.Traffic K L (realWeights c) S v)
    (hist : H.G.History H.x.total P (realWeights c) L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ i, H.Primary i (K (H.edges i)))
    (μ : s.Mosaic d.grid) {l : Lists H.G H.root H.x} {h : Family.Supplements H}
    (z : s.Owners l h) {t : T}
    {r : List (Traffic.Index C (Fin m))} {u : List Anchor}
local notation "pointAt" => fun i => Traffic.atPoint d μ i t
local notation "timeAt" => fun i => Traffic.atLo d μ i t
local notation "baseAt" => H.loc (Traffic.loc d t)
local notation "τ" => Traffic.walks d hist hs ho hk μ z
local notation "π" => Sheet.Children.chart (Traffic.children d hist hs ho hk μ) z
open WindowWalks

structure Contacts (t : T) (r : List (Traffic.Index C (Fin m))) (u : List Anchor) : Prop where
  positions : ∀ i, i ∈ r ↔ i ∈ d.childList μ t
  sorted : r.Pairwise (fun i j => d.atLo μ i t ≤ d.atLo μ j t)
  anchors : List.Forall₂ paints u (r.map (fun i => d.atPoint μ i t))

variable (a : Contacts c d μ t r u) (hc : ∀ i, 0 ≤ c i)

attribute [local instance 5000] klassSpine
include a hist hs ho hk
theorem prefix_cost {j : J} (hj : j ∈ (π).earlier t) :
    funds (realWeights c) (lead (π) t j) (fun θ N =>
      ∃ x ∈ r.map (pointAt), H.G.part N (H.loc (d.reg.label j)) = H.G.part N (x θ)) := by
  refine ((τ).prefix_funds hj).modify le_rfl ?_
  rintro θ N ⟨i,e,hi,he⟩
  obtain ⟨h₁,h₂⟩ := (d.hit hist hs ho hk μ).mp hi
  refine ⟨d.atPoint μ (i,e) t,List.mem_map.mpr ⟨(i,e),(a.positions _).mpr
    (mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩),rfl⟩,?_⟩
  rw [← d.common hist μ h₁ h₂]
  exact he

include hc
theorem whole_window (a₀ : Anchor) (h₀ : paints a₀ (site (baseAt))) :
    ∃ B ∈ walkMasks (request H.G c w) (a₀::u), Entire (τ) t (edges m B) := by
  have hp := d.ordered hist hs hk μ (d.childList μ t) (d.position hist μ)
  have he := d.bounded hist μ (t:=t)
  have hl : 0 ≤ d.cost t := by
    unfold Traffic.cost;split
    · exact (d.visit t).steps.walk.nn hist.cost_nonneg
    exact le_rfl
  have ha (i) (hi : i ∈ r) : link H.G (realWeights c) (d.atLo μ i t - 0)
      (site (baseAt)) (d.atPoint μ i t) := by
    rw [sub_zero]
    exact (d.before μ (d.position hist μ i ((a.positions _).mp hi))).1
  obtain ⟨B,hB,θ,hθ⟩ := joined H.G c w (I:=(π).earlier t) (cost:=lead (π) t)
    (loc:=fun j => H.loc (d.reg.label j)) hc hp he hl (fun i => (a.positions i).mp) ha a.sorted h₀
    a.anchors (fun j hj => (prefix_cost c d hist hs ho hk μ z a hj).modify le_rfl (by
      rintro θ N ⟨x,hx,hx'⟩;exact ⟨x,List.mem_cons_of_mem _ hx,hx'⟩))
  rw [sub_zero] at hθ
  exact ⟨B,hB,hθ⟩


theorem tail_window :
    ∃ B ∈ walkMasks (request H.G c w) u, Tail (τ) t (edges m B) := by
  by_cases hn : (π).earlier t |>.Nonempty
  case neg =>
    exact ⟨_,List.mem_map.mpr ⟨1,List.mem_cons_self ..,rfl⟩,fun h => (hn h).elim⟩
  have ha : r ≠ [] := by
    obtain ⟨j,hj⟩ := hn
    obtain ⟨_,_,i,hi⟩ := mem_filter.mp hj
    obtain ⟨e,he,_⟩ := (π).meet_offer hi
    have hu := (a.positions (i,e)).mpr
      (mem_filter.mpr ⟨mem_univ _,(d.hit hist hs ho hk μ).mp he⟩)
    exact List.ne_nil_of_mem hu
  obtain ⟨i,r,rfl⟩ := List.exists_cons_of_ne_nil ha
  have hw := a.anchors
  rw [List.map_cons] at hw
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h;rw [h] at hw;cases hw)
  obtain ⟨hb,hu⟩ := List.forall₂_cons.mp hw
  have hi := (a.positions _).mp (List.mem_cons_self ..)
  have ht (j) (hj : j ∈ r) := (a.positions _).mp (List.mem_cons_of_mem _ hj)
  have hp := d.ordered hist hs hk μ (d.childList μ t) (d.position hist μ)
  have he := d.bounded hist μ (t:=t)
  have hl : (v.v t).l ≤ d.atLo μ i t :=
    (μ.include_lo (d.low t) (mem_filter.mp hi).2.1.2.2.1).trans
      (d.before μ (d.position hist μ i hi)).2
  obtain ⟨hr,hr'⟩ := List.pairwise_cons.mp a.sorted
  have hm j hj := (hp.joins i hi j (ht j hj) (hr j hj)).up
    (sub_le_sub_left hl (d.atLo μ j t))
  obtain ⟨B,hB,θ,hθ⟩ := joined H.G c w (I:=(π).earlier t) (cost:=lead (π) t)
    (loc:=fun j => H.loc (d.reg.label j)) hc hp he (hl.trans (he _ hi)) ht hm hr' hb hu
    (fun j hj => prefix_cost c d hist hs ho hk μ z a hj)
  refine ⟨B,hB,fun _ => ⟨d.atPoint μ i t θ,?_⟩⟩
  rw [d.unit] at hθ
  exact hθ


omit a hist hs ho hk hc
attribute [-instance] klassSpine

def ContactData (pool : List (List Anchor)) :=
  ∀ t, ∃ a₀ u r, a₀::u ∈ pool ∧ paints a₀ (site (H.loc (d.loc t))) ∧ Contacts c d μ t r u

include hist hs ho hk hc
theorem listed_windows {G : Network (Fin n) (Fin m) (Fin k)} {s₀ : Slot}
    {B : Builder} {W : WalkBuilder} (hg : H.G = G)
    (a : ContactData c d μ (W (request G c w,s₀))) :
    ListedWalks (τ) (index (catalog B (walkCatalog W)) m (request G c w) s₀) := by
  subst G
  constructor
  · intro t
    obtain ⟨a₀,u,r,hm,h₀,hr⟩ := a t
    obtain ⟨b,hb,hb'⟩ := whole_window c w d hist hs ho hk μ z hr hc a₀ h₀
    exact ⟨edges m b,mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hm,List.mem_append_left _ hb⟩))),hb'⟩
  intro t
  obtain ⟨a₀,u,r,hm,h₀,hr⟩ := a t
  obtain ⟨b,hb,hb'⟩ := tail_window c w d hist hs ho hk μ z hr hc
  exact ⟨edges m b,mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,hm,List.mem_append_right _ hb⟩))),hb'⟩

end ForestBCR.Poly.Scan
end
