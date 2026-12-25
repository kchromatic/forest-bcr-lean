import ForestBCR.OwnerWidth
import ForestBCR.WidthBudget
import ForestBCR.Suffix

/-!
# Actual connecting trees for the width comparison

At a matched port the owner path is purchased in full. Therefore the
child prefix need only reach the tail of the shared arc. At the root
the entire child route suffices. Both comparisons use the same test.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Routing
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {r : R} {i : D}
    {u : ℝ} {v : D × Bool} {P : Finset E}
    {k : Finset E → Finset V → D} {L : List (Phase V E)} {c x : E → ℝ}
    {A B C : Finset (E ⊕ E)} {z : V}

def offer (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (j : Triple D) :=
  if j ∈ H.tests then max ((H.tripleTrial k L c).score j) 0 else 0

lemma offer_nn (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (j : Triple D) :
    0 ≤ H.offer k L c j := by unfold offer; split; exact le_max_right _ _; exact le_rfl

def excessPrice (H : Run V E D R) (L : List (Phase V E)) (r : R) (c : E → ℝ) :=
  price (H.G.toll L (H.root r) c)

omit [Fintype D] [LinearOrder D] in
lemma excessPrice_eq {s : V} (ha : Route H.G.src H.G.dst (H.root r) s A)
    (L : List (Phase V E)) (c : E → ℝ) :
    price (arcCost c) A = H.excessPrice L r c A + H.G.phi L (H.root r) s := by
  have ht := ha.telescope (H.G.phi L (H.root r))
  rw [phi_root,sub_zero] at ht
  simp only [excessPrice,price,toll,sum_sub_distrib,ht,sub_add_cancel]

def contact (G : Network V E D) (y z : V) (A B C : Finset (E ⊕ E)) :=
  z = y ∨ ∃ e ∈ C, (e ∈ A ∨ e ∈ B) ∧ G.src e = z

omit [Fintype D] [LinearOrder D] in
lemma contact_prefix (hist : H.G.History x P c L)
    (ha : Route H.G.src H.G.dst (H.root r) (H.G.first i) A)
    (hb : Route H.G.src H.G.dst (H.root r) (H.G.second i) B)
    (hc : Route H.G.src H.G.dst (H.root r) (H.loc v) C)
    (hz : contact H.G (H.root r) z A B C) :
    ∃ T : Finset E, (∀ S : Finset E, T ⊆ S → A.image und ⊆ S → B.image und ⊆ S →
      H.G.part S (H.loc v) = H.G.part S (H.root r)) ∧
      price c T + H.G.phi L (H.root r) z ≤ price (arcCost c) C := by
  rcases hz with rfl|⟨e,he,h,rfl⟩
  · exact ⟨C.image und,fun S h _ _ => hc.part h,
      by rw [phi_root,add_zero]; exact arc_price hist.cost_nonneg _⟩
  obtain ⟨T,ht,ht'⟩ := hc.prefix_cost he hist
  refine ⟨T,fun S hT hA hB => (ht _ hT).trans ?_,ht'⟩
  rcases h with h|h
  · obtain ⟨W,hw,hW⟩ := ha.suffix h
    exact hW.part ((image_mono _ hw).trans hA)
  · obtain ⟨W,hw,hW⟩ := hb.suffix h
    exact hW.part ((image_mono _ hw).trans hB)

omit [Fintype D] in
lemma physical_contact (hist : H.G.History x P c L)
    (ha : Route H.G.src H.G.dst (H.root r) (H.G.first i) A)
    (hb : Route H.G.src H.G.dst (H.root r) (H.G.second i) B)
    (hc : Route H.G.src H.G.dst (H.root r) (H.loc v) C)
    (hz : contact H.G (H.root r) z A B C) :
    ∃ S, H.connects S (triple (i,v)) ∧
      price c S + H.G.phi L (H.root r) z ≤
        price (arcCost c) C + price (arcCost c) A + price (arcCost c) B := by
  obtain ⟨T,ht,ht'⟩ := contact_prefix hist ha hb hc hz
  let S := (T ∪ A.image und) ∪ B.image und
  have hA : A.image und ⊆ S := subset_union_right.trans subset_union_left
  have hB : B.image und ⊆ S := subset_union_right
  have hp (w) (hw : w ∈ triple (i,v)) : H.holder S w = H.G.part S (H.root r) := by
    rcases mem_insert.mp hw with hh|hh
    · rw [hh]; exact ha.part hA
    rcases mem_insert.mp hh with hh|hh
    · rw [hh]; exact hb.part hB
    rw [mem_singleton.mp hh]
    exact ht S (subset_union_left.trans subset_union_left) hA hB
  refine ⟨S,fun w hw w' hw' => (hp w hw).trans (hp w' hw').symm,?_⟩
  have hn := hist.cost_nonneg
  unfold S
  linarith only [ht',price_union hn T (A.image und),
    price_union hn (T ∪ A.image und) (B.image und),arc_price hn A,arc_price hn B]

def errorTime (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (u : ℝ) (i : D) :=
  H.thirdTime L r i + H.badTime k L r u

def usableTotal (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (i : D) (v : D × Bool) :=
  integrate L (H.usePhase k r i v)

/-- Profit bound at a port. The term φ(z) accounts for all usable
locations still to be traversed after the port. -/
theorem contact_price (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hi : owns (share H.x r) u i) (hv : H.Child k L r u v)
    (ha : Route H.G.src H.G.dst (H.root r) (H.G.first i) A)
    (hb : Route H.G.src H.G.dst (H.root r) (H.G.second i) B)
    (hc : Route H.G.src H.G.dst (H.root r) (H.loc v) C)
    (hz : contact H.G (H.root r) z A B C) :
    H.longest k L r u - H.usableTotal k L r i v + H.G.phi L (H.root r) z -
      3 * H.errorTime k L r u i - H.offer k L c (i,v) ≤
      H.excessPrice L r c C + H.excessPrice L r c A + H.excessPrice L r c B := by
  obtain ⟨S,hS,hprice⟩ := physical_contact hist ha hb hc hz
  have ht := hi.iff_rival.mp hv.1
  obtain ⟨hm,hb'⟩ := test_bound (u:=(i,v)) ht.1.ne hS k L c
  have hcr := triple_credit hist hs.covers ho hk ht.1
  have hp := owner_pair hist hs.covers ho hk hi
  have hr := child_route (v:=v) hist hs.covers ho hk hi ht.2
  rw [excessPrice_eq ha,excessPrice_eq hb,excessPrice_eq hc] at hprice
  unfold usableTotal errorTime offer
  rw [ite_eq_left hm]
  linarith only [hv.time,hprice,hcr,hp,hr,hb'.trans (le_max_left _ 0)]

end ForestBCR.Pruning.Run
end
