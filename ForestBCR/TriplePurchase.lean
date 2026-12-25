import ForestBCR.BundleRank
import ForestBCR.WidthProfiles

/-!
# Physical triple trial

The scores come from actual edge sets minimizing price among all
connections of the three terminals. An arbitrary comparison can use
more expensive connections. Pairwise-disjoint demand sets imply the
hypothesis of the group-rank lemma. Thus the sum of greedy scores is
bounded by one timed completion of the purchases' union.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R W : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R}
    {S P : Finset E} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {t₀ : ℝ}

/-- The first coordinate is the two-label demand. -/
abbrev Triple (D : Type) := D × D × Bool

omit [Fintype D] in
def triple (u : Triple D) : Finset (D × Bool) :=
  {(u.1,false), (u.1,true), u.2}

def tests (H : Run V E D R) :=
  univ.filter (fun u : Triple D => u.1 ≠ u.2.1 ∧ ∃ S, H.connects S (triple u))

def connection (H : Run V E D R) (c : E → ℝ) (u : Triple D) :=
  let X := univ.filter fun S => H.connects S (triple u)
  if h : X.Nonempty then (X.exists_min_image (price c) h).choose else ∅

theorem connection_optimal (c : E → ℝ) {u : Triple D} (hu : u ∈ H.tests) :
    H.connects (H.connection c u) (triple u) ∧
    ∀ S, H.connects S (triple u) → price c (H.connection c u) ≤ price c S := by
  let X := univ.filter fun S => H.connects S (triple u)
  obtain ⟨S,hs⟩ := (mem_filter.mp hu).2.2
  have hn : X.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hh := (X.exists_min_image (price c) hn).choose_spec
  unfold connection
  rw [dite_eq_left hn]
  exact ⟨(mem_filter.mp hh.1).2,fun S h => hh.2 S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def tripleTrial (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) : Triples.Trial (Triple D) D where
  left u := u.1
  right u := u.2.1
  score u := H.groupCredit k L (triple u) - price c (H.connection c u)

lemma test_bound {u : Triple D} (hne : u.1 ≠ u.2.1) (hs : H.connects S (triple u))
    (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ) :
    u ∈ H.tests ∧
    H.groupCredit k L (triple u) - price c S ≤ (H.tripleTrial k L c).score u := by
  have hu : u ∈ H.tests := mem_filter.mpr ⟨mem_univ _,hne,S,hs⟩
  exact ⟨hu,sub_le_sub le_rfl ((connection_optimal c hu).2 S hs)⟩

omit [Fintype D] in
theorem triple_use {u : Triple D} {v : D × Bool} (hv : v ∈ triple u) :
    u.1 = v.1 ∨ u.2.1 = v.1 := by
  simp only [triple,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> simp

lemma triple_disjoint {J : Finset (Triple D)} (hj : (H.tripleTrial k L c).valid J) :
    (↑J : Set (Triple D)).PairwiseDisjoint triple := by
  intro u hu v hv hne
  refine disjoint_left.mpr ?_
  intro w hwu hwv
  have hh := hj.2 _ hu _ hv hne
  apply hh
  change (v.1 = u.1 ∨ v.2.1 = u.1) ∨ (v.1 = u.2.1 ∨ v.2.1 = u.2.1)
  rcases triple_use hwu with h|h
  · exact Or.inl (h.symm ▸ triple_use hwv)
  · exact Or.inr (h.symm ▸ triple_use hwv)

section
variable [LinearOrder (Triple D)]

def picked (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) :=
  (H.tripleTrial k L c).greedy H.tests.card H.tests

def buyTriples (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) :=
  (H.picked k L c).biUnion (H.connection c)

theorem triple_gain (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    let Q := H.buyTriples k L c
    ∑ u ∈ H.picked k L c, (H.tripleTrial k L c).score u ≤
      2 * H.G.savedRank Q L - price c Q := by
  have hv := (H.tripleTrial k L c).greedy_valid H.tests.card H.tests
  exact integrated_group_gain hist hs.covers hk (triple_disjoint hv.2) (H.connection c)
    (fun u hu => (connection_optimal c (hv.1 hu)).1)

/-- Triple selection with comparison copies and actual edge sets. -/
theorem physical_triples [Fintype W] (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) {b : ℝ} (hb : 0 ≤ b)
    (id : W → Triple D) (C : W → Finset E) (mass : W → ℝ)
    (hne : ∀ w, (id w).1 ≠ (id w).2.1)
    (hc : ∀ w, H.connects (C w) (triple (id w))) (hm : ∀ w, 0 ≤ mass w)
    (hcap : ∀ i, ∑ w with ((id w).1 = i ∨ (id w).2.1 = i), mass w ≤ b)
    (ht : let Q := H.buyTriples k L c
          2 * H.G.savedRank Q L - price c Q ≤ t₀) :
    ∑ w, mass w * (H.groupCredit k L (triple (id w)) - price c (C w)) ≤ 2*b*t₀ := by
  have hu (w) := test_bound (u:=id w) (hne w) (hc w) k L c
  refine (H.tripleTrial k L c).triple_selection H.tests hb id (fun w => (hu w).1) mass _
    hm (fun w => (hu w).2) ?_ ((triple_gain hist hs hk).trans ht)
  intro i
  refine le_trans (le_of_eq ?_) (hcap i)
  apply sum_congr _ (fun j _ => rfl)
  ext w; rw [mem_filter,mem_filter]; rfl

end

/-- A tie-breaking order always exists. -/
@[instance_reducible] def tripleOrder (D : Type) [Fintype D] : LinearOrder (Triple D) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

end ForestBCR.Pruning.Run
end
