import ForestBCR.Model

/-!
# A common endpoint gives a unit lower bound per distinct leaf

In row `r`, charge each leaf at its own singleton cut, except that a leaf at
`root r` is charged at the common endpoint. Swapping the two vertices keeps
the charged vertices distinct. This works even if several rows have the same root.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical

variable {V E D R I : Type} [Fintype I]

-- A directed arc leaves at most one of a family of distinct singleton cuts.
private lemma singleton_charges {w : I → V} (hw : Function.Injective w)
    (u v : V) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, if u ∈ ({w i} : Finset V) ∧ v ∉ ({w i} : Finset V) then a else 0) ≤ a := by
  calc
    _ ≤ ∑ i, if u = w i then a else 0 := by
      apply sum_le_sum
      intro i _
      by_cases h : u = w i <;> simp [h]
      split <;> simp [ha]
    _ = ∑ z ∈ univ.image w, if u = z then a else 0 :=
      (sum_image (f := fun z => if u = z then a else 0) hw.injOn).symm
    _ ≤ a := by rw [sum_ite_eq]; split <;> simp [ha]

variable [Fintype E] [Fintype R] {G : Network V E D} {root : R → V} {x : Point E D R}

/-- Every distinct leaf with a demand to `s` costs one unit. The index set `I`
may select just some of the demands, in either endpoint order. -/
theorem Valid.star_bound (h : G.Valid root x) {s : V} {leaf : I → V}
    (hinj : Function.Injective leaf) (hne : ∀ i, leaf i ≠ s)
    (hd : ∀ i, ∃ d, G.meet {s} d ∧ G.meet {leaf i} d) :
    (Fintype.card I : ℝ) ≤ budget (fun _ => 1) x.total := by
  choose d hs hl using hd
  have row (r : R) : (∑ i, x.p (d i) r) ≤ ∑ e, (x.fwd r e + x.rev r e) := by
    let w := Equiv.swap s (root r) ∘ leaf
    have hw : Function.Injective w := (Equiv.swap s (root r)).injective.comp hinj
    calc
      _ ≤ ∑ i, G.outgoing (x.fwd r) (x.rev r) {w i} := by
        apply sum_le_sum
        intro i _
        by_cases hi : leaf i = root r
        · have hr : root r ≠ s := hi ▸ hne i
          rw [show w i = s by simp [w, hi]]
          exact h.cut r _ _ (by simpa using hr) (hs i)
        · rw [show w i = leaf i from Equiv.swap_apply_of_ne_of_ne (hne i) hi]
          exact h.cut r _ _ (by simpa using Ne.symm hi) (hl i)
      _ ≤ _ := by
        unfold outgoing
        rw [sum_comm]
        apply sum_le_sum
        intro e _
        rw [sum_add_distrib]
        exact add_le_add (singleton_charges hw _ _ (h.fwd r e))
          (singleton_charges hw _ _ (h.rev r e))
  calc
    _ = ∑ i, ∑ r, x.p (d i) r := by simp [h.mass]
    _ = ∑ r, ∑ i, x.p (d i) r := sum_comm
    _ ≤ ∑ r, ∑ e, (x.fwd r e + x.rev r e) := sum_le_sum fun r _ => row r
    _ = _ := by simp only [budget, Point.total, one_mul]; rw [sum_comm]

/-- For a list of demands `(s, vᵢ)` with distinct leaves, count all demands. -/
theorem Valid.star_demand_bound [Fintype D] (h : G.Valid root x) {s : V}
    (hs : ∀ i, G.first i = s) (hne : ∀ i, G.second i ≠ s)
    (hinj : Function.Injective G.second) :
    (Fintype.card D : ℝ) ≤ budget (fun _ => 1) x.total :=
  h.star_bound hinj hne fun i =>
    ⟨i, Or.inl (mem_singleton.mpr (hs i)), Or.inr (mem_singleton_self _)⟩

/-- If every vertex except `s` is a leaf, the unit-cost bound is `n - 1`. -/
theorem Valid.spanning_star_bound [Fintype V] (h : G.Valid root x) {s : V}
    (hd : ∀ v, v ≠ s → ∃ d, G.meet {s} d ∧ G.meet {v} d) :
    (Fintype.card V : ℝ) - 1 ≤ budget (fun _ => 1) x.total := by
  have hcard : Fintype.card {v : V // v ≠ s} = Fintype.card V - 1 := by
    simp
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hb := h.star_bound (leaf := fun v : {v : V // v ≠ s} => v.val)
    Subtype.val_injective (fun v => v.property) (fun v => hd v.val v.property)
  simpa only [hcard, Nat.cast_sub hpos, Nat.cast_one] using hb

end ForestBCR.Network
