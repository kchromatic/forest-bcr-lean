import ForestBCR.Bridges

/-! # Charging the degrees of active components -/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {S R : Finset E}

def parts (G : Network V E D) (S : Finset E) := univ.image (G.part S)
def act (G : Network V E D) (S : Finset E) := (G.parts S).filter G.separates

theorem mem_parts (G : Network V E D) (S : Finset E) (v : V) :
    G.part S v ∈ G.parts S := mem_image_of_mem _ (mem_univ _)

theorem closed_of_part {U : Finset V} (h : U ∈ G.parts S) : G.closed S U := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact G.part_closed S v

theorem mem_part_iff_eq {U : Finset V} (h : U ∈ G.parts S) (v : V) :
    v ∈ U ↔ G.part S v = U := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  exact ⟨part_eq,fun hh => hh ▸ G.self_part S v⟩

theorem part_grow {T : Finset E} (h : S ⊆ T) (v : V) :
    G.part S v ⊆ G.part T v :=
  (part_cut (S:=S) (G:=G) (U:=G.part T v)
    (fun _ he => G.part_closed T v _ (h he)) v).mpr (G.self_part T v)

theorem touched_parts (G : Network V E D) (S R : Finset E) :
    G.touched S R ⊆ G.parts S := by
  intro U hu
  rcases mem_union.mp hu with h|h <;> obtain ⟨e,_,rfl⟩ := mem_image.mp h <;> apply mem_parts

theorem touched_incident (hR : G.essential S R) {U : Finset V} (h : U ∈ G.touched S R) :
    ∃ e ∈ R, G.crosses U e := by
  have main (e) (he : e ∈ R) : G.part S (G.left e) ≠ G.part S (G.right e) := by
    obtain ⟨T,_,hc,hx,_⟩ := hR e he
    intro heq
    apply hx
    rw [← part_cut hc, ← part_cut hc (G.right e), heq]
  have hp := G.touched_parts S R h
  rcases mem_union.mp h with h|h <;> obtain ⟨e,he,rfl⟩ := mem_image.mp h <;>
    refine ⟨e,he,?_⟩ <;> simp only [crosses,splits,mem_part_iff_eq hp] <;> simp [main e he, Ne.symm (main e he)]

def rate (G : Network V E D) (A : Finset (Finset V)) (e : E) : ℝ :=
  ∑ U ∈ A, if G.crosses U e then (1:ℝ) else 0
variable {A : Finset (Finset V)}

omit [Fintype V] in
theorem rate_eq (G : Network V E D) (A : Finset (Finset V)) (e : E) :
    G.rate A e = ((A.filter (fun U => G.crosses U e)).card : ℝ) :=
  sum_boole _ _

omit [Fintype V] in
theorem rate_nonneg (G : Network V E D) (A : Finset (Finset V)) (e : E) :
    0 ≤ G.rate A e := by rw [rate_eq]; exact Nat.cast_nonneg _

omit [Fintype V] in
theorem rate_pos {e : E} {U : Finset V} (hu : U ∈ A) (he : G.crosses U e) :
    0 < G.rate A e := by
  rw [rate_eq]
  exact_mod_cast card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,he⟩⟩

theorem rate_zero {e : E} (ha : A ⊆ G.parts S) (he : e ∈ S) : G.rate A e = 0 := by
  exact sum_eq_zero fun U hu => ite_eq_right (not_not.mpr (closed_of_part (ha hu) _ he))

theorem rate_le_two {e : E} (ha : A ⊆ G.parts S) : G.rate A e ≤ 2 := by
  let L : Finset (Finset V) := {G.part S (G.left e),G.part S (G.right e)}
  have sub : A.filter (fun U => G.crosses U e) ⊆ L := by
    intro U hu
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    unfold crosses splits at hc
    rw [mem_part_iff_eq (ha h),mem_part_iff_eq (ha h)] at hc
    simp only [L,mem_insert,mem_singleton]
    by_contra! hne
    exact hc (iff_of_false (Ne.symm hne.1) (Ne.symm hne.2))
  have h : L.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  rw [rate_eq]
  exact_mod_cast (card_le_card sub).trans h

omit [Fintype V] in
theorem degree_sum (G : Network V E D) (A : Finset (Finset V)) (R : Finset E) :
    price (G.rate A) R = ∑ U ∈ A, ((R.filter (G.crosses U)).card : ℝ) := by
  unfold price rate
  rw [sum_comm]
  exact sum_congr rfl fun U _ => sum_boole _ _

/-- Charging works for any active family including all separating parts.
The correction of two applies whenever some edge remains to buy. -/
theorem degree_bound (hf : G.feasible (S ∪ R)) (hR : G.essential S R)
    (ha : A ⊆ G.parts S) (hsep : G.act S ⊆ A) (hr : R.Nonempty) :
    price (G.rate A) R + 2 ≤ 2 * A.card := by
  let T := G.touched S R \ A
  have hp : A ∪ T ⊆ G.parts S :=
    union_subset ha (Subset.trans sdiff_subset (G.touched_parts S R))
  have hbig : price (G.rate (A ∪ T)) R ≤ 2 * R.card := by
    calc
      _ ≤ ∑ _e ∈ R, (2:ℝ) := sum_le_sum fun _ _ => rate_le_two hp
      _ = _ := by simp [mul_comm]
  have hi : 2 * T.card ≤ price (G.rate T) R := by
    rw [degree_sum]
    calc
      _ = ∑ _U ∈ T, (2:ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro U hU
        obtain ⟨ht,hn⟩ := mem_sdiff.mp hU
        have hmem := G.touched_parts S R ht
        have hns : ¬ G.separates U := fun h => hn (hsep (mem_filter.mpr ⟨hmem,h⟩))
        exact_mod_cast no_leaf hf hR (closed_of_part hmem) hns (touched_incident hR ht)
  have hc : R.card + 1 ≤ A.card + T.card := by
    apply (touched_rank hR hr).trans
    apply le_trans _ (card_union_le A T)
    exact card_le_card fun _ hu => mem_union.mpr (or_iff_not_imp_left.mpr
      fun hn => mem_sdiff.mpr ⟨hu,hn⟩)
  have hd : Disjoint A T := by exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [degree_sum, sum_union hd, ← degree_sum, ← degree_sum] at hbig
  have h' : (R.card:ℝ) + 1 ≤ A.card + (T.card:ℝ) := by exact_mod_cast hc
  linarith
end ForestBCR.Network
