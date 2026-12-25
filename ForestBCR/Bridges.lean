import ForestBCR.Model

/-!
# Forests relative to already purchased edges

Every edge of a minimal extension admits a private demand cut closed
on the purchases. The rank argument splits a vertex set along a private
cut without requiring a simple graph encoding.
-/
noncomputable section
namespace ForestBCR
open Finset
open scoped Classical

theorem rank_bound {W E : Type} (a b : E → W) (R : Finset E) (K : Finset W)
    (hk : K.Nonempty) (ends : ∀ e ∈ R, a e ∈ K ∧ b e ∈ K)
    (priv : ∀ e ∈ R, ∃ p : W → Prop, (¬ (p (a e) ↔ p (b e))) ∧
        ∀ f ∈ R, f ≠ e → (p (a f) ↔ p (b f))) : R.card + 1 ≤ K.card := by
  induction R using Finset.strongInductionOn generalizing K with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|⟨e,he⟩
    · simpa [h] using card_pos.mpr hk
    obtain ⟨p,hp,hsep⟩ := priv e he
    obtain ⟨ha,hb⟩ := ends e he
    have aux (q : W → Prop) (h : ¬ (q (a e) ↔ q (b e)))
        (h' : ∀ f ∈ R, f ≠ e → (q (a f) ↔ q (b f))) :
        ((R.erase e).filter fun f => q (a f)).card + 1 ≤ (K.filter q).card := by
      have sub : (R.erase e).filter (fun f => q (a f)) ⊆ R :=
        (filter_subset _ _).trans (erase_subset _ _)
      refine ih _ ⟨sub, fun ht => (notMem_erase _ _) (mem_filter.mp (ht he)).1⟩ _
        ?_ ?_ ?_
      · by_cases he' : q (a e)
        · exact ⟨_,mem_filter.mpr ⟨ha, he'⟩⟩
        · exact ⟨_,mem_filter.mpr ⟨hb, by by_contra hb'; exact h (iff_of_false he' hb')⟩⟩
      · intro f hf
        obtain ⟨hf',hfa⟩ := mem_filter.mp hf
        obtain ⟨hne,hfr⟩ := mem_erase.mp hf'
        obtain ⟨h1,h2⟩ := ends f hfr
        exact ⟨mem_filter.mpr ⟨h1,hfa⟩,mem_filter.mpr ⟨h2,(h' f hfr hne).mp hfa⟩⟩
      · intro f hf
        obtain ⟨q',hq,hq'⟩ := priv f (sub hf)
        exact ⟨q',hq,fun g hg => hq' g (sub hg)⟩
    have h1 := aux p hp hsep
    have h2 := aux (fun x => ¬p x) (fun h => hp (not_iff_not.mp h))
      (fun f hf hne => not_congr (hsep f hf hne))
    have h3 := card_filter_add_card_filter_not (s:=K) p
    have h4 := card_filter_add_card_filter_not (s:=R.erase e) (fun f => p (a f))
    have h5 := card_erase_add_one he
    have both := Nat.add_le_add h1 h2
    rw [add_right_comm, ← add_assoc] at both
    rw [← h5, ← h4, ← h3]
    convert both using 1 <;> congr 5

namespace Network
variable {V E D : Type} {G : Network V E D} {S R : Finset E}

def essential (G : Network V E D) (S R : Finset E) :=
  ∀ e ∈ R, ∃ U, G.separates U ∧ G.closed S U ∧ G.crosses U e ∧ G.closed (R.erase e) U

/-- Reverse deletion, expressed by its minimal output property. -/
theorem prune (hf : G.feasible (S ∪ R)) :
    ∃ T ⊆ R, G.feasible (S ∪ T) ∧ G.essential S T := by
  let L := R.powerset.filter fun T => G.feasible (S ∪ T)
  obtain ⟨T,ht,hmin⟩ := exists_min_image L Finset.card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hf⟩⟩
  obtain ⟨hsub,hgood⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp hsub
  refine ⟨T,ts,hgood,?_⟩
  intro e he
  have hn : ¬ G.feasible (S ∪ T.erase e) := by
    intro hy
    exact (not_le_of_gt (card_erase_lt_of_mem he)) (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans ts),hy⟩))
  unfold feasible at hn
  push Not at hn
  obtain ⟨U,hu,hsep⟩ := hn
  refine ⟨U,hsep,fun f h => hu _ (mem_union_left _ h),?_,fun f h => hu _ (mem_union_right _ h)⟩
  intro heq
  refine hgood U ?_ hsep
  intro f h
  by_cases hh : f = e
  · exact hh.symm ▸ heq
  · exact hu f ((mem_union.mp h).elim (mem_union_left _) fun hf =>
      mem_union_right _ (mem_erase.mpr ⟨hh,hf⟩))

theorem prune_cost {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (hf : G.feasible R) :
    ∃ T, G.feasible T ∧ G.forest T ∧ price c T ≤ price c R := by
  obtain ⟨T,ht,hf',he⟩ := prune (S:=∅) (R:=R) (G:=G) (by simpa)
  refine ⟨T,by simpa using hf',?_,sum_le_sum_of_subset_of_nonneg ht (fun e _ _ => hc e)⟩
  intro e h
  obtain ⟨U,_,_,hu,hU⟩ := he e h
  exact ⟨U,hu,hU⟩

theorem feasible_hit (hf : G.feasible R) {U : Finset V} (hu : G.separates U) :
    ∃ e ∈ R, G.crosses U e := by
  by_contra! h
  exact hf U (fun e he => not_not.mp (h e he)) hu


/-- An inactive shore cannot be incident to just one essential edge.
Flipping that shore would otherwise produce an uncovered demand cut. -/
theorem no_leaf [Fintype V] (hf : G.feasible (S ∪ R)) (hR : G.essential S R)
    {U : Finset V} (hc : G.closed S U) (hn : ¬G.separates U)
    (hh : ∃ e ∈ R, G.crosses U e) : 2 ≤ (R.filter (G.crosses U)).card := by
  obtain ⟨e,he,hx⟩ := hh
  obtain ⟨W,⟨i,hi⟩,hs,hw,ht⟩ := hR e he
  let T := univ.filter fun v => ¬(v ∈ W ↔ v ∈ U)
  have heq (v : V) : v ∈ T ↔ ¬ (v ∈ W ↔ v ∈ U) := by simp [T]
  have hns : G.first i ∈ U ↔ G.second i ∈ U := by
    by_contra hn'
    exact hn ⟨i,hn'⟩
  have hsep : G.separates T := by
    refine ⟨i,?_⟩
    unfold splits at hi ⊢
    rw [heq,heq,hns]
    tauto
  obtain ⟨f,hf',hxf⟩ := feasible_hit hf hsep
  have hneq : f ≠ e := by
    rintro rfl
    unfold crosses splits at hx hw hxf
    rw [heq,heq] at hxf
    tauto
  have hfr : f ∈ R := by
    rcases mem_union.mp hf' with h|h
    · unfold crosses splits at hxf
      rw [heq,heq,hs f h,hc f h] at hxf
      exact False.elim (hxf Iff.rfl)
    · exact h
  have hfU : G.crosses U f := by
    intro h
    unfold crosses splits at hxf
    rw [heq,heq,ht f (mem_erase.mpr ⟨hneq,hfr⟩),h] at hxf
    exact hxf Iff.rfl
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨hfr,hfU⟩,_,mem_filter.mpr ⟨he,hx⟩,hneq⟩

variable [Fintype V]
theorem part_cut {U : Finset V} (hs : G.closed S U) (v : V) :
    G.part S v ⊆ U ↔ v ∈ U := by
  exact ⟨fun h => h (G.self_part S v),fun hv _ hw => ((mem_part.mp hw).stays _ hs).mp hv⟩

def touched (G : Network V E D) (S R : Finset E) :=
  (R.image (fun e => G.part S (G.left e))) ∪ (R.image fun e => G.part S (G.right e))

theorem touched_rank (hR : G.essential S R) (hr : R.Nonempty) :
    R.card + 1 ≤ (G.touched S R).card := by
  have ends (e) (he : e ∈ R) :
      G.part S (G.left e) ∈ G.touched S R ∧ G.part S (G.right e) ∈ G.touched S R :=
    ⟨mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)⟩
  obtain ⟨a,ha⟩ := hr
  apply rank_bound _ _ R _ ⟨_,(ends a ha).1⟩ ends
  intro e he
  obtain ⟨U,_,hs,hc,ht⟩ := hR e he
  refine ⟨fun W => W ⊆ U,?_,?_⟩
  · simp only [part_cut hs]
    exact hc
  · intro f hf hn
    simp only [part_cut hs]
    exact ht f (mem_erase.mpr ⟨hn,hf⟩)
end Network
end ForestBCR
