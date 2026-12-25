import ForestBCR.PolyBundle

/-! # A single rational threshold for all walks of one physical group -/
namespace ForestBCR.Poly.Bundle
open Finset Network Pruning Segments
open Couple (Nodes)
open scoped Classical
noncomputable section

def agrees (u : List Scan.Anchor) (t : ℝ) (z : ℚ) :=
  ∀ y ∈ u, z ≤ y.2.2 ↔ t ≤ y.2.2

theorem round (w : Directory) (l : Nodes) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ z ∈ 1::ticks w l, ∀ i ∈ l, agrees (entry w i).2.2.2 t z := by
  let T := (1::ticks w l).toFinset.filter fun (q : ℚ) => t ≤ (q:ℝ)
  have h₁ : 1 ∈ T := mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..),by simpa using ht'⟩
  let z := T.min' ⟨1,h₁⟩
  have hz : z ∈ T := min'_mem _ _
  refine ⟨z,List.mem_toFinset.mp (mem_filter.mp hz).1,fun i hi y hy => ⟨?_,?_⟩⟩
  · exact fun h => (mem_filter.mp hz).2.trans (Rat.cast_le.mpr h)
  intro h
  rcases le_total 1 y.2.2 with he|he
  · exact (min'_le _ _ h₁).trans he
  apply min'_le
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ ?_),h⟩
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Rat.cast_pos (K:=ℝ) |>.mp (ht.trans_le h)),decide_eq_true he⟩⟩

theorem ticks_valid (w : Directory) (l : Nodes) {q : ℚ} (hq : q ∈ 1::ticks w l) :
    0 < (q:ℝ) ∧ (q:ℝ) ≤ 1 := by
  rcases List.mem_cons.mp hq with rfl|h
  · simp
  have p := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨Rat.cast_pos.mpr p.1,by exact_mod_cast p.2⟩

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  (w : Directory) (l : Nodes)
local notation "a" => request G c p

theorem in_union (e : Fin m) (q : ℚ) :
    e ∈ edges m (unionAt a w l q) ↔ ∃ i ∈ l, e ∈ edges m (purchase a (entry w i) q) := by
  have he : (a).1.2.length = m := by simp [request,config]
  simp only [unionAt,edges,he,List.map_range_eq_ofFn,List.getD_ofFn,mem_filter,mem_univ,
    true_and,List.any_eq_true]

theorem cheapest_spec :
    (∃ q ∈ 1::ticks w l, cheapest a w l = unionAt a w l q) ∧
    ∀ q ∈ 1::ticks w l, price (realWeights c) (edges m (cheapest a w l)) ≤
      price (realWeights c) (edges m (unionAt a w l q)) := by
  have h := champion_spec (List.ofFn c) (unionAt a w l 1) ((ticks w l).map (unionAt a w l))
  rw [← List.map_cons] at h
  refine ⟨?_,fun q hq => ?_⟩
  · obtain ⟨q,hq,he⟩ := List.mem_map.mp h.1
    exact ⟨q,hq,he.symm⟩
  have hh := Rat.cast_le (K:=ℝ) |>.mpr (h.2 _ (List.mem_map.mpr ⟨_,hq,rfl⟩))
  rw [score_price,score_price] at hh
  exact hh

end
end ForestBCR.Poly.Bundle
