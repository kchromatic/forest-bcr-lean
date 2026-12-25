import ForestBCR.FlowRow
import ForestBCR.PolyInputPaths

/-! # Giving repeated paths their total mass -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly
open scoped Classical
noncomputable section

variable {n d m k : ℕ} {E : Type} [Fintype E] {l : Links} {a b : E → Fin n}
  {s : Fin d → Fin n} {r : Fin n} {idx : E ≃ Fin l.length} {f : E → ℕ} {h : Fin d → ℕ}
  {q : Fin k → Record}

def assigned (idx : E ≃ Fin l.length) (u : ℝ) (q : Fin k → Record)
    (j : Fin d) (P : Finset E) :=
  ∑ t with (q t).1.1 = j.val ∧ output idx (q t) = P, u*(q t).2

theorem Result.packing (hh : Result idx a b s r f h q) {u : ℝ} (hu : 0 < u) :
    Packing a b (fun e => u*f e) r s (fun j => u*h j) (assigned idx u q) := by
  refine ⟨fun j P => sum_nonneg (fun _ _ => by positivity),?_,?_,?_⟩
  · intro j P hn
    obtain ⟨t,ht,ht'⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨_,he,hp⟩ := mem_filter.mp ht
    obtain ⟨i,hi,hr⟩ := hh.valid t (Nat.pos_of_ne_zero (fun h => ht' (by simp [h])))
    rw [← hp,show j = i from Fin.ext (he.symm.trans hi)]
    exact hr
  · intro j
    rw [← hh.paid j]
    simp only [assigned,sum_filter,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : (q t).1.1 = j.val <;> simp [h]
  · intro e
    have hh' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (hh.used e)) hu.le
    refine le_trans ?_ hh'
    simp only [assigned,sum_filter,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,mul_sum]
    have slide (p : Prop) [Decidable p] (f : Fin k → ℝ) :
        (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by split <;> simp_all
    simp_rw [slide]
    simp_rw [sum_comm (s:=(univ : Finset (Finset E))) (t:=(univ : Finset (Fin k)))]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : 0 < (q t).2
    · obtain ⟨i,hi,_⟩ := hh.valid t ht
      rw [sum_eq_single i]
      · simp only [hi,true_and]
        rw [sum_eq_single (output idx (q t))]
        · simp
        · intro P _ hp
          simp [Ne.symm hp]
        simp
      · intro j _ hj
        simp [hi,Fin.val_inj,Ne.symm hj]
      simp
    · simp [Nat.eq_zero_of_not_pos ht]

theorem owner_cuts {V D : Type} [Fintype V] [Fintype D] [LinearOrder D] {G : Network V E D} {s : D → V}
    {p : Point E D V} (hp : G.Valid id p) (r : V)
    (hs : ∀ i, s i = G.first i ∨ s i = G.second i) :
    Simultaneous G.src G.dst (arcs p r) r s (increment (share p r)) := by
  intro U hr
  rw [← sum_filter]
  have h0 : 0 ≤ Pruning.outgoing G.src G.dst (arcs p r) U :=
    sum_nonneg fun e _ => mul_nonneg (by unfold Pruning.leaves; split <;> simp) (hp.arc_nn r e)
  rw [arcs_out] at h0 ⊢
  nth_rw 1 [← sub_zero (G.outgoing _ _ U)]
  refine (disjoint_owners _).bound _ h0 (fun i _ =>
    le_min (hp.p i r) (peak_nonneg _ _)) ?_ (fun _ _ => min_le_left ..)
  intro j hj
  have hh := (mem_filter.mp hj).2
  apply hp.cut r j U hr
  rcases hs j with he|he
  · exact Or.inl (he ▸ hh)
  · exact Or.inr (he ▸ hh)

end
end ForestBCR.Flow
