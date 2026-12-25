import ForestBCR.PolyRayTags

/-! # Exact aggregation of repeated paths in a single-label flow -/
namespace ForestBCR.Poly.RayIndex
open Network Finset Pruning Flow
open scoped Classical
noncomputable section

section
variable {E : Type} [Fintype E] {l : Links} (idx : E ≃ Fin l.length)

def pack (P : Finset E) : Mask :=
  List.ofFn fun i => decide (idx.symm i ∈ P)

theorem picked_pack (P : Finset E) : picked idx (pack idx P) = P := by
  ext i
  simp only [picked,pack,mem_filter,mem_univ,true_and,List.getD_ofFn,
    decide_eq_true_eq,Equiv.symm_apply_apply]

theorem pack_picked (w : Mask) : pack idx (picked idx w) = canonical l.length w := by
  simp only [pack,picked,mem_filter,mem_univ,true_and,Equiv.apply_symm_apply,
    canonical,List.map_range_eq_ofFn]
  simp

theorem canonical_eq (w : Mask) (P : Finset E) :
    canonical l.length w = pack idx P ↔ picked idx w = P := by
  rw [← pack_picked idx]
  exact ⟨fun h => by simpa only [picked_pack] using congrArg (picked idx) h,
    fun h => congrArg (pack idx) h⟩

end

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  (r : Fin n) (u : Fin d × Bool) (P : Window.AP (Fin m))

def named : PathKey := (key (r,u),pack (number G c p) P)

theorem in_pool (h : individual G c p r u P ≠ 0) :
    named G c p r u P ∈ pool (request G c p) (key (r,u)) := by
  obtain ⟨t,ht,_⟩ := seen G c p r u P h
  refine List.mem_map.mpr ⟨parcel (request G c p) r.val (stamp u) t.val,?_,?_⟩
  · exact List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩
  exact Prod.ext rfl ((canonical_eq (number G c p) _ _).mpr ht)

local instance (priority := 5000) klassArc {m : ℕ} : DecidableEq (Fin m ⊕ Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem mass_eq (hp : G.Valid id p.real) :
    (mass (request G c p) (named G c p r u P) : ℝ) = individual G c p r u P := by
  let a := request G c p
  let q := single a r u
  let e := number G c p
  rw [mass,parcels,List.map_map,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,
    individual,assigned,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  change (share a (named G c p r u P) (parcel a r.val (stamp u) t.val) : ℝ) =
    if (q t).1.1 = (0:Fin 1).val ∧ output e (q t) = P then denominator a r u * (q t).2 else 0
  have he : (parcel a r.val (stamp u) t.val).1 = (q t).1.2 := rfl
  have hw : (parcel a r.val (stamp u) t.val).2 = ((q t).2:ℚ)/denomination a r.val (stamp u) := rfl
  rw [share,he,hw,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  simp only [named,decide_eq_true_eq,canonical_eq,output,e,denominator]
  by_cases hv : 0 < (q t).2
  · obtain ⟨i,hi,_⟩ := (single_valid G c p r u hp).valid t hv
    have hz : (q t).1.1 = (0:Fin 1).val := hi.trans (congrArg Fin.val (Subsingleton.elim _ _))
    simp only [hz,true_and]
    split <;> ring
  simp [Nat.eq_zero_of_not_pos hv]

theorem pool_canonical {x : PathKey} (hx : x ∈ pool (request G c p) (key (r,u))) :
    x = named G c p r u (picked (number G c p) x.2) := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  simp only [named,pack_picked,canonical,List.map_range_eq_ofFn,List.getD_ofFn]

end
end ForestBCR.Poly.RayIndex
