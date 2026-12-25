import ForestBCR.FlowLift

/-! # Serving all requests with one minimum-cost circulation

Serve each request by a negative-cost arc from the root to its source.
All ordinary arcs have cost one. If a request is unsaturated the dual
potentials have a missing integer level between its endpoints. This cut
violates the simultaneous cut condition. Strict growth on the support of
the ordinary arcs will also ensure simple paths in the extraction step.
-/
namespace ForestBCR.Flow
open Finset Pruning Routing
open scoped Classical
noncomputable section
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {a b : E → V} {s : I → V} {r : V} {x : E → ℕ} {d : I → ℕ}
  {f : E ⊕ I → ℕ} {π : V → ℤ}

def From (a : E → V) (r : V) : E ⊕ I → V := Sum.elim a (fun _ => r)
def costs (V E I : Type) [Fintype V] : E ⊕ I → ℤ :=
  Sum.elim (fun _ => 1) (fun _ => -(Fintype.card V : ℤ)-1)

structure Supply (a b : E → V) (r : V) (s : I → V)
    (w : E → ℕ) (d : I → ℕ) (π : V → ℤ) : Prop where
  inc : ∀ e, 0 < w e → π (a e) < π (b e)
  eqn : ∀ v, v ≠ r →
    (∑ e, if a e = v then (w e:ℤ) else 0) = (∑ e, if b e = v then (w e:ℤ) else 0) +
      (∑ i, if s i = v then (d i:ℤ) else 0)

def Plans (a b : E → V) (r : V) (s : I → V) (x : E → ℕ) (d : I → ℕ)
    (f : E ⊕ I → ℕ) (π : V → ℤ) :=
  Certified (From a r) (Sum.elim b s) (Sum.elim x d) (costs V E I) f π

theorem Plans.supply (h : Plans a b r s x d f π) :
    Supply a b r s (fun e => f (.inl e)) (fun i => f (.inr i)) π := by
  refine ⟨fun e he => ?_,fun v hv => ?_⟩
  · have hh : π (a e) + 1 ≤ π (b e) := h.used (.inl e) he
    omega
  · simpa only [Fintype.sum_sum_type,From,Sum.elim_inl,Sum.elim_inr,Ne.symm hv,↓reduceIte,
      sum_const_zero,add_zero] using! h.balance v

omit [Fintype V] in
theorem Supply.cuts {w : E → ℕ} (h : Supply a b r s w d π) (S : Finset V) (hr : r ∉ S) :
    (∑ e, ((if a e ∈ S then (w e:ℤ) else 0) - (if b e ∈ S then (w e:ℤ) else 0))) =
      ∑ i, if s i ∈ S then (d i:ℤ) else 0 := by
  have hh := sum_congr (s₁:=S) rfl fun v hv => h.eqn v (by rintro rfl; contradiction)
  rw [sum_add_distrib,sum_comm, sum_comm (s:=S) (t:=univ) (f:=fun v e =>
    if b e = v then (w e:ℤ) else 0), sum_comm (s:=S) (t:=univ) (f:=fun v i =>
    if s i = v then (d i:ℤ) else 0)] at hh
  rw [sum_sub_distrib,sub_eq_iff_eq_add']
  simpa using hh

theorem Plans.saturates (h : Plans a b r s x d f π) {u : ℝ} (hu : 0 < u)
    (hc : Simultaneous a b (fun e => u*x e) r s (fun i => u*d i)) (j : I) :
    f (.inr j) = d j := by
  by_contra hn
  have huj : f (.inr j) < d j := lt_of_le_of_ne (h.cap (.inr j)) hn
  have hh : π (s j) ≤ π r + (-(Fintype.card V:ℤ)-1) := h.unused (.inr j) huj
  let T := (univ : Finset V).image π
  obtain ⟨n,hn,hn'⟩ : ∃ n ∈ range (Fintype.card V + 1), π (s j) + n ∉ T := by
    by_contra! hno
    have hl := card_le_card_of_injOn (fun n : ℕ => π (s j) + n) hno
      (by intro n _ m _ he;exact_mod_cast (add_left_cancel he))
    have ht : T.card ≤ Fintype.card V := card_image_le.trans (card_univ.le)
    rw [card_range] at hl
    omega
  let S := univ.filter fun v => π v ≤ π (s j) + n
  have hS (v) : v ∈ S ↔ π v ≤ π (s j) + n := by simp [S]
  have hr : r ∉ S := by rw [hS];have := mem_range.mp hn;omega
  have hout (e) (ha : a e ∈ S) (hb : b e ∉ S) : f (.inl e) = x e := by
    by_contra hne
    have hb' : π (b e) ≤ π (a e) + 1 := h.unused (.inl e) (lt_of_le_of_ne (h.cap _) hne)
    have hne' : π (a e) ≠ π (s j) + n := fun he => hn' (he ▸ mem_image_of_mem π (mem_univ _))
    rw [hS] at ha hb
    omega
  have hin (e) (ha : a e ∉ S) (hb : b e ∈ S) : f (.inl e) = 0 := by
    by_contra hne
    have := h.supply.inc e (Nat.pos_of_ne_zero hne)
    rw [hS] at ha hb
    omega
  have hf : outgoing a b (fun e => u*x e) S =
      u * (∑ i, if s i ∈ S then (f (.inr i):ℤ) else 0 : ℤ) := by
    rw [← h.supply.cuts S hr,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;>
      simp [leaves,ha,hb,hout,hin]
  have hstrict : (∑ i, if s i ∈ S then (f (.inr i):ℤ) else 0) <
      ∑ i, if s i ∈ S then (d i:ℤ) else 0 := by
    refine sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ j,?_⟩
    · split
      · exact_mod_cast (show f (.inr i) ≤ d i from h.cap _)
      · exact le_rfl
    · have hjs : s j ∈ S := (hS _).mpr (by omega)
      simp [hjs,huj]
  have hle := hc S hr
  rw [hf] at hle
  have contra := mul_lt_mul_of_pos_left (Int.cast_lt (R:=ℝ) |>.mpr hstrict) hu
  simp only [Int.cast_sum,mul_sum,apply_ite Int.cast,Int.cast_zero,mul_ite,mul_zero,
    Int.cast_natCast] at contra hle
  exact contra.not_ge hle

end
end ForestBCR.Flow
