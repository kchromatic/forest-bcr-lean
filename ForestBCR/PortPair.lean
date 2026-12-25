import ForestBCR.PortEnds

/-!
# Pairing the two path lists

A pair has weight u(A)w(B)/m. This realizes both path marginals even
at zero supply. Restricting the pairs to the chosen side of a port and
summing over the other side recovers precisely the owner traffic.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {r : R} {u : D × Bool}

namespace Owners
variable (l : Lists H.G H.root H.x) (h : Family.Supplements H)

def mass (o : Owners R D E) :=
  let p := Family.source l h o.1 o.2.2.1
  (p.u o.2.1 o.2.2.2.1 * p.w o.2.1 o.2.2.2.2) / Family.supply H o.1 o.2.2.1 o.2.1

lemma nn (o) : 0 ≤ mass l h o := by
  let p := Family.source l h o.1 o.2.2.1
  have hn : 0 ≤ Family.supply H o.1 o.2.2.1 o.2.1 :=
    (sum_nonneg fun A _ => p.hu.nn o.2.1 A).trans_eq (p.hu.amount _)
  exact div_nonneg (mul_nonneg (p.hu.nn ..) (p.hw.nn ..)) hn

lemma left (r j a A) :
    ∑ B, mass l h (r,j,a,A,B) = (Family.source l h r a).u j A := by
  let p := Family.source l h r a
  change ∑ B, p.u j A * p.w j B / Family.supply H r a j = p.u j A
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,p.hw.amount]
  by_cases hh : Family.supply H r a j = 0
  · have hh' : p.u j A = 0 := le_antisymm
      ((single_le_sum (fun B _ => p.hu.nn j B) (mem_univ A)).trans_eq
        ((p.hu.amount j).trans hh)) (p.hu.nn ..)
    simp [hh']
  rw [mul_assoc,mul_inv_cancel₀ hh,mul_one]

lemma right (r j a B) :
    ∑ A, mass l h (r,j,a,A,B) = (Family.source l h r a).w j B := by
  let p := Family.source l h r a
  change ∑ A, p.u j A * p.w j B / Family.supply H r a j = p.w j B
  simp only [div_eq_mul_inv,← sum_mul,p.hu.amount]
  by_cases hh : Family.supply H r a j = 0
  · have hh' : p.w j B = 0 := le_antisymm
      ((single_le_sum (fun A _ => p.hw.nn j A) (mem_univ B)).trans_eq
        ((p.hw.amount j).trans hh)) (p.hw.nn ..)
    simp [hh']
  rw [mul_comm _ (p.w j B),mul_assoc,mul_inv_cancel₀ hh,mul_one]

lemma pos {o : Owners R D E} (hp : 0 < mass l h o) :
    let p := Family.source l h o.1 o.2.2.1
    Route H.G.src H.G.dst (H.root o.1) (p.a o.2.1) o.2.2.2.1 ∧
    Route H.G.src H.G.dst (H.root o.1) (p.b o.2.1) o.2.2.2.2 := by
  let p := Family.source l h o.1 o.2.2.1
  refine ⟨p.hu.support _ _ ?_,p.hw.support _ _ ?_⟩ <;> intro he <;> unfold p at he <;> simp [mass,he] at hp

lemma left_sum (r j a A) :
    ∑ o : Owners R D E with (o.1 = r ∧ o.2.1 = j ∧ o.2.2.1 = a) ∧ o.2.2.2.1 = A,
      mass l h o = (Family.source l h r a).u j A := by
  rw [← left l h]
  simp only [sum_filter,Fintype.sum_prod_type,and_assoc,ite_and,
    ← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm];simp

lemma right_sum (r j a B) :
    ∑ o : Owners R D E with (o.1 = r ∧ o.2.1 = j ∧ o.2.2.1 = a) ∧ o.2.2.2.2 = B,
      mass l h o = (Family.source l h r a).w j B := by
  rw [← right l h]
  simp only [sum_filter,Fintype.sum_prod_type,and_assoc,ite_and,← ite_sum_zero,
    sum_ite_eq',mem_univ,ite_true]

lemma supply (r j) :
    ∑ o : Owners R D E with o.1 = r ∧ o.2.1 = j, mass l h o =
      increment (share H.x r) j + Record.extraMass (share H.x r) j := by
  simp only [sum_filter,Fintype.sum_prod_type,ite_and,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  rw [sum_eq_single j]
  · simp only [ite_true]
    simp_rw [left,fun y => (Family.source l h r y).hu.amount j]
    rw [Fintype.sum_option]
    rfl
  · intro j' _ hn; simp [hn]
  simp

end Owners


namespace Seats
variable (s : Seats l h r P u)

def accepts (o : Owners R D E) (e : E ⊕ E) :=
  o.1 = r ∧ o.2.2.1 = s.tag ∧ s.traffic (o.2.1, OPath o s.side) e ≠ 0

def room (e : E ⊕ E) (o : Owners R D E) :=
  if s.accepts o e then Owners.mass l h o else 0

lemma room_nn e o : 0 ≤ s.room e o := by
  unfold room;split;exact Owners.nn ..;exact le_rfl

lemma seated (e : E ⊕ E) (j : D) (A : AP E) :
    (∑ o with (o.2.1, OPath o s.side) = (j,A), s.room e o) = s.traffic (j,A) e := by
  by_cases he : s.traffic (j,A) e = 0
  · rw [he]
    refine sum_eq_zero fun o ho => ite_eq_right ?_
    exact fun h => h.2.2 (by rw [(mem_filter.mp ho).2,he])
  have ht := (s.supports _ _ he).2.2.2.2
  rw [ht]
  simp only [room,← sum_filter,filter_filter]
  have hf (o : Owners R D E) : (o.2.1, OPath o s.side) = (j,A) ∧ s.accepts o e ↔
      (o.1 = r ∧ o.2.1 = j ∧ o.2.2.1 = s.tag) ∧ OPath o s.side = A := by
    constructor
    · rintro ⟨hh,h₁,h₂,_⟩
      exact ⟨⟨h₁,(Prod.mk.inj hh).1,h₂⟩,(Prod.mk.inj hh).2⟩
    · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
      exact ⟨Prod.ext h₂ h₄,h₁,h₃,by rw [h₂,h₄];exact he⟩
  simp only [hf]
  simp only [seatPath,OPath]
  cases h' : s.side
  · exact Owners.right_sum ..
  exact Owners.left_sum ..

lemma total_room (e : E ⊕ E) :
    ∑ o, s.room e o = ∑ j, s.traffic j e := by
  rw [← sum_fiberwise univ (fun o => (o.2.1, OPath o s.side))]
  exact sum_congr rfl fun ⟨j,A⟩ _ => s.seated _ _ _

lemma exclusive {e e' : E ⊕ E} {o : Owners R D E}
    (h : s.accepts o e) (h' : s.accepts o e') : e = e' := by
  have ht := h.2.2
  have ht' := h'.2.2
  unfold traffic Router.flow at ht ht'
  split at ht
  next h₁ =>
    split at ht'
    next h₂ =>
      exact s.router.unique h₁.2 h₂.2
    contradiction
  contradiction

end Seats
end ForestBCR.Pruning.Run
end
