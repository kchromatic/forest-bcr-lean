import ForestBCR.PolyLedgerRead

/-! # Exact paid masses from conditional transfers in the two finite lists -/
namespace ForestBCR.Poly.Ledger
open Finset Network Pruning Run Sheet.Children
open scoped Classical
noncomputable section

variable {n m d : ℕ} {I J T C : Type} [LinearOrder (Fin d)]
  [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype T] [Fintype C]
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {l : Window.Lists H.G H.root H.x}
  {y : Family.Supplements H} {L : List (Phase (Fin n) (Fin m))}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {v : Ray.Tokens J T}
  {s : H.Sheet k L C} {w : s.Rays v} {b : Sheet.Children w I} {M : b.Marks}
  {a : s.Owners l y} {x θ : ℝ} {D : Data} {c : Fin m → ℚ}

abbrev O (n d m : ℕ) := Run.Owners (Fin n) (Fin d) (Fin m)
abbrev Positive (l : Window.Lists H.G H.root H.x) (y : Family.Supplements H) :=
  {o : O n d m // 0 < Owners.mass l y o}

def agrees (u : Source) (r : T ≃ Fin D.2.length) (weight : ℝ) (rate : T → ℝ) :=
  (u.2.1.1:ℝ) = weight ∧ u.2.2.length = D.2.length ∧
  ∀ t, (u.2.2.getD (r t).val 0:ℝ) = rate t

structure Lists (b : Sheet.Children w I) (a : s.Owners l y) (x : ℝ) (D : Data) where
  own : Positive l y ≃ Fin D.1.length
  tag : T ≃ Fin D.2.length
  id : I ↪ ℕ
  owners : ∀ o : Positive l y,
    agrees (D:=D) (terminal D.1 (own o).val) tag (Owners.mass l y o.val)
      (b.transfer a x (.inl o.val))
  rays : ∀ t, agrees (D:=D) (terminal D.2 (tag t).val) tag (v.mass t)
    (b.transfer a x (.inr t))
  olab : ∀ o, (terminal D.1 (own o).val).1.2 = 0
  rlab : ∀ t, (terminal D.2 (tag t).val).1.2 = id (b.name t) + 1
  age : ∀ t, ((terminal D.2 (tag t).val).2.1.2:ℝ) = b.dur (b.name t)

omit [Fintype T] in
theorem subtotal_eq {U : Type} [Fintype U] (l : Bank) (r : U ≃ Fin l.length)
    (s : T ≃ Fin D.2.length) (f : U → ℝ) (g : U → T → ℝ)
    (h : ∀ j, agrees (D:=D) (terminal l (r j).val) s (f j) (g j)) (t : T) :
    (subtotal l (s t).val:ℝ) = ∑ j, f j * g j t := by
  rw [subtotal]
  conv_lhs => arg 1; arg 1; arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn,List.sum_ofFn,Rat.cast_sum,← Equiv.sum_comp r]
  refine sum_congr rfl fun j _ => ?_
  have he : l.get (r j) = terminal l (r j).val := by
    rw [terminal,List.getD_eq_getElem _ _ (r j).isLt];rfl
  simp only [Function.comp_apply,he,Rat.cast_mul,(h j).1,(h j).2.2]

namespace Lists
variable (h : Lists b a x D)
local notation "pay" => Sheet.Children.paid b a x

omit [Fintype I] in
theorem paid_eq (t : T) : (paid D (h.tag t).val : ℝ) = pay t := by
  rw [paid,Rat.cast_add,Sheet.Children.paid,Fintype.sum_sum_type]
  have ho := subtotal_eq (D:=D) D.1 h.own h.tag _ _ h.owners t
  have hr := subtotal_eq (D:=D) D.2 h.tag h.tag _ _ h.rays t
  refine congrArg₂ (· + ·) (ho.trans ?_) hr
  let f (o : O n d m) := Owners.mass l y o * b.transfer a x (.inl o) t
  change _ = ∑ o, f o
  rw [← Fintype.sum_subtype_add_sum_subtype (fun o => 0 < Owners.mass l y o) f]
  refine (add_zero _).symm.trans (congrArg (_ + ·) (Eq.symm ?_))
  exact sum_eq_zero fun o _ => mul_eq_zero_of_left
    (le_antisymm (not_lt.mp o.property) (Owners.nn _ _ _)) _

end Lists
end
end ForestBCR.Poly.Ledger
