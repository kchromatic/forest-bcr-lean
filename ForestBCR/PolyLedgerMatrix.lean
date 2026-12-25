import ForestBCR.PolyLedgerIndex

/-! # The finite table realizes the offset matching, including zero atoms -/
namespace ForestBCR.Poly.Ledger.Lists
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
variable (h : Lists b a x D) (z : EndsAt M (realWeights c) x θ)
local notation "μ" => Sheet.Children.grams b a x
local notation "R" => Couple.row (matrix D)

omit [Fintype I] in
theorem out (u : Atoms n d m T) (hu : 0 < μ u) :
    ((R) (h.name u)).2.2.length = D.2.length ∧ ∀ t,
      (((R) (h.name u)).2.2.getD (h.tag t).val 0:ℝ) = μ u * b.transfer a x (forget u) t := by
  have aux (q : Source) (f : T → ℝ) (hw : q.2.2.length = D.2.length)
      (hf : ∀ t, (q.2.2.getD (h.tag t).val 0:ℝ) = f t)
      (k : ℚ) (e : Bool) (hh : (k:ℝ) = μ u) :
      (atom q e k).2.2.length = D.2.length ∧ ∀ t,
      ((atom q e k).2.2.getD (h.tag t).val 0:ℝ) = μ u * f t := by
    refine ⟨by simp [atom,hw],fun t => ?_⟩
    change (((q.2.2.map (k * ·)).getD (h.tag t).val 0):ℝ) = _
    have h' := List.getD_map q.2.2 0 (n:=(h.tag t).val) (k * ·)
    simp only [mul_zero] at h'
    rw [h',Rat.cast_mul,hh,hf]
  have hm := h.mass u hu
  rcases u with o|⟨t,e⟩
  · have ho : 0 < Owners.mass l y o := hu
    rw [name,dite_eq_left ho,owner_row] at hm ⊢
    exact aux _ _ (h.owners ⟨o,ho⟩).2.1 (h.owners ⟨o,ho⟩).2.2 _ _ hm
  rw [name,ray_row] at hm ⊢
  exact aux _ _ (h.rays t).2.1 (h.rays t).2.2 _ _ hm

omit [Fintype I] in
theorem amount (u u' : Atoms n d m T) (hu : 0 < μ u) (hv : 0 < μ u') :
    (Couple.pay (matrix D) (h.name u,h.name u'):ℝ) = μ u * b.take a x u u' := by
  rcases u' with o|⟨t,_|_⟩
  · change (((R) (h.name u)).2.2.getD (h.name (.inl o)) 0:ℝ) = μ u * 0
    rw [name,dite_eq_left (show 0 < Owners.mass l y o from hv),
      List.getD_eq_default _ _ (by rw [(h.out _ hu).1,site];omega),Rat.cast_zero,mul_zero]
  · exact (h.out _ hu).2 t
  change (((R) (h.name u)).2.2.getD (D.2.length+(h.tag t).val) 0:ℝ) = μ u * 0
  rw [List.getD_eq_default _ _ (by rw [(h.out _ hu).1];omega),Rat.cast_zero,mul_zero]

def matching : Couple.Describes (Sheet.Children.matching a z) (matrix D) where
  name := h.name
  unique := h.unique
  index := h.index
  terminal := h.terminal_eq
  label u w hu hw := by
    rw [h.label_eq _ hu,h.label_eq _ hw]
    change _ ↔ b.key (forget u) = b.key (forget w)
    cases b.key (forget u) <;> cases b.key (forget w) <;> simp
  mass := h.mass
  age u hu hn := by
    rcases u with o|⟨t,q⟩
    · exact (hn trivial).elim
    rw [name,ray_row]
    exact h.age t
  amount := h.amount

theorem sufficient :
    (h.matching z).coding.Realizes (Couple.split (matrix D)) :=
  Couple.split_correct (h.matching z)

end
end ForestBCR.Poly.Ledger.Lists
