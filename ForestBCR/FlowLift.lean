import ForestBCR.Routing

/-! # Turning a simple-matrix circulation into an arc-indexed circulation

To distinguish parallel arcs, insert a new vertex for each arc. We recover
both conservation and complementary slackness on the original arc labels.
-/
namespace ForestBCR.Flow
open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [Fintype V] [Fintype A]

structure Certified (a b : A → V) (x : A → ℕ) (c : A → ℤ)
    (f : A → ℕ) (π : V → ℤ) : Prop where
  cap : ∀ i, f i ≤ x i
  balance : ∀ v, (∑ i, if a i = v then (f i:ℤ) else 0) =
      ∑ i, if b i = v then (f i:ℤ) else 0
  unused : ∀ i, f i < x i → π (b i) ≤ π (a i) + c i
  used : ∀ i, 0 < f i → π (a i) + c i ≤ π (b i)

def cap (a b : A → V) (x : A → ℕ) : V ⊕ A → V ⊕ A → ℕ
  | .inl v, .inr i => if a i = v then x i else 0
  | .inr i, .inl v => if b i = v then x i else 0
  | _, _ => 0

def fee (c : A → ℤ) : V ⊕ A → V ⊕ A → ℤ
  | .inl _, .inr i => c i
  | _, _ => 0

theorem recover (a b : A → V) (x : A → ℕ) (c : A → ℤ)
    (z : V ⊕ A → V ⊕ A → ℕ) (π : V ⊕ A → ℤ)
    (hx : ∀ u v, z u v ≤ cap a b x u v)
    (hb : ∀ u, (∑ v, (z u v:ℤ)) = ∑ v, (z v u:ℤ))
    (hf : ∀ u v, z u v < cap a b x u v → 0 ≤ fee c u v + π u - π v)
    (hr : ∀ u v, 0 < z u v → fee c u v + π u - π v ≤ 0) :
    Certified a b x c (fun i => z (.inl (a i)) (.inr i)) (fun v => π (.inl v)) := by
  let f (i) := z (.inl (a i)) (.inr i)
  let g (i) := z (.inr i) (.inl (b i))
  have ll (v w : V) : z (.inl v) (.inl w) = 0 := Nat.eq_zero_of_le_zero (hx _ _)
  have rr (i j : A) : z (.inr i) (.inr j) = 0 := Nat.eq_zero_of_le_zero (hx _ _)
  have lr (v i) : z (.inl v) (.inr i) = if a i = v then f i else 0 := by
    by_cases h : a i = v
    · subst v; simp [f]
    · rw [ite_eq_right h]; exact Nat.eq_zero_of_le_zero (by simpa [cap,h] using hx (.inl v) (.inr i))
  have rl (i v) : z (.inr i) (.inl v) = if b i = v then g i else 0 := by
    by_cases h : b i = v
    · subst v; simp [g]
    · rw [ite_eq_right h]; exact Nat.eq_zero_of_le_zero (by simpa [cap,h] using hx (.inr i) (.inl v))
  have he (i) : g i = f i := by
    simpa [Fintype.sum_sum_type,rr,lr,rl] using hb (.inr i)
  refine ⟨fun i => by simpa [cap] using hx (.inl (a i)) (.inr i),?_,?_,?_⟩
  · intro v
    have h := hb (.inl v)
    simp only [Fintype.sum_sum_type,ll,lr,rl,he,apply_ite Nat.cast,Int.natCast_zero,
      sum_const_zero,zero_add] at h
    exact h
  · intro i hi
    change f i < x i at hi
    have h := hf (.inl (a i)) (.inr i) (by simpa [cap] using hi)
    have h' := hf (.inr i) (.inl (b i)) (by simpa [cap,g] using (he i).trans_lt hi)
    simp only [fee] at h h'
    omega
  · intro i hi
    have h := hr (.inl (a i)) (.inr i) hi
    have h' := hr (.inr i) (.inl (b i)) (lt_of_lt_of_eq hi (he i).symm)
    simp only [fee] at h h'
    omega

end
end ForestBCR.Flow
