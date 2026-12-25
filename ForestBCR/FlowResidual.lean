import ForestBCR.FlowPeel

/-! # Subtracting a path preserves feasibility -/
namespace ForestBCR.Flow
open Finset Routing ForestBCR.Poly
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [Fintype I] {a b : E → V} {s : I → V}
    {r v : V} {P : Finset E} {π : V → ℤ} {f : E → ℕ} {d : I → ℕ}

omit [Fintype E] in
lemma through (h : Route a b r v P) (u : V) (hu : u ≠ r) (z : ℤ) :
    (∑ e ∈ P, if a e = u then z else 0) - (∑ e ∈ P, if b e = u then z else 0) =
      if v = u then z else 0 := by
  induction h with
  | stop => simp [Ne.symm hu]
  | @cons e p h hn hf ih =>
    have he : e ∉ p := fun hp => hf e hp rfl
    rw [sum_insert he,sum_insert he]
    omega

def less {T : Type} (f : T → ℕ) (Q : Finset T) (z : ℕ) := fun i => f i - if i ∈ Q then z else 0

lemma less_sum {T : Type} [Fintype T] {g : T → ℕ} {Q : Finset T} {z : ℕ}
    (h : ∀ i ∈ Q, z ≤ g i) (p : T → V) (u : V) :
    (∑ i, if p i = u then (less g Q z i:ℤ) else 0) =
      (∑ i, if p i = u then (g i:ℤ) else 0) - ∑ i ∈ Q, if p i = u then (z:ℤ) else 0 := by
  have he : (∑ i ∈ Q, if p i = u then (z:ℤ) else 0) = ∑ i, if i ∈ Q then (if p i = u then (z:ℤ) else 0) else 0 := by rw [← sum_filter (p:=fun i => i ∈ Q),filter_mem_eq_inter,univ_inter]
  rw [he]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Q
  · by_cases hj : p i = u <;> simp [less,hi,hj,Nat.cast_sub (h i hi)]
  · simp [less,hi]

theorem Supply.subtract (h : Supply a b r s f d π) {j : I} (hp : Route a b r (s j) P)
    {z : ℕ} (ht : z ≤ d j) (hf : ∀ e ∈ P, z ≤ f e) :
    Supply a b r s (less f P z) (less d {j} z) π := by
  refine ⟨fun e he => h.inc e (he.trans_le (Nat.sub_le ..)),fun u hu => ?_⟩
  have hd : ∀ i ∈ ({j} : Finset I), z ≤ d i := by simpa
  rw [less_sum hf,less_sum hf,less_sum hd,sum_singleton,h.eqn u hu]
  have := through hp u hu z
  omega

def count {T : Type} [Fintype T] (f : T → ℕ) := (univ.filter fun i => 0 < f i).card

lemma count_le {T : Type} [Fintype T] (g : T → ℕ) (Q : Finset T) (z : ℕ) :
    count (less g Q z) ≤ count g :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2.trans_le (Nat.sub_le ..)⟩

lemma count_lt {T : Type} [Fintype T] {g : T → ℕ} {Q : Finset T} {z : ℕ}
    (hz : 0 < z) {i : T} (hi : i ∈ Q) (he : z = g i) : count (less g Q z) < count g := by
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ j,(mem_filter.mp hj).2.trans_le (Nat.sub_le ..)⟩,?_⟩
  intro ht
  have := (mem_filter.mp (ht (mem_filter.mpr ⟨mem_univ i,he ▸ hz⟩))).2
  simp [less,hi,he] at this

lemma min_facts (l : List ℕ) (a : ℕ) :
    let m := l.foldl min a
    m ≤ a ∧ (∀ b ∈ l, m ≤ b) ∧ (m = a ∨ m ∈ l) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨ht,hg,he⟩ := ih (min a b)
    refine ⟨ht.trans (min_le_left ..),?_,?_⟩
    · simp only [List.mem_cons]
      rintro x (rfl|hx)
      · exact ht.trans (min_le_right ..)
      exact hg _ hx
    · rw [List.foldl_cons,List.mem_cons] at *
      rcases he with he|he
      · rcases min_choice a b with h|h
        · exact .inl (he.trans h)
        exact .inr (.inl (he.trans h))
      exact .inr (.inr he)

end
end ForestBCR.Flow
