import ForestBCR.PolyCoupleTable

/-! # Support and exact common-denominator conversion -/
namespace ForestBCR.Poly.Couple
open Finset Ray
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] {d : Matching I U} {t : Matrix} {x y : U}

structure Describes (d : Matching I U) (t : Matrix) where
  name : U → ℕ
  unique : ∀ x y, 0 < d.mass x → 0 < d.mass y → name x = name y → x = y
  index : ∀ i, i ∈ nodes t ↔ ∃ x, 0 < d.mass x ∧ name x = i
  terminal : ∀ x, 0 < d.mass x → ((row t (name x)).1.1 ↔ d.terminal x)
  label : ∀ x y, 0 < d.mass x → 0 < d.mass y →
    ((row t (name x)).1.2 = (row t (name y)).1.2 ↔ d.label x = d.label y)
  mass : ∀ x, 0 < d.mass x → ((row t (name x)).2.1.1 : ℝ) = d.mass x
  age : ∀ x, 0 < d.mass x → ¬ d.terminal x → ((row t (name x)).2.1.2 : ℝ) = height d x
  amount : ∀ x y, 0 < d.mass x → 0 < d.mass y → (pay t (name x,name y) : ℝ) = flow d x y

theorem endpoints (h : 0 < flow d x y) :
    0 < d.mass x ∧ 0 < d.mass y ∧ ¬ d.terminal y := by
  have ht := (d.support _ _ (pos_of_mul_pos_right h (d.amount x))).1
  refine ⟨pos_of_mul_pos_left h (d.nn _ _),?_,ht⟩
  rw [← d.balance _ ht]
  exact h.trans_le (single_le_sum (fun z _ => mul_nonneg (d.amount z) (d.nn _ _)) (mem_univ x))

theorem inverse_list {α β : Type} {P : α → Prop} {g : α → β} {l : List β}
    (hi : ∀ x y, P x → P y → g x = g y → x = y)
    (hm : ∀ i, i ∈ l ↔ ∃ x, P x ∧ g x = i) :
    ∃ k : List α, k.map g = l ∧ ∀ x, x ∈ k ↔ P x := by
  choose f hf using fun i : {z // z ∈ l} => (hm _).mp i.property
  refine ⟨l.attach.map f,?_,?_⟩
  · rw [List.map_map,show g ∘ f = Subtype.val from funext fun i => (hf i).2]
    simp
  intro x
  rw [List.mem_map]
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨i,_,rfl⟩
    exact (hf i).1
  let i : {z // z ∈ l} := ⟨g x,(hm _).mpr ⟨x,h,rfl⟩⟩
  exact ⟨i,List.mem_attach _ _,hi _ _ (hf i).1 h (hf i).2⟩

namespace Describes
variable (h : Describes d t)

def pair (z : U × U) := (h.name z.1,h.name z.2)

theorem member (hx : 0 < d.mass x) : h.name x ∈ nodes t := (h.index _).mpr ⟨x,hx,rfl⟩

theorem terminal_iff (i : ℕ) :
    i ∈ terminals t ↔ ∃ x, (d.terminal x ∧ 0 < d.mass x) ∧ h.name x = i := by
  rw [terminals,List.mem_filter,h.index]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,ht⟩
    exact ⟨_,⟨(h.terminal _ hx).mp ht,hx⟩,rfl⟩
  rintro ⟨x,⟨ht,hx⟩,rfl⟩
  exact ⟨⟨_,hx,rfl⟩,(h.terminal _ hx).mpr ht⟩

theorem pairs_iff (e : ℕ × ℕ) : e ∈ pairs t ↔ ∃ z, 0 < flow d z.1 z.2 ∧ h.pair z = e := by
  obtain ⟨i,j⟩ := e
  rw [pairs,List.mem_insertionSort,List.mem_filter,show (i,j) ∈ (nodes t).product (nodes t) ↔ i ∈ nodes t ∧ j ∈ nodes t from List.mem_product,h.index,h.index,
    decide_eq_true_eq,← Rat.cast_pos (K:=ℝ)]
  constructor
  · rintro ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,hp⟩
    rw [h.amount _ _ hx hy] at hp
    exact ⟨(x,y),hp,rfl⟩
  rintro ⟨⟨x,y⟩,hp,hp'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
  obtain ⟨hx,hy,_⟩ := endpoints hp
  exact ⟨⟨⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩,(h.amount _ _ hx hy).symm ▸ hp⟩

theorem pair_unique (p q : U × U) (hp : 0 < flow d p.1 p.2) (hq : 0 < flow d q.1 q.2)
    (he : h.pair p = h.pair q) : p = q :=
  Prod.ext (h.unique _ _ (endpoints hp).1 (endpoints hq).1 (congrArg Prod.fst he))
    (h.unique _ _ (endpoints hp).2.1 (endpoints hq).2.1 (congrArg Prod.snd he))

def coding : Coding d where
  name := h.name
  unique := h.unique
  rivals y := if 0 < d.mass y then rivals t (h.name y) else
    ((univ.filter fun u => 0 < d.mass u ∧ d.label u = d.label y).toList.map h.name)
  rivalry x y hx := by
    split
    next hy =>
      simp only [rivals,List.mem_filter,h.member hx,true_and,decide_eq_true_eq,h.label _ _ hx hy]
    simp only [List.mem_map,mem_toList,mem_filter,mem_univ,true_and]
    exact ⟨by rintro ⟨u,⟨hu,he⟩,h'⟩;rwa [h.unique _ _ hu hx h'] at he,
      fun he => ⟨x,⟨hx,he⟩,rfl⟩⟩
  unit := 1/(scale t:ℝ)
  pos := one_div_pos.mpr (Nat.cast_pos.mpr (denom_pos _))
  seed x := if 0 < d.mass x then integral (scale t) (row t (h.name x)).2.1.1 else 0
  seed_mass x := by
    split
    next hx =>
      refine (integral_eq (c:=amounts t) ?_ ?_).trans (h.mass _ hx)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,h.member hx,rfl⟩)
      exact Rat.cast_nonneg (K:=ℝ) |>.mp ((h.mass _ hx).trans_ge (d.amount _))
    next hx => simp [(le_antisymm (not_lt.mp hx) (d.amount x))]
  quota x y := if 0 < flow d x y then integral (scale t) (pay t (h.name x,h.name y)) else 0
  amount x y := by
    split
    next hp =>
      obtain ⟨hx,hy,_⟩ := endpoints hp
      refine (integral_eq (c:=amounts t) ?_ ?_).trans (h.amount _ _ hx hy)
      · exact List.mem_append_right _ (List.mem_map.mpr
          ⟨_,(h.pairs_iff _).mpr ⟨(x,y),hp,rfl⟩,rfl⟩)
      exact Rat.cast_nonneg (K:=ℝ) |>.mp ((h.amount _ _ hx hy).trans_ge hp.le)
    next hp =>
      have he := le_antisymm (not_lt.mp hp) (show 0 ≤ flow d x y from mul_nonneg (d.amount _) (d.nn _ _))
      simp [he]

end Describes
end
end ForestBCR.Poly.Couple
