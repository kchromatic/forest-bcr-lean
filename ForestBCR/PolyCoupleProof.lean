import ForestBCR.PolyCoupleEval

/-!
# Invariants for the sparse coupling

Transfers are processed by nonincreasing child height. Each positive
transfer reaches a parent whose marginal is already complete. In a group
containing this parent, any occupant of the incoming child's label must
have been attached to this very parent. Indeed the successor is fixed by
the label, and the group has at most one member with that successor label.
Hence the capacity constraint still holds after restricting to groups
without an occupant. We track the single marginals and the parent-child
marginals explicitly.
-/
namespace ForestBCR.Poly.Couple
open Finset Ray
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] (d : Matching I U)

def flow (x y : U) := d.mass x * d.take x y
def height (x : U) := d.height (d.label x)
def part (A : Finset (U × U)) (x y : U) := if (x,y) ∈ A then flow d x y else 0
def due (A : Finset (U × U)) (y : U) :=
  if d.terminal y then d.mass y else ∑ x, part d A x y

structure Coding (d : Matching I U) where
  name : U → ℕ
  unique : ∀ x y, 0 < d.mass x → 0 < d.mass y → name x = name y → x = y
  rivals : U → Nodes
  rivalry : ∀ x y, 0 < d.mass x → (name x ∈ rivals y ↔ d.label x = d.label y)
  unit : ℝ
  pos : 0 < unit
  seed : U → ℕ
  seed_mass : ∀ y, unit * seed y = d.mass y
  quota : U → U → ℕ
  amount : ∀ x y, unit * quota x y = flow d x y

structure Step (d : Matching I U) (A : Finset (U × U)) (x y : U) : Prop where
  pos : 0 < flow d x y
  fresh : (x,y) ∉ A
  order : ∀ z ∈ A, height d y ≤ height d z.2
  done : ∀ z, 0 < flow d z x → (z,x) ∈ A

variable {d} {A : Finset (U × U)} {x y : U}
namespace Step
variable (h : Step d A x y)
include h

theorem take : 0 < d.take x y := pos_of_mul_pos_right h.pos (d.amount x)
theorem parent : 0 < d.mass x := pos_of_mul_pos_left h.pos (d.nn _ _)
theorem grows : height d y < height d x := (d.support _ _ h.take).2.2
theorem child : 0 < d.mass y := by
  rw [← d.balance _ (d.support _ _ h.take).1]
  exact h.pos.trans_le (single_le_sum (fun z _ => mul_nonneg (d.amount z) (d.nn _ _)) (mem_univ x))

theorem complete : due d A x = d.mass x := by
  unfold due
  split
  · rfl
  next ht =>
    rw [← d.balance _ ht]
    exact sum_congr rfl fun z _ => by
      rcases (show 0 ≤ flow d z x from mul_nonneg (d.amount z) (d.nn _ _)).eq_or_lt with he|he
      · change part d A z x = flow d z x
        simp [part,← he]
      exact ite_eq_left (h.done z he)

theorem part_move (v u : U) :
    part d (insert (x,y) A) v u = part d A v u +
      (if (v,u) = (x,y) then 1 else 0) * flow d x y := by
  by_cases he : (v,u) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [part,h.fresh]
  simp only [part,mem_insert,he,false_or,ite_false,zero_mul,add_zero]

theorem due_move (u : U) :
    due d (insert (x,y) A) u = due d A u +
      (if u = y then 1 else 0) * flow d x y := by
  by_cases hy : u = y
  · subst u
    simp [due,(d.support _ _ h.take).1,h.part_move,sum_add_distrib,ite_mul]
  simp [due,h.part_move,hy]
end Step

namespace Coding
variable (a : Coding d)

def rule (x y : U) : Rule := ((a.name x,a.name y),a.rivals y)
def step (z : U × U) : Edge := (a.rule z.1 z.2,a.quota z.1 z.2)
def members (s : Nodes) := univ.filter fun u => 0 < d.mass u ∧ a.name u ∈ s
def has (u : U) (s : Nodes) : ℝ := if u ∈ a.members s then 1 else 0
def both (v u : U) (s : Nodes) : ℝ := if v ∈ a.members s ∧ u ∈ a.members s then 1 else 0

@[simp] theorem mem {u : U} {s : Nodes} :
    u ∈ a.members s ↔ 0 < d.mass u ∧ a.name u ∈ s := by simp [members]

theorem cons {u : U} (hu : 0 < d.mass u) (s : Nodes) :
    a.members (a.name u::s) = insert u (a.members s) := by
  ext z
  rw [mem_insert,a.mem,a.mem,List.mem_cons]
  exact ⟨fun ⟨h,h'⟩ => h'.imp (a.unique _ _ h hu) (fun he => ⟨h,he⟩),
    fun h => h.elim (fun he => by subst z; exact ⟨hu,Or.inl rfl⟩) (fun he => ⟨he.1,Or.inr he.2⟩)⟩

structure Good (a : Coding d) (A : Finset (U × U)) (s : Nodes) : Prop where
  valid : d.Valid (a.members s)
  live : ∀ j ∈ s, ∃ u, 0 < d.mass u ∧ a.name u = j
  known : ∀ u ∈ a.members s, ¬ d.terminal u → ∃ v, (v,u) ∈ A

structure Sound (a : Coding d) (A : Finset (U × U)) (l : Groups) : Prop where
  pos : ∀ g ∈ l, 0 < g.2
  good : ∀ g ∈ l, a.Good A g.1
  one : ∀ u, a.unit * eval l (a.has u) = due d A u
  pair : ∀ v u, 0 < d.take v u → a.unit * eval l (a.both v u) = part d A v u

variable {a} {s : Nodes} (h : Step d A x y) (hs : a.Good A s)
include h hs

theorem allowed_iff :
    allowed (a.rule x y) s ↔ x ∈ a.members s ∧ ∀ u ∈ a.members s, d.label u ≠ d.label y := by
  simp only [allowed,rule,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj,hj'⟩,hn⟩
    refine ⟨a.mem.mpr ⟨h.parent,(of_decide_eq_true hj').symm ▸ hj⟩,fun u hu he => hn ?_⟩
    obtain ⟨hv,hw⟩ := a.mem.mp hu
    exact ⟨_,hw,_,(a.rivalry _ _ hv).mpr he,rfl⟩
  rintro ⟨hx,hh⟩
  refine ⟨⟨_,(a.mem.mp hx).2,by simp⟩,?_⟩
  rintro ⟨j,hj,b,hb,rfl⟩
  obtain ⟨u,hu,rfl⟩ := hs.live _ hj
  exact hh _ (a.mem.mpr ⟨hu,hj⟩) ((a.rivalry _ _ hu).mp hb)

omit h in
theorem retained : a.Good (insert (x,y) A) s :=
  ⟨hs.valid,hs.live,fun _ hu ht => (hs.known _ hu ht).imp fun _ h => mem_insert_of_mem h⟩

theorem extend (he : allowed (a.rule x y) s) :
    a.Good (insert (x,y) A) (a.name y::s) := by
  obtain ⟨hx,hf⟩ := (allowed_iff h hs).mp he
  refine ⟨?_,?_,?_⟩
  · rw [a.cons h.child]
    let B := (a.members s).image d.label
    have hn : d.label y ∉ B := fun h => by
      obtain ⟨z,hz,hz'⟩ := mem_image.mp h
      exact hf _ hz hz'
    have hp : 0 < d.rate (d.label y) (a.members s) y := by
      rw [Matching.rate,ite_eq_left rfl]
      exact h.take.trans_le (single_le_sum (fun z _ => d.nn z y) hx)
    exact (d.added hs.valid (fun u hu => Or.inr (mem_image_of_mem _ hu)) hn hp).1
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨y,h.child,rfl⟩
    exact hs.live j hj
  intro u hu ht
  rw [a.cons h.child,mem_insert] at hu
  rcases hu with rfl|hu
  · exact ⟨x,mem_insert_self ..⟩
  exact (retained hs).known _ hu ht

end Coding
end
end ForestBCR.Poly.Couple
