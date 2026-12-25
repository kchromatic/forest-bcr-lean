import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Forest-BCR and its undirected projection

Finite edge and demand labels preserve parallel edges, repeated pairs and demand
representations. Both orientations of an edge are indexed by that same edge label.
A forest has a private cut for each edge (so loops and parallel cycles are excluded).
Connectivity is expressed both by closed cuts and by undirected reachability.
-/
noncomputable section
namespace ForestBCR
open Finset
open scoped Classical

structure Network (V E D : Type) where
  left : E → V
  right : E → V
  first : D → V
  second : D → V

/-- Root labels need not be distinct vertices, allowing contracted instances. -/
structure Point (E D R : Type) where
  fwd : R → E → ℝ
  rev : R → E → ℝ
  p : D → R → ℝ

variable {V E D R : Type}
def splits (U : Finset V) (x y : V) : Prop := ¬ (x ∈ U ↔ y ∈ U)

namespace Network
variable (G : Network V E D)
def crosses (U : Finset V) (e : E) := splits U (G.left e) (G.right e)
def separates (U : Finset V) := ∃ i, splits U (G.first i) (G.second i)
def closed (F : Finset E) (U : Finset V) := ∀ e ∈ F, G.left e ∈ U ↔ G.right e ∈ U
def feasible (F : Finset E) := ∀ U, G.closed F U → ¬G.separates U
def forest (F : Finset E) := ∀ e ∈ F, ∃ U, G.crosses U e ∧ G.closed (F.erase e) U

def meet (U : Finset V) (i : D) := G.first i ∈ U ∨ G.second i ∈ U

variable [Fintype E]
def load (x : E → ℝ) (U : Finset V) : ℝ := ∑ e, if G.crosses U e then x e else 0
def covers (S : Finset E) (x : E → ℝ) : Prop :=
  ∀ U, G.closed S U → G.separates U → 1 ≤ G.load x U
def outgoing (f b : E → ℝ) (U : Finset V) : ℝ :=
  ∑ e, ((if G.left e ∈ U ∧ G.right e ∉ U then f e else 0) +
        (if G.right e ∈ U ∧ G.left e ∉ U then b e else 0))

variable [Fintype R]
structure Valid (root : R → V) (x : Point E D R) : Prop where
  fwd : ∀ r e, 0 ≤ x.fwd r e
  rev : ∀ r e, 0 ≤ x.rev r e
  p : ∀ i r, 0 ≤ x.p i r
  mass : ∀ i, ∑ r, x.p i r = 1
  cut : ∀ r i U, root r ∉ U → G.meet U i → x.p i r ≤ G.outgoing (x.fwd r) (x.rev r) U
end Network

def price (c : E → ℝ) (F : Finset E) := ∑ e ∈ F, c e
def budget [Fintype E] (c x : E → ℝ) := ∑ e, c e * x e
def Point.total [Fintype R] (x : Point E D R) (e : E) := ∑ r, (x.fwd r e + x.rev r e)

namespace Network
variable {G : Network V E D} {F S : Finset E}
inductive Path (G : Network V E D) (F : Finset E) (u : V) : V → Prop
  | start : Path G F u u
  | step {e : E} (he : e ∈ F) (h : Path G F u (G.left e)) : Path G F u (G.right e)
  | back {e : E} (he : e ∈ F) (h : Path G F u (G.right e)) : Path G F u (G.left e)

theorem Path.stays {u v : V} (p : G.Path F u v) (U : Finset V) (h : G.closed F U) :
    u ∈ U ↔ v ∈ U := by
  induction p with
  | start => rfl
  | step he _ ih => exact ih.trans (h _ he)
  | back he _ ih => exact ih.trans (h _ he).symm

variable [Fintype V]
/-- The component containing a vertex, represented by its whole vertex set. -/
def part (G : Network V E D) (F : Finset E) (u : V) := univ.filter (G.Path F u)
@[simp] theorem mem_part {u v : V} : v ∈ G.part F u ↔ G.Path F u v := by simp [part]
@[simp] theorem self_part (G : Network V E D) (F : Finset E) (v : V) : v ∈ G.part F v :=
  mem_part.mpr .start
theorem part_closed (G : Network V E D) (F : Finset E) (v : V) :
    G.closed F (G.part F v) := by
  intro e he
  rw [mem_part,mem_part]
  exact ⟨Path.step he, Path.back he⟩

theorem part_eq {u v : V} (p : v ∈ G.part F u) : G.part F v = G.part F u := by
  have h := mem_part.mp p
  ext w
  constructor
  · intro hw
    exact ((mem_part.mp hw).stays _ (G.part_closed F u)).mp p
  · intro hw
    have hu := (h.stays _ (G.part_closed F v)).mpr (G.self_part F v)
    exact ((mem_part.mp hw).stays _ (G.part_closed F v)).mp hu

theorem feasible_iff : G.feasible F ↔ ∀ i, G.Path F (G.first i) (G.second i) := by
  constructor
  · intro hf i
    apply mem_part.mp
    by_contra hn
    exact hf _ (G.part_closed F (G.first i)) ⟨i,fun h => hn (h.mp (G.self_part _ _))⟩
  · rintro h U hu ⟨i,hi⟩
    exact hi ((h i).stays U hu)

omit [Fintype V] in
theorem feasible.mono (h : G.feasible S) (hs : S ⊆ F) : G.feasible F :=
  fun U hu => h U fun e he => hu e (hs he)

variable [Fintype E] [Fintype R] {root : R → V} {x : Point E D R}

omit [Fintype V] in
theorem Valid.total_nonneg (h : G.Valid root x) (e : E) : 0 ≤ x.total e :=
  sum_nonneg fun r _ => add_nonneg (h.fwd r e) (h.rev r e)

omit [Fintype V] in
theorem Valid.budget_nonneg (h : G.Valid root x) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    0 ≤ budget c x.total := sum_nonneg fun e _ => mul_nonneg (hc e) (h.total_nonneg e)

theorem Valid.row (h : G.Valid root x) (U : Finset V) (i : D)
    (hi : splits U (G.first i) (G.second i)) (r : R) :
    x.p i r ≤ G.load (fun e => x.fwd r e + x.rev r e) U := by
  by_cases hr : root r ∈ U
  · apply le_trans (h.cut r i Uᶜ (by simpa) (by
      simp only [meet, mem_compl]
      exact or_iff_not_imp_left.mpr fun hn hv => hi (iff_of_true (not_not.mp hn) hv)))
    apply sum_le_sum
    intro e _
    have hf := h.fwd r e
    have hb := h.rev r e
    by_cases ha : G.left e ∈ U <;> by_cases hd : G.right e ∈ U <;>
      simp [crosses,splits,ha,hd,hf,hb]
  · apply le_trans (h.cut r i U hr (or_iff_not_imp_left.mpr fun hn => by
      by_contra hv
      exact hi (iff_of_false hn hv)))
    apply sum_le_sum
    intro e _
    have hf := h.fwd r e
    have hb := h.rev r e
    by_cases ha : G.left e ∈ U <;> by_cases hd : G.right e ∈ U <;>
      simp [crosses,splits,ha,hd,hf,hb]

theorem Valid.project (h : G.Valid root x) (S : Finset E) : G.covers S x.total := by
  rintro U _ ⟨i,hi⟩
  calc
    1 = ∑ r, x.p i r := (h.mass i).symm
    _ ≤ ∑ r, G.load (fun e => x.fwd r e + x.rev r e) U :=
      sum_le_sum fun r _ => h.row U i hi r
    _ = _ := by
      unfold load
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases he : G.crosses U e <;> simp [he, Point.total]

end Network
end ForestBCR
