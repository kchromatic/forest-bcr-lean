import ForestBCR.Numerics

/-!
# Greedy triple selection

Here T can be any set of connected triples that have been tested. A triple
uses two demands, and its profit includes a credit for the live endpoints.
The score need only dominate the comparison's profit on the same triple.
This permits arbitrarily many comparison copies and more expensive
(nonminimal) physical connections.
-/

noncomputable section
namespace ForestBCR.Triples
open Finset
open scoped Classical

variable {T D : Type*} [LinearOrder T]

structure Trial (T D : Type*) where
  left : T → D
  right : T → D
  score : T → ℝ

namespace Trial
variable (d : Trial T D)
def uses (e : T) (i : D) : Prop := d.left e = i ∨ d.right e = i
def clashes (e f : T) : Prop := d.uses f (d.left e) ∨ d.uses f (d.right e)
def remaining (S : Finset T) (e : T) : Finset T := S.filter fun f => ¬ d.clashes e f
def dropped (S : Finset T) (e : T) : Finset T := S.filter fun f => d.clashes e f

def valid (S : Finset T) : Prop :=
  (∀ e ∈ S, 0 < d.score e) ∧ ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬d.clashes e f

omit [LinearOrder T] in
theorem symm {e f : T} (h : d.clashes e f) : d.clashes f e := by
  unfold clashes uses at h ⊢
  rcases h with (h|h)|(h|h)
  · exact .inl (.inl h.symm)
  · exact .inr (.inl h.symm)
  · exact .inl (.inr h.symm)
  · exact .inr (.inr h.symm)

omit [LinearOrder T] in
theorem excluded (e : T) (S : Finset T) : e ∉ d.remaining S e :=
  fun h => (mem_filter.mp h).2 (Or.inl (Or.inl rfl))

theorem insert_valid {S R : Finset T} {e : T} (h : R ⊆ d.remaining S e)
    (hv : d.valid R) (he : 0 < d.score e) : d.valid (insert e R) := by
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl|h'
    · exact he
    · exact hv.1 f h'
  · intro x hx y hy hne hcl
    rcases mem_insert.mp hx with rfl|hxs <;> rcases mem_insert.mp hy with rfl|hys
    · exact hne rfl
    · exact (mem_filter.mp (h hys)).2 hcl
    · exact (mem_filter.mp (h hxs)).2 (d.symm hcl)
    · exact hv.2 x hxs y hys hne hcl

/-- Tie-breaking uses the least maximizer. -/
def top (S : Finset T) (hne : S.Nonempty) : T :=
  let v := (S.image d.score).max' (hne.image d.score)
  let M := S.filter (fun t => d.score t = v)
  have he : M.Nonempty := by
    obtain ⟨e,he,hv⟩ := mem_image.mp (max'_mem (S.image d.score) (hne.image d.score))
    exact ⟨e,mem_filter.mpr ⟨he,hv⟩⟩
  M.min' he

theorem top_spec (S : Finset T) (hne : S.Nonempty) :
    d.top S hne ∈ S ∧ ∀ f ∈ S, d.score f ≤ d.score (d.top S hne) := by
  let v := (S.image d.score).max' (hne.image d.score)
  have hh : d.top S hne ∈ S.filter (fun t => d.score t = v) := min'_mem _ _
  refine ⟨(mem_filter.mp hh).1,fun f hf => ?_⟩
  rw [(mem_filter.mp hh).2]
  exact le_max' _ _ (mem_image_of_mem d.score hf)

def greedy : ℕ → Finset T → Finset T
  | 0, _ => ∅
  | r+1, S =>
    if h : S.Nonempty then
      let e := d.top S h
      if 0 < d.score e then insert e (greedy r (d.remaining S e))
      else ∅
    else ∅

theorem greedy_valid (r : ℕ) (S : Finset T) :
    d.greedy r S ⊆ S ∧ d.valid (d.greedy r S) := by
  induction r generalizing S with
  | zero => simp [greedy, valid]
  | succ r ih =>
    rw [greedy]
    split
    next h =>
      have he := (d.top_spec S h).1
      obtain ⟨hs,hv⟩ := ih (d.remaining S (d.top S h))
      dsimp only
      split
      next hp =>
        exact ⟨insert_subset he (hs.trans (filter_subset _ _)),d.insert_valid hs hv hp⟩
      next => simp [valid]
    next => simp [valid]

omit [LinearOrder T] in
/-- Every deletion removes at most two incident budgets. -/
theorem removal {S : Finset T} {w : T → ℝ} {b : ℝ} (e : T)
    (hw : ∀ t, 0 ≤ w t) (hcap : ∀ i, ∑ t ∈ S with d.uses t i, w t ≤ b) :
    ∑ t ∈ d.dropped S e, w t ≤ 2*b := by
  have hc := add_le_add (hcap (d.left e)) (hcap (d.right e))
  rw [← two_mul] at hc
  refine le_trans ?_ hc
  rw [dropped,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases hl : d.uses t (d.left e) <;> by_cases hr : d.uses t (d.right e) <;>
    simp [clashes,hl,hr,hw]

theorem charge (S : Finset T) {w : T → ℝ} {b : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hcap : ∀ i, ∑ t ∈ S with d.uses t i, w t ≤ b) (r : ℕ) (hr : S.card ≤ r) :
    ∑ t ∈ S, w t * d.score t ≤ 2*b * ∑ t ∈ d.greedy r S, d.score t := by
  induction r generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    simp [he,greedy]
  | succ r ih =>
    rw [greedy]
    split
    next h =>
      let e := d.top S h
      have he := (d.top_spec S h).1
      have hm := (d.top_spec S h).2
      dsimp only
      split
      next hp =>
        have hs : d.remaining S e ⊆ S := filter_subset _ _
        have hs' : d.remaining S e ⊂ S :=
          (ssubset_iff_of_subset hs).mpr ⟨e,he,d.excluded _ _⟩
        have hc : ∀ i, ∑ t ∈ d.remaining S e with d.uses t i, w t ≤ b := by
          intro i
          refine le_trans ?_ (hcap i)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) (fun t _ _ => hw t)
        have hi := ih _ hc (by have := card_lt_card hs'; omega)
        have hd : ∑ t ∈ d.dropped S e, w t * d.score t ≤ 2*b * d.score e := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.removal e hw hcap) hp.le)
          rw [sum_mul]
          exact sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (hm t (mem_filter.mp ht).1) (hw t)
        have hn : e ∉ d.greedy r (d.remaining S e) :=
          fun hh => d.excluded e S ((d.greedy_valid r _).1 hh)
        rw [sum_insert hn, mul_add]
        exact (sum_filter_add_sum_filter_not S (d.clashes e) (fun t => w t * d.score t)).symm.le.trans
          (add_le_add hd hi)
      next hp =>
        rw [sum_empty,mul_zero]
        exact sum_nonpos fun t ht => mul_nonpos_of_nonneg_of_nonpos (hw t)
          ((hm t ht).trans (not_lt.mp hp))
    next h =>
      simp [not_nonempty_iff_eq_empty.mp h]


/-- Each comparison copy maps to a tested triple. Its profit is bounded
by that triple's maximum profit. In particular copies need not share a
connecting network. -/
theorem triple_selection {I : Type*} [Fintype I] (S : Finset T) {b t₀ : ℝ} (hb : 0 ≤ b)
    (toTest : I → T) (hS : ∀ i, toTest i ∈ S) (mass profit : I → ℝ)
    (hwt : ∀ i, 0 ≤ mass i)
    (hp : ∀ i, profit i ≤ d.score (toTest i))
    (hcap : ∀ k, ∑ i with d.uses (toTest i) k, mass i ≤ b)
    (trial : ∑ t ∈ d.greedy S.card S, d.score t ≤ t₀) :
    ∑ i, mass i * profit i ≤ 2*b*t₀ := by
  let w (t : T) := ∑ i with toTest i = t, mass i
  have hw : ∀ t, 0 ≤ w t := fun _ => sum_nonneg (fun i _ => hwt i)
  have hc : ∀ k, ∑ t ∈ S with d.uses t k, w t ≤ b := by
    intro k
    rw [sum_filter]
    have he : ∑ t ∈ S, (if d.uses t k then w t else 0) =
        ∑ t ∈ S, ∑ i with toTest i = t, (if d.uses (toTest i) k then mass i else 0) := by
      refine sum_congr rfl fun t _ => ?_
      unfold w
      trans ∑ i with toTest i = t, if d.uses t k then mass i else 0
      · rw [sum_ite_irrel, sum_const_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    rw [he,sum_fiberwise_of_maps_to (fun i _ => hS i),← sum_filter]
    exact hcap k
  refine le_trans ?_ ((d.charge S hw hc _ le_rfl).trans
    (mul_le_mul_of_nonneg_left trial (by linarith only [hb])))
  have hmap : ∀ i ∈ univ, toTest i ∈ S := fun i _ => hS i
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro t _
  unfold w
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left ((hp i).trans_eq (congrArg d.score (mem_filter.mp hi).2)) (hwt i)

end Trial
end ForestBCR.Triples
end
