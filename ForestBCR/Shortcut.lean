import ForestBCR.Numerics

/-!
# Deterministic shortcuts on a subdivided prefix

This is the decision and accounting part of the shortcut lemma in Section 8.
A segment is indexed by its left endpoint. A region can contain an isolated
contact, so eligibility is a separate predicate from segment coverage.

We use a suffix potential. With cursor x and pending labels V, charge just
the raw excess **from x onward**, discounted by the covering labels in V.
A jump discards the entire skipped portion. The average of the two successor
potentials is at most the old potential (even for disconnected regions).
This gives a direct induction on the number of segments plus pending labels.
-/

noncomputable section
namespace ForestBCR.Shortcut
open Finset
open scoped Classical

variable {J : Type*}

inductive Action (J : Type*) where
  | keep (x : ℕ)
  | jump (j : J) (x : ℕ)
  | reject (j : J) (x : ℕ)

/-- Region and price data on a prefix. A jump goes to the last contact of
the label. Both the excess and missed-length bounds are in units of duration.
The terminal point has index n. -/
structure Data (J : Type*) where
  n : ℕ
  raw : ℕ → ℝ
  last : J → ℕ
  cover : J → ℕ → Prop
  eligible : J → ℕ → Prop
  cover_contact : ∀ j t, t < n → cover j t → eligible j t
  later : ∀ j x, eligible j x → x < last j ∧ last j ≤ n
  raw_nonneg : ∀ t, t < n → 0 ≤ raw t
  dur : J → ℝ
  dur_nonneg : ∀ j, 0 ≤ dur j
  C : J → ℕ → ℝ
  E : J → ℕ → ℝ
  I : J → ℕ → ℝ
  A : ℝ
  p : ℝ
  k : ℝ
  z : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  k_nonneg : 0 ≤ k
  z_nonneg : 0 ≤ z
  test : ∀ j x, eligible j x →
    p * ((1+z) * E j x + k * I j x - z * A) ≤ (1-p) * z * (A - C j x)

namespace Data

variable (d : Data J)

def factor (t : ℕ) (j : J) : ℝ := if d.cover j t then 1 - d.p else 1

/-- Discounted excess of one raw segment before the cursor test. -/
def piece (V : Finset J) (t : ℕ) : ℝ := (∏ j ∈ V, d.factor t j) * d.raw t

/-- Discounted excess of the suffix starting at x. -/
def W (x : ℕ) (V : Finset J) : ℝ :=
  ∑ t ∈ range d.n, if x ≤ t then d.piece V t else 0

def choices (x : ℕ) (V : Finset J) : Finset J := V.filter (fun j => d.eligible j x)

theorem piece_nonneg (V : Finset J) {t : ℕ} (ht : t < d.n) : 0 ≤ d.piece V t := by
  apply mul_nonneg _ (d.raw_nonneg t ht)
  apply prod_nonneg
  intro j _
  unfold factor
  split
  · exact sub_nonneg.mpr d.p_lt.le
  · exact zero_le_one

theorem W_end (V : Finset J) {x : ℕ} (hx : d.n ≤ x) : d.W x V = 0 := by
  apply sum_eq_zero
  intro t ht
  exact ite_eq_right (not_le.mpr ((mem_range.mp ht).trans_le hx))

theorem W_keep (V : Finset J) {x : ℕ} (hx : x < d.n)
    (h : ¬(d.choices x V).Nonempty) : d.W x V = d.raw x + d.W (x+1) V := by
  have he : d.piece V x = d.raw x := by
    have hu : ∀ j ∈ V, d.factor x j = 1 := by
      intro j hj
      exact ite_eq_right (fun hc => h ⟨j, mem_filter.mpr ⟨hj, d.cover_contact j _ hx hc⟩⟩)
    rw [piece, prod_eq_one hu, one_mul]
  have hs : (∑ t ∈ range d.n, if t = x then d.raw x else 0) = d.raw x := by
    simp [hx]
  unfold W
  conv_rhs => lhs; rw [← hs]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy t x with hlt | rfl | hgt
  · simp [hlt.ne, not_le.mpr hlt, show ¬ x+1 ≤ t by omega]
  · simp [he]
  · simp [hgt.ne', hgt.le, show x+1 ≤ t by omega]

/-- Key suffix identity. Before the landing point, the jump branch loses
the whole segment, while rejection increases its multiplier by at most
1/(1-p). From the landing point onward the multiplier is unchanged. -/
theorem W_step [DecidableEq J] {V : Finset J} {j : J} {x : ℕ}
    (hj : j ∈ V) (hel : d.eligible j x) :
    d.p * d.W (d.last j) (V.erase j) + (1-d.p) * d.W x (V.erase j) ≤ d.W x V := by
  unfold W
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hn := mem_range.mp ht
  have eq : d.piece V t = d.factor t j * d.piece (V.erase j) t := by
    unfold piece
    rw [← mul_assoc, mul_prod_erase _ _ hj]
  rw [eq]
  by_cases hx : x ≤ t
  · rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hlast : d.last j ≤ t
    · have hnot : ¬ d.cover j t := fun ht' =>
        (not_lt.mpr hlast) (d.later j t (d.cover_contact j t hn ht')).1
      rw [ite_eq_left hlast, factor, ite_eq_right hnot]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hlast, mul_zero, zero_add]
      apply mul_le_mul_of_nonneg_right _ (d.piece_nonneg _ hn)
      unfold factor
      split
      · exact le_rfl
      · exact sub_le_self _ d.p_pos.le
  · have hlast : ¬ d.last j ≤ t := fun h => hx ((d.later j x hel).1.le.trans h)
    simp [hx, hlast]

/-- The three quantities contributing to the score of a decision. -/
def excess : Action J → ℝ
  | .keep x => d.raw x
  | .jump j x => d.E j x * d.dur j
  | .reject _ _ => 0

def misses : Action J → ℝ
  | .jump j x => d.I j x * d.dur j
  | _ => 0

def price : Action J → ℝ
  | .keep _ => 0
  | .jump j _ => d.A * d.dur j
  | .reject j x => (d.A - d.C j x) * d.dur j

def score (e : Action J) : ℝ :=
  (1 + d.z) * d.excess e + d.k * d.misses e - d.z * d.price e

def potential (x : ℕ) (V : Finset J) : ℝ := (1 + d.z) * d.W x V

theorem potential_keep (V : Finset J) {x : ℕ} (hx : x < d.n)
    (h : ¬(d.choices x V).Nonempty) :
    d.score (.keep x) + d.potential (x+1) V = d.potential x V := by
  simp [potential, d.W_keep V hx h, score, excess, misses, price, mul_add]

theorem potential_step [DecidableEq J] {V : Finset J} {j : J} {x : ℕ}
    (hj : j ∈ V) (hel : d.eligible j x) :
    d.p * (d.score (.jump j x) + d.potential (d.last j) (V.erase j)) +
    (1-d.p) * (d.score (.reject j x) + d.potential x (V.erase j)) ≤ d.potential x V := by
  have hw := mul_le_mul_of_nonneg_left (d.W_step hj hel) (add_nonneg zero_le_one d.z_nonneg)
  have hl := mul_le_mul_of_nonneg_right (d.test j x hel) (d.dur_nonneg j)
  simp only [score, excess, misses, price, potential]
  linarith only [hw, hl]


private theorem fallback {p u v m : ℝ} (hp : p < 1)
    (havg : p*u + (1-p)*v ≤ m) (hp₀ : 0 ≤ p) (h : ¬u ≤ m) : v ≤ m := by
  by_contra! h'
  have hu := mul_le_mul_of_nonneg_left (le_of_not_ge h) hp₀
  have hv := mul_lt_mul_of_pos_left h' (sub_pos.mpr hp)
  linarith only [hu, hv, havg]

variable [LinearOrder J]

/-- First eligible label in a fixed order. The decision compares two local
expressions, with no recursive calls used in the test. -/
def scan : ℕ → ℕ → Finset J → List (Action J)
  | 0, _, _ => []
  | r+1, x, V =>
    if x < d.n then
      if h : (d.choices x V).Nonempty then
        let j := (d.choices x V).min' h
        if d.score (.jump j x) + d.potential (d.last j) (V.erase j) ≤ d.potential x V then
          .jump j x :: scan r (d.last j) (V.erase j)
        else .reject j x :: scan r x (V.erase j)
      else .keep x :: scan r (x+1) V
    else []

/-- A trace walks through the prefix from the cursor to the terminal point.
Rejection stays at the same point, a jump lands at the last contact, and
both remove the inspected label. -/
inductive Legal : ℕ → Finset J → List (Action J) → Prop
  | finish {x V} (hx : d.n ≤ x) : Legal x V []
  | keep {x V es} (hx : x < d.n) (he : ¬ (d.choices x V).Nonempty)
      (tail : Legal (x+1) V es) : Legal x V (.keep x :: es)
  | jump {x V es j} (hj : j ∈ V) (hc : d.eligible j x)
      (tail : Legal (d.last j) (V.erase j) es) : Legal x V (.jump j x :: es)
  | reject {x V es j} (hj : j ∈ V) (hc : d.eligible j x)
      (tail : Legal x (V.erase j) es) : Legal x V (.reject j x :: es)

/-- Sufficient fuel is linear in the numbers of segments and labels.
Each call returns a complete trace of score at most the initial potential. -/
theorem scan_spec (r x : ℕ) (V : Finset J) (hr : d.n - x + V.card ≤ r) :
    d.Legal x V (d.scan r x V) ∧ ((d.scan r x V).map d.score).sum ≤ d.potential x V := by
  induction r generalizing x V with
  | zero =>
    have hx : d.n ≤ x := by omega
    exact ⟨.finish hx, by simp [scan, potential, d.W_end V hx]⟩
  | succ r ih =>
    rw [scan]
    split
    next hx =>
      split
      next hv =>
        let j := (d.choices x V).min' hv
        have hjc : j ∈ d.choices x V := min'_mem _ hv
        obtain ⟨hj,hc⟩ := mem_filter.mp hjc
        have hl := (d.later j x hc).1
        have hcard := card_erase_lt_of_mem hj
        have havg := d.potential_step hj hc
        dsimp only
        split
        next good =>
          obtain ⟨ht,hs⟩ := ih (d.last j) (V.erase j) (by omega)
          refine ⟨.jump hj hc ht, ?_⟩
          rw [List.map_cons, List.sum_cons]
          exact le_trans (add_le_add_right hs _) good
        next bad =>
          obtain ⟨ht,hs⟩ := ih x (V.erase j) (by omega)
          refine ⟨.reject hj hc ht, ?_⟩
          rw [List.map_cons, List.sum_cons]
          exact le_trans (add_le_add_right hs _) (fallback d.p_lt havg d.p_pos.le bad)
      next hv =>
        obtain ⟨ht,hs⟩ := ih (x+1) V (by omega)
        refine ⟨.keep hx hv ht, ?_⟩
        rw [List.map_cons, List.sum_cons]
        exact le_trans (add_le_add_right hs _) (d.potential_keep V hx hv).le
    next hx =>
      have hn := not_lt.mp hx
      exact ⟨.finish hn, by simp [potential, d.W_end V hn]⟩

def run (V : Finset J) : List (Action J) := d.scan (d.n + V.card) 0 V

theorem legal_run (V : Finset J) : d.Legal 0 V (d.run V) :=
  (d.scan_spec (d.n + V.card) 0 V (by simp)).1

theorem length_scan (r x : ℕ) (V : Finset J) : (d.scan r x V).length ≤ r := by
  induction r generalizing x V with
  | zero => simp [scan]
  | succ r ih =>
    rw [scan]
    split
    · split
      · dsimp only
        split <;> simp only [List.length_cons, Nat.succ_le_succ_iff] <;> apply ih
      · simp only [List.length_cons, Nat.succ_le_succ_iff]
        apply ih
    · simp

theorem length_run (V : Finset J) : (d.run V).length ≤ d.n + V.card := d.length_scan _ _ _

omit [LinearOrder J] in
theorem score_eq (es : List (Action J)) :
    (es.map d.score).sum = (1 + d.z) * (es.map d.excess).sum +
      d.k * (es.map d.misses).sum - d.z * (es.map d.price).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold score
    ring

/-- The shortcut bound unless packing admits a deletion. Its three inputs
are the walk cost by telescoping excess, a bound on missed length from jumps,
and the lower bound on cost given by the packing test. -/
theorem shortcut (V : Finset J) {cost drop missed : ℝ}
    (hu : cost ≤ drop + ((d.run V).map d.excess).sum)
    (hi : missed ≤ ((d.run V).map d.misses).sum)
    (hp : ((d.run V).map d.price).sum ≤ cost) :
    cost + d.k * missed ≤ (1+d.z) * (drop + d.W 0 V) := by
  have hs : ((d.run V).map d.score).sum ≤ d.potential 0 V :=
    (d.scan_spec (d.n + V.card) 0 V (by simp)).2
  rw [d.score_eq, potential] at hs
  have h₁ := mul_le_mul_of_nonneg_left hu (add_nonneg zero_le_one d.z_nonneg)
  have h₂ := mul_le_mul_of_nonneg_left hi d.k_nonneg
  have h₃ := mul_le_mul_of_nonneg_left hp d.z_nonneg
  linarith only [hs,h₁,h₂,h₃]


/-- Designated labels of the scan, excluding the current source. -/
def labels : List (Action J) → Finset J
  | [] => ∅
  | .keep _ :: es => labels es
  | .jump j _ :: es => insert j (labels es)
  | .reject j _ :: es => insert j (labels es)

variable {d} {x : ℕ} {V : Finset J} {es : List (Action J)}

theorem Legal.subset (h : d.Legal x V es) : labels es ⊆ V := by
  induction h with
  | finish _ => exact empty_subset _
  | keep _ _ _ ih => exact ih
  | jump hj _ _ ih | reject hj _ _ ih => exact insert_subset hj (ih.trans (erase_subset _ _))

/-- Physical data for a subdivided walk. The inequalities involving the
label distances are local bounds to certify at region contacts. The projected
coordinate along the source geodesic is measured from the source. -/
structure Geometry (d : Data J) where
  height : ℕ → ℝ
  coord : ℕ → ℝ
  segment : ℕ → ℝ
  distance : J → ℕ → ℝ
  cost_eq : ∀ t, t < d.n → segment t = height t - height (t+1) + d.raw t
  at_contact : ∀ j t, d.eligible j t → distance j t ≤ d.C j t * d.dur j
  jump_cost : ∀ j t, d.eligible j t →
    distance j t + distance j (d.last j) ≤ height t - height (d.last j) + d.E j t * d.dur j
  projected : ∀ j t, d.eligible j t →
    max (coord (d.last j) - coord t) 0 ≤ d.I j t * d.dur j

namespace Geometry

variable (f : Geometry d)

def cost : Action J → ℝ
  | .keep t => f.segment t
  | .jump j t => f.distance j t + f.distance j (d.last j)
  | .reject _ _ => 0

def link : Action J → ℝ
  | .reject j t => f.distance j t
  | _ => 0

def lost : Action J → ℝ
  | .jump j t => max (f.coord (d.last j) - f.coord t) 0
  | _ => 0

/-- Potential drops telescope on every legal trace. -/
theorem telescope (h : d.Legal x V es) (hx : x ≤ d.n) :
    (es.map f.cost).sum ≤ f.height x - f.height d.n + (es.map d.excess).sum := by
  induction h with
  | finish hn => simp [le_antisymm hx hn]
  | keep ht _ _ ih =>
    simp only [List.map_cons, List.sum_cons, cost, excess]
    linarith only [f.cost_eq _ ht, ih ht]
  | jump _ hc _ ih =>
    simp only [List.map_cons, List.sum_cons, cost, excess]
    linarith only [f.jump_cost _ _ hc, ih (d.later _ _ hc).2]
  | reject _ _ _ ih => simpa [cost, excess] using ih hx

theorem missed (h : d.Legal x V es) :
    (es.map f.lost).sum ≤ (es.map d.misses).sum := by
  induction h with
  | finish _ => simp
  | jump _ hc _ ih =>
    simp only [List.map_cons, List.sum_cons, lost, misses]
    exact add_le_add (f.projected _ _ hc) ih
  | keep _ _ _ ih | reject _ _ _ ih => simpa [lost, misses] using ih

/-- The packing test counts every inspected label once, irrespective of how
many disjoint intervals its region has on the original prefix. -/
theorem designated (h : d.Legal x V es) :
    (es.map d.price).sum + (es.map f.link).sum ≤ d.A * ∑ j ∈ labels es, d.dur j := by
  induction h with
  | finish _ => simp [labels]
  | keep _ _ _ ih => simpa [labels, price, link] using ih
  | @jump x V es j _ _ tail ih =>
    have hn : j ∉ labels es := fun hj => (mem_erase.mp (tail.subset hj)).1 rfl
    simp only [List.map_cons, List.sum_cons, price, link, labels, sum_insert hn]
    linarith only [ih]
  | @reject x V es j _ hc tail ih =>
    have hn : j ∉ labels es := fun hj => (mem_erase.mp (tail.subset hj)).1 rfl
    simp only [List.map_cons, List.sum_cons, price, link, labels, sum_insert hn]
    linarith only [ih, f.at_contact j x hc]

/-- End-to-end bound for the deterministic scan on the given subdivision.
Packing compares the walk, augmented by the rejected links, to a set of
distinct earlier labels. The actual missed length can only decrease if
different projected advances cover the same location. -/
theorem restored (V : Finset J)
    (hp : d.A * ∑ j ∈ labels (d.run V), d.dur j ≤
      ((d.run V).map f.cost).sum + ((d.run V).map f.link).sum) :
    ((d.run V).map f.cost).sum + d.k * ((d.run V).map f.lost).sum ≤
      (1+d.z) * (f.height 0 - f.height d.n + d.W 0 V) := by
  have ht := d.legal_run V
  exact d.shortcut V (f.telescope ht (Nat.zero_le _)) (f.missed ht)
    (by linarith only [hp, f.designated ht])

end Geometry

end Data
end ForestBCR.Shortcut
end

