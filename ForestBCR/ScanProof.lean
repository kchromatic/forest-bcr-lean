import ForestBCR.ScanMachine
import ForestBCR.Shortcut

/-! # Exact realization of the local potential, eligibility and jump tests -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Finset Shortcut
open scoped Classical
variable {J : Type} [LinearOrder J] [Fintype J] {d : Shortcut.Data J}
    {a : Input} {s : Mask} {V : Finset J} {x t n : ℕ} {r : J ≃ Fin n}

def pending (r : J ≃ Fin n) (s : Mask) (V : Finset J) :=
  ∀ i, s.getD (r i).val false = true ↔ i ∈ V

structure Describes (r : J ≃ Fin n) (a : Input) (d : Shortcut.Data J) : Prop where
  mono : ∀ i j, (r i).val ≤ (r j).val ↔ i ≤ j
  rows : a.2.length = n
  cells : a.1.2.length = d.n
  discount : (a.1.1.1 : ℝ) = 1-d.p
  coeff : (a.1.1.2 : ℝ) = 1+d.z
  raw : ∀ t < d.n, (a.1.2.getD t 0 : ℝ) = d.raw t
  cover : ∀ i t, t < d.n → ((row a (r i).val).2.1.getD t false = true ↔ d.cover i t)
  eligible : ∀ i t, t < d.n → ((row a (r i).val).2.2.1.getD t false = true ↔ d.eligible i t)
  last : ∀ i t, d.eligible i t → (row a (r i).val).1 = d.last i
  score : ∀ i t, d.eligible i t →
    ((row a (r i).val).2.2.2.getD t 0 : ℝ) = d.score (.jump i t)

omit [Fintype J] in
lemma pending.erase (h : pending r s V) {i : J} (hi : i ∈ V) :
    pending r (s.set (r i).val false) (V.erase i) := by
  intro j
  by_cases he : j = i
  · subst j
    have hh : (r i).val < s.length := by
      by_contra! h'
      have h₀ := (h i).mpr hi
      rw [List.getD_eq_default _ _ h'] at h₀
      contradiction
    rw [List.getD_set_self hh];simp
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_ne (Fin.val_ne_of_ne
    (r.injective.ne (Ne.symm he))),← List.getD_eq_getElem?_getD,h]
  simp [he]

namespace Describes
variable (ha : Describes r a d) (hs : pending r s V)
include ha hs

theorem piece_eq (ht : t < d.n) : (piece a s t : ℝ) = d.piece V t := by
  simp only [piece,ha.rows,List.map_range_eq_ofFn,List.prod_ofFn,Rat.cast_mul,Rat.cast_prod,
    ha.raw _ ht,Data.piece]
  congr 1
  rw [← r.prod_comp]
  conv_rhs => rw [← univ_inter V,← filter_mem_eq_inter,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [factor,Data.factor,Bool.and_eq_true,hs i,ha.cover _ _ ht,
    apply_ite Rat.cast,ha.discount,Rat.cast_one]
  split_ifs <;> simp_all only [and_self, false_and, not_true_eq_false, not_false_eq_true,
    and_false]

theorem potential_eq (x) : (potential a s x : ℝ) = d.potential x V := by
  simp only [potential,ha.cells,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_mul,Rat.cast_sum,
    ha.coeff,Data.potential,Data.W,← Fin.sum_univ_eq_sum_range]
  congr 1
  exact sum_congr rfl fun i _ => by
    simp only [decide_eq_true_eq,apply_ite Rat.cast,ha.piece_eq hs i.isLt,Rat.cast_zero]

omit [Fintype J] in
lemma mem_choices (hx : x < d.n) (i : J) :
    (r i).val ∈ choices a s x ↔ i ∈ d.choices x V := by
  simp only [List.mem_filter,List.mem_range,Fin.isLt,true_and,Bool.and_eq_true,mem_filter,choices,ha.rows,hs i,ha.eligible _ _ hx,Data.choices]

omit [Fintype J] in
lemma member (hx : x < d.n) {j : ℕ} (hj : j ∈ choices a s x) :
    ∃ i ∈ d.choices x V, (r i).val = j := by
  have hn := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [ha.rows] at hn
  obtain ⟨i,hi⟩ := r.surjective ⟨j,hn⟩
  exact ⟨i,(ha.mem_choices hs hx i).mp (by rw [hi];exact hj),congrArg Fin.val hi⟩

omit [Fintype J] in
lemma nonempty (hx : x < d.n) :
    0 < (choices a s x).length ↔ (d.choices x V).Nonempty := by
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,h,_⟩ := ha.member hs hx hj
    exact ⟨i,h⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,(ha.mem_choices hs hx i).mpr hi⟩

omit [Fintype J] in
lemma first (hx : x < d.n) (h : (d.choices x V).Nonempty) :
    (choices a s x).getD 0 0 = (r ((d.choices x V).min' h)).val := by
  let v := (d.choices x V).min' h
  have hp := (ha.nonempty hs hx).mpr h
  have ht := (ha.mem_choices hs hx v).mpr (min'_mem _ h)
  have ho : (choices a s x).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  cases he : choices a s x with
  | nil => simp [he] at hp
  | cons j l =>
    obtain ⟨i,hi,hu⟩ := ha.member hs hx (show j ∈ choices a s x by simp [he])
    have hv : (r v).val ≤ j := (ha.mono _ _).mpr (min'_le _ _ hi) |>.trans_eq hu
    change j = (r v).val
    rw [he] at ht ho
    rcases List.mem_cons.mp ht with h'|h'
    · exact h'.symm
    exact False.elim ((List.pairwise_cons.mp ho).1 _ h' |>.not_ge hv)

omit hs [Fintype J] in
lemma land_eq {i : J} (hi : d.eligible i x) : land a (r i).val = d.last i := by
  rw [land,ha.last i x hi,ha.cells,min_eq_left (d.later _ _ hi).2]

theorem accept_iff {i : J} (hi : i ∈ V) (he : d.eligible i x) :
    accept a s x (r i).val = true ↔
      d.score (.jump i x) + d.potential (d.last i) (V.erase i) ≤ d.potential x V := by
  rw [accept,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),Rat.cast_add,ha.score _ _ he,
    ha.land_eq he,ha.potential_eq (hs.erase hi),ha.potential_eq hs]

end Describes
end ForestBCR.Poly.Scan
end
