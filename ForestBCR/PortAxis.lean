import ForestBCR.PortBuild

/-!
# Pulling a finite subdivision back to the offset axis

The open cells are sampled at their midpoints. The objective uses
the left endpoint with that same combinatorial choice. Every interval
between specified breakpoints is integrated exactly.
-/

noncomputable section
namespace ForestBCR.Ray
open Finset Params
open scoped Classical

structure Axis where
  n : ℕ
  cut : ℕ → ℝ
  start : cut 0 = 0
  stop : cut n = ε
  strict : ∀ i j, i < j → j ≤ n → cut i < cut j

namespace Axis
variable (d : Axis)

def point (i : ℕ) := (d.cut i + d.cut (i+1)) / 2
def width (i : ℕ) := d.cut (i+1) - d.cut i
def contains (x : ℝ) : Prop := ∃ i ≤ d.n, d.cut i = x
def integral (f : ℝ → ℝ) := ∑ i ∈ range d.n, d.width i * f (d.point i)
def windows (f : ℝ → ℝ) : Windows where
  n := d.n
  cut := d.cut
  loss i := f (d.point i)
  start := d.start
  stop := d.stop
  ordered i h := (d.strict i (i+1) (by omega) h).le

lemma ordered {i j} (h : i ≤ j) (hj : j ≤ d.n) : d.cut i ≤ d.cut j :=
  h.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (d.strict _ _ h hj).le)

lemma interior {i} (hi : i < d.n) : d.cut i < d.point i ∧ d.point i < d.cut (i+1) := by
  have hh := d.strict i (i+1) (Nat.lt_succ_self _) hi
  unfold point; constructor <;> linarith

lemma boundary {i} (hi : i < d.n) {x} (hx : d.contains x) :
    x ≤ d.cut i ∨ d.cut (i+1) ≤ x := by
  obtain ⟨j,hj,rfl⟩ := hx
  rcases le_or_gt j i with h|h
  · exact Or.inl (d.ordered h hi.le)
  exact Or.inr (d.ordered h hj)

lemma bounds {x} (hx : d.contains x) : 0 ≤ x ∧ x ≤ ε := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact ⟨d.start.ge.trans (d.ordered (Nat.zero_le _) hi),(d.ordered hi le_rfl).trans_eq d.stop⟩

lemma between {i} (hi : i < d.n) {x y} (hx : d.contains x) (hy : d.contains y)
    (h : x < d.point i ∧ d.point i < y) : x ≤ d.cut i ∧ d.cut (i+1) ≤ y :=
  ⟨(d.boundary hi hx).resolve_right (not_le.mpr (h.1.trans (d.interior hi).2)),
    (d.boundary hi hy).resolve_left (not_le.mpr ((d.interior hi).1.trans h.2))⟩

lemma initial {y} (hy : d.contains y) : d.integral (fun x => if x < y then 1 else 0) = y := by
  let f i := min (d.cut i) y
  have hh (i : ℕ) (hi : i ∈ range d.n) :
      d.width i * (if d.point i < y then 1 else 0) = f (i+1) - f i := by
    have hu := mem_range.mp hi
    have hn := d.interior hu
    rcases d.boundary hu hy with h|h
    · simp [f,min_eq_right h,min_eq_right (h.trans (hn.1.trans hn.2).le),
        not_lt.mpr (h.trans hn.1.le)]
    simp [f,min_eq_left h,min_eq_left ((hn.1.trans hn.2).le.trans h),hn.2.trans_le h,width]
  rw [integral,sum_congr rfl hh,sum_range_sub]
  simp [f,d.start,d.stop,min_eq_right (d.bounds hy).2,min_eq_left (d.bounds hy).1]

lemma interval {x y} (hx : d.contains x) (hy : d.contains y) (h : x ≤ y) :
    d.integral (fun z => if x < z ∧ z < y then 1 else 0) = y - x := by
  refine Eq.trans ?_ (congrArg₂ (· - ·) (d.initial hy) (d.initial hx))
  rw [integral,integral,integral,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_range.mp hi
  have hn := d.interior hu
  rcases d.boundary hu hx with h'|h'
  · have hl := h'.trans_lt hn.1
    simp [hl,not_lt.mpr hl.le]
  have hl := hn.2.trans_le h'
  simp [hl,hl.trans_le h,not_lt.mpr hl.le]

lemma sum {I : Type} (S : Finset I) (f : I → ℝ → ℝ) :
    d.integral (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, d.integral (f i) := by
  simp only [integral,mul_sum]
  exact sum_comm

lemma add (f g : ℝ → ℝ) :
    d.integral (fun x => f x + g x) = d.integral f + d.integral g := by
  simp only [integral,mul_add,sum_add_distrib]

lemma mul (r : ℝ) (f : ℝ → ℝ) :
    d.integral (fun x => r * f x) = r * d.integral f := by
  simp only [integral,mul_sum,mul_left_comm]

theorem exists_axis (S : Finset ℝ) :
    ∃ d : Axis, ∀ x ∈ S, 0 ≤ x → x ≤ ε → d.contains x := by
  let B := insert 0 (insert ε (S.filter fun x => 0 ≤ x ∧ x ≤ ε))
  have hz : (0:ℝ) ∈ B := mem_insert_self ..
  have he : ε ∈ B := mem_insert_of_mem (mem_insert_self ..)
  have hn : 0 < B.card := card_pos.mpr ⟨0,hz⟩
  let f := B.orderEmbOfFin rfl
  let cut (i : ℕ) := if h : i < B.card then f ⟨i,h⟩ else ε
  have hm (i) (hi : i < B.card) : cut i = f ⟨i,hi⟩ := dite_eq_left hi
  have ha (x) (hx : x ∈ B) : ∃ i ≤ B.card-1, cut i = x := by
    have ht : x ∈ Set.range f := by rw [show Set.range f = ↑B from range_orderEmbOfFin ..];exact hx
    obtain ⟨i,rfl⟩ := ht
    exact ⟨i.val,by omega,hm _ i.isLt⟩
  have hb (i) (hi : i < B.card) : 0 ≤ cut i ∧ cut i ≤ ε := by
    have h : cut i ∈ B := by rw [hm _ hi];exact orderEmbOfFin_mem .. 
    rcases mem_insert.mp h with h|h
    · rw [h];norm_num [ε]
    rcases mem_insert.mp h with h|h
    · rw [h];norm_num [ε]
    exact (mem_filter.mp h).2
  have hs (i j) (h : i < j) (hj : j ≤ B.card-1) : cut i < cut j := by
    rw [hm i (by omega),hm j (by omega)]
    exact f.strictMono h
  have start : cut 0 = 0 := by
    obtain ⟨i,hi,he⟩ := ha _ hz
    refine le_antisymm ?_ (hb 0 hn).1
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [h,he]
    exact (hs 0 _ h hi).le.trans_eq he
  have stop : cut (B.card-1) = ε := by
    obtain ⟨i,hi,he'⟩ := ha _ he
    refine le_antisymm (hb _ (by omega)).2 ?_
    rcases hi.eq_or_lt with h|h
    · rw [← h,he']
    exact he'.ge.trans (hs _ _ h le_rfl).le
  exact ⟨⟨B.card-1,cut,start,stop,hs⟩,fun x hx hl hu => ha x
    (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hx,hl,hu⟩)))⟩

end Axis
end ForestBCR.Ray
end
