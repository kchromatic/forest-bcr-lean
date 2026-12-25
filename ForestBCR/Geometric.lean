import ForestBCR.Centers

/-!
# Geometric levels without measure theory (Section 5)

For step functions with finitely many breakpoints there is a direct
alternative to integrating over random shifts. For the first N scales,
insert the preimages of every breakpoint onto a common axis (1/5,1].
Each resulting cell is represented by its **right** endpoint t. Weight
the certificate at t by cell length divided by t. This exactly integrates
each signed step function on (5⁻ᴺ,1] and the weights sum to at most log 5.
The tail is bounded explicitly. The argument works with positive and
negative coefficients, so it handles bad-location intervals as well.
-/

noncomputable section
namespace ForestBCR.Geometric
open Params Finset Selection.Levels
open scoped Classical

def r : ℝ := 1/5
theorem r_pos : 0 < r := by norm_num [r]
theorem r_lt : r < 1 := by norm_num [r]

/-- We shift the common axis by 1/5 to use the zero-based layer widths. -/
theorem log_cost (S : Finset ℝ) (hp : ∀ t ∈ S, 0 < t) :
    ∑ t ∈ S, width S t / (r+t) ≤ Real.log (r + highest S) - Real.log r := by
  induction S using Finset.induction_on_max with
  | empty => simp [highest]
  | insert x S h ih =>
    have hn : x ∉ S := fun hs => lt_irrefl _ (h x hs)
    have hx : 0 < x := hp x (mem_insert_self x S)
    have hh : highest (insert x S) = x := by
      refine le_antisymm (highest_le hx.le ?_) (le_max' _ _ (mem_insert_of_mem (mem_insert_self _ _)))
      intro t ht
      rcases mem_insert.mp ht with he|hs
      · exact he.le
      · exact (h _ hs).le
    have hw : width (insert x S) x = x - highest S := by
      rw [width,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem h]
    have hs : ∑ t ∈ S, width (insert x S) t / (r+t) = ∑ t ∈ S, width S t / (r+t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [width,filter_insert,ite_eq_right (not_lt.mpr (h _ ht).le)]
      rfl
    have hi := ih (fun t ht => hp t (mem_insert_of_mem ht))
    have h₀ := add_pos_of_pos_of_nonneg r_pos (highest_nn S)
    have h₁ := add_pos r_pos hx
    have hb := Real.log_le_sub_one_of_pos (div_pos h₀ h₁)
    rw [Real.log_div h₀.ne' h₁.ne'] at hb
    have he : (x-highest S)/(r+x) = 1 - (r+highest S)/(r+x) := by
      rw [eq_sub_iff_add_eq, ← add_div]
      exact (div_eq_iff h₁.ne').mpr (by ring)
    rw [hh,sum_insert hn,hw,hs,he]
    linarith only [hi,hb]

def clip (a : ℝ) (k : ℕ) := max 0 (min (1-r) (a / r^k - r))

theorem clip_mem (a : ℝ) (k : ℕ) : 0 ≤ clip a k ∧ clip a k ≤ 1 - r :=
  ⟨le_max_left _ _, max_le (sub_nonneg.mpr r_lt.le) (min_le_left _ _)⟩

theorem clip_test (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (hb : x ≤ 1 - r) :
    x ≤ clip a k ↔ (r+x)*r^k ≤ a := by
  rw [clip,le_max_iff,or_iff_right (not_le.mpr hx),le_min_iff,and_iff_right hb,
    le_sub_iff_add_le,le_div_iff₀ (pow_pos r_pos k),add_comm x]

theorem clip_area (a : ℝ) (k : ℕ) :
    r^k * clip a k = min a (r^k) - min a (r^(k+1)) := by
  have hp := pow_pos r_pos k
  rw [clip,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_min_of_nonneg _ _ hp.le,
    mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', pow_succ]
  have hle : r^k*r ≤ r^k := mul_le_of_le_one_right hp.le r_lt.le
  rcases le_total a (r^k*r) with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hle),sub_self]
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))
  · rw [min_eq_right h]
    rcases le_total a (r^k) with h'|h'
    · rw [min_eq_left h', mul_one, min_eq_right (sub_le_sub_right h' _)]
      exact max_eq_right (sub_nonneg.mpr h)
    · rw [min_eq_right h', mul_one, min_eq_left (sub_le_sub_right h' _)]
      exact max_eq_right (sub_nonneg.mpr hle)

variable {I : Type*} [Fintype I]

def partition (a : I → ℝ) (N : ℕ) : Finset ℝ :=
  (insert (1-r) ((univ ×ˢ range N).image (fun ik : I × ℕ => clip (a ik.1) ik.2))).filter (0 < ·)

theorem part_mem (a : I → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ partition a N) :
    0 < t ∧ t ≤ 1-r := by
  obtain ⟨hh,hp⟩ := mem_filter.mp ht
  refine ⟨hp,?_⟩
  rcases mem_insert.mp hh with h|h
  · exact h.le
  obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_image.mp h
  exact (clip_mem _ _).2

theorem total_cost (a : I → ℝ) (N : ℕ) :
    ∑ x ∈ partition a N, width (partition a N) x / (r+x) ≤ Real.log 5 := by
  have hm : highest (partition a N) = 1-r := by
    refine le_antisymm (highest_le (sub_nonneg.mpr r_lt.le) (fun _ hx => (part_mem a N hx).2)) ?_
    have he : 1-r ∈ partition a N :=
      mem_filter.mpr ⟨mem_insert_self _ _,sub_pos.mpr r_lt⟩
    exact le_max' (insert 0 (partition a N)) _ (mem_insert_of_mem he)
  apply (log_cost _ (fun x hx => (part_mem a N hx).1)).trans
  rw [hm, add_sub_cancel, Real.log_one, r, one_div, Real.log_inv]
  exact le_of_eq (by ring)


/-- Atomic function of the level, equal to one on the half-open interval
(0,a] and zero above it. -/
def atom (a u : ℝ) : ℝ := if u ≤ a then 1 else 0
def profile (a c : I → ℝ) (u : ℝ) : ℝ := ∑ i, atom (a i) u * c i
def sample (f : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, (t * r^k) * f (t * r^k)

def combine (a : I → ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ x ∈ partition a N, width (partition a N) x / (r+x) * f (r+x)

theorem one_scale (a : I → ℝ) (i : I) (N k : ℕ) (hk : k ∈ range N) :
    combine a N (fun t => (t*r^k)*atom (a i) (t*r^k)) =
      min (a i) (r^k) - min (a i) (r^(k+1)) := by
  have he : clip (a i) k = 0 ∨ clip (a i) k ∈ partition a N := by
    rcases (clip_mem (a i) k).1.eq_or_lt with h|h
    · exact Or.inl h.symm
    · refine Or.inr (mem_filter.mpr ⟨mem_insert_of_mem ?_,h⟩)
      exact mem_image.mpr ⟨(i,k),mem_product.mpr ⟨mem_univ _,hk⟩,rfl⟩
  rw [← clip_area, layers _ (fun x hx => (part_mem a N hx).1) he, mul_sum]
  unfold combine
  refine sum_congr rfl fun x hx => ?_
  have h := part_mem a N hx
  dsimp only
  simp only [atom,clip_test (a i) k h.1 h.2]
  set w := width (partition a N) x
  set z := if (r+x)*r^k ≤ a i then (1:ℝ) else 0
  calc
    _ = (w / (r+x) * (r+x)) * (r^k*z) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (add_pos r_pos h.1).ne']; ring

theorem atom_sum (a : I → ℝ) (i : I) (ha : a i ≤ 1) (N : ℕ) :
    combine a N (sample (atom (a i)) N) = a i - min (a i) (r^N) := by
  unfold combine sample
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range N, (min (a i) (r^k) - min (a i) (r^(k+1))) :=
      sum_congr rfl fun k hk => one_scale _ _ _ _ hk
    _ = _ := by rw [sum_range_sub' (fun k => min (a i) (r^k)),pow_zero,min_eq_left ha]

theorem finite_sum (a c : I → ℝ) (ha : ∀ i, a i ≤ 1) (N : ℕ) :
    combine a N (sample (profile a c) N) = ∑ i, (a i - min (a i) (r^N)) * c i := by
  have he (t : ℝ) : sample (profile a c) N t =
      ∑ i, sample (atom (a i)) N t * c i := by
    simp only [sample,profile,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  simp only [combine,he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← atom_sum a i (ha i),combine,sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- Integrating a signed step function by geometric probes. -/
theorem geometric (a c : I → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (test : ∀ N t, r < t → t ≤ 1 → sample (profile a c) N t ≤ B) :
    ∑ i, a i * c i ≤ Real.log 5 * B := by
  have hfin (N : ℕ) : ∑ i, (a i - min (a i) (r^N)) * c i ≤ Real.log 5 * B := by
    rw [← finite_sum _ _ ha']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_cost a N) hb)
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    have h := part_mem a N hx
    apply mul_le_mul_of_nonneg_left (test _ _ (by linarith only [h.1]) (by linarith only [h.2]))
    exact div_nonneg (width_nn h.1.le _) (add_pos r_pos h.1).le
  by_contra! h
  let L := ∑ i, |c i|
  have hL : 0 < L + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h) hL) r_lt
  have he : ∑ i, min (a i) (r^N) * c i ≤ r^N * L := by
    unfold L
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self (c i)) (le_min (ha i) (pow_pos r_pos N).le)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hc := hfin N
  simp only [sub_mul,sum_sub_distrib] at hc
  linarith only [hc,he,(lt_div_iff₀ hL).mp hN,pow_pos r_pos N]


/-- Each basis element stands for a downward-closed interval of service
levels. Signed repetitions encode half-open differences (a,b]. -/
structure Steps (I : Type*) where
  height : I → ℝ
  coeff : I → ℝ
  nn : ∀ i, 0 ≤ height i
  unit : ∀ i, height i ≤ 1

namespace Steps
variable {J : Type*} [Fintype J] (d : Steps I) (e : Steps J)
def area : ℝ := ∑ i, d.height i * d.coeff i
def grid (N : ℕ) (t : ℝ) : ℝ := sample (profile d.height d.coeff) N t

/-- Count a signed combination of two level profiles on the same grid. -/
theorem combination (s u : ℝ) {B : ℝ} (hb : 0 ≤ B)
    (test : ∀ N t, r < t → t ≤ 1 → s*d.grid N t + u*e.grid N t ≤ B) :
    s*d.area + u*e.area ≤ Real.log 5 * B := by
  let a := Sum.elim d.height e.height
  let c := Sum.elim (fun i => s * d.coeff i) (fun j => u * e.coeff j)
  have he (v : ℝ) : profile a c v =
      s * profile d.height d.coeff v + u * profile e.height e.coeff v := by
    simp only [profile,a,c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_left_comm]
  have h₀ : ∀ i, 0 ≤ a i := by rintro (i|j); exact d.nn i; exact e.nn j
  have h₁ : ∀ i, a i ≤ 1 := by rintro (i|j); exact d.unit i; exact e.unit j
  have ht (N : ℕ) (t : ℝ) (hr : r < t) (ht : t ≤ 1) : sample (profile a c) N t ≤ B := by
    have hex : sample (profile a c) N t = s*d.grid N t + u*e.grid N t := by
      simp only [grid, sample, he, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    exact hex.le.trans (test N t hr ht)
  simpa only [area,a,c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_left_comm]
    using geometric a c h₀ h₁ hb ht

/-- The final averaging step in the width proposition. The first profile
is the longest-child function, the second is the sum of the bad-location
and owner charges. No sign hypothesis is needed on their atom coefficients. -/
theorem width_bound {P t₀ F D X : ℝ} (hp : d.area = P) (he : e.area ≤ F+D)
    (ht : 0 ≤ t₀) (hx : 0 ≤ X) (hf : 0 ≤ F)
    (grid_test : ∀ N t, r < t → t ≤ 1 →
      3/5 * (1-h/2) * d.grid N t ≤
        3/2*t₀ + 5*X + F/h + 3 * (3/5) * e.grid N t) :
    (1-h/2)*P ≤ 5 * Real.log 5 / 3 * (3/2*t₀ + 5*X + F/h) + 3*(F+D) := by
  have hb : 0 ≤ 3/2*t₀ + 5*X + F/h := by
    norm_num [h,div_eq_mul_inv]
    linarith only [ht,hx,hf]
  have hh := d.combination e (3/5*(1-h/2)) (-(3*(3/5))) hb
    (by intro N t h₁ h₂; linarith only [grid_test N t h₁ h₂])
  rw [hp] at hh
  linarith only [hh,he]

end Steps

/-- The two multiplicative constants used when consuming an owner list.
The index order runs downward from larger to smaller levels. -/
theorem previous_levels (t : ℝ) (i j : ℕ) :
    ∑ k ∈ range j, (1-r)*(t*r^(k+1)) - ∑ k ∈ range i, (1-r)*(t*r^(k+1)) =
      r*(t*r^i - t*r^j) := by
  have he (m : ℕ) : ∑ k ∈ range m, (1-r)*(t*r^(k+1)) = r*(t-t*r^m) := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [he,he]
  ring

/-- Incident weight at geometrically spaced levels in one row. -/
theorem incident {t p₀ : ℝ} (ht : 0 ≤ t) (k N : ℕ) (hle : t*r^k ≤ p₀) :
    ∑ m ∈ range N, (3/5)*(t*r^(k+m)) ≤ (3/4)*p₀ := by
  have he (M : ℕ) : ∑ m ∈ range M, (3/5)*(t*r^(k+m)) =
      (3/4)*(t*r^k - t*r^(k+M)) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, ← Nat.add_assoc, pow_succ]
      have hr : r = 1/5 := rfl
      generalize r^(k+m) = z
      rw [hr]
      ring
  rw [he]
  linarith only [hle,mul_nonneg ht (pow_pos r_pos (k+N)).le]

end ForestBCR.Geometric
end
