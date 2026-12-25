import ForestBCR.Blocks

/-!
# Center selection (Section 4)

The lists are independent, with at most one center on each list chosen.
We calculate the expectation of the *actual* maximum by a sum over distinct
positive gain thresholds. The comparison weights are used only for the lower
bound, so the derandomization need not know these weights.
-/

noncomputable section
namespace ForestBCR.Selection
open Finset Params
open scoped Classical

namespace Levels

def highest (S : Finset ℝ) : ℝ := (insert 0 S).max' (insert_nonempty _ _)
def width (S : Finset ℝ) (t : ℝ) : ℝ := t - highest (S.filter (· < t))

theorem highest_nn (S : Finset ℝ) : 0 ≤ highest S := le_max' _ _ (mem_insert_self _ _)
theorem highest_le {S : Finset ℝ} {y : ℝ} (hy : 0 ≤ y) (h : ∀ t ∈ S, t ≤ y) :
    highest S ≤ y := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with he|hs
  · exact he.symm ▸ hy
  · exact h t hs

theorem width_nn {t : ℝ} (ht : 0 ≤ t) (S : Finset ℝ) : 0 ≤ width S t :=
  sub_nonneg.mpr (highest_le ht (fun _ hx => (mem_filter.mp hx).2.le))

theorem sum_width (S : Finset ℝ) (hp : ∀ t ∈ S, 0 < t) :
    ∑ t ∈ S, width S t = highest S := by
  induction S using Finset.induction_on_max with
  | empty => simp [highest]
  | insert x S h ih =>
    have hn : x ∉ S := fun hs => lt_irrefl _ (h x hs)
    have hx : 0 ≤ x := (hp x (mem_insert_self x S)).le
    have hh : highest (insert x S) = x := by
      refine le_antisymm (highest_le hx ?_) (le_max' _ _ (mem_insert_of_mem (mem_insert_self _ _)))
      intro t ht
      rcases mem_insert.mp ht with he|hs
      · exact he.le
      · exact (h _ hs).le
    have hw : width (insert x S) x = x - highest S := by
      rw [width,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem h]
    have hs : ∑ t ∈ S, width (insert x S) t = ∑ t ∈ S, width S t := by
      refine sum_congr rfl fun t ht => ?_
      rw [width,filter_insert,ite_eq_right (not_lt.mpr (h _ ht).le)]
      rfl
    rw [hh,sum_insert hn,hw,hs,ih (fun t ht => hp t (mem_insert_of_mem ht)),sub_add_cancel]

theorem layers (S : Finset ℝ) (hp : ∀ t ∈ S, 0 < t) {y : ℝ} (hy : y = 0 ∨ y ∈ S) :
    y = ∑ t ∈ S, width S t * (if t ≤ y then 1 else 0) := by
  let T := S.filter (· ≤ y)
  have he : highest T = y := by
    refine le_antisymm (highest_le (by
      rcases hy with h|h
      · exact h.ge
      · exact (hp _ h).le) (fun _ ht => (mem_filter.mp ht).2)) ?_
    rcases hy with h|h
    · exact h.le.trans (highest_nn T)
    · have hmem : y ∈ T := mem_filter.mpr ⟨h,le_rfl⟩
      exact le_max' (insert 0 T) y (mem_insert_of_mem hmem)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  refine Eq.trans he.symm ?_
  rw [← sum_width T (fun _ ht => hp _ (mem_filter.mp ht).1)]
  refine sum_congr rfl fun t ht => ?_
  have hty := (mem_filter.mp ht).2
  have hh : T.filter (· < t) = S.filter (· < t) := by
    ext x
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hty⟩,h.2⟩⟩
  rw [width,hh]
  rfl

end Levels

variable {D X : Type*} [Fintype X] [DecidableEq D] [Fintype D]

/-- One finite list per demand. All unused alternatives may be given
weight zero. -/
structure Centers (D X : Type*) [Fintype X] where
  wt : D → X → ℝ
  nn : ∀ i c, 0 ≤ wt i c
  total : ∀ i, ∑ c, wt i c ≤ 1

/-- A list law with a null outcome. -/
def lists (w : D → X → ℝ) (hn : ∀ i x, 0 ≤ w i x) (ht : ∀ i, ∑ x, w i x ≤ 1) :
    Law D (Option X) where
  wt i x := match x with
    | none => 1 - ∑ c, w i c
    | some c => w i c
  nn i x := by cases x with
    | none => exact sub_nonneg.mpr (ht i)
    | some c => exact hn i c
  total i := by rw [Fintype.sum_option]; exact sub_add_cancel _ _

namespace Centers

variable (d : Centers D X)

def choose : Law D (Option X) :=
  lists (fun i x => p*d.wt i x) (fun i x => mul_nonneg (by norm_num [p]) (d.nn i x))
    (fun i => by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (d.total i) (by norm_num [p] : 0 ≤ p)).trans
        (by norm_num [p]))

omit [Fintype D] [DecidableEq D] in
theorem idle (i : D) : 1 - p ≤ d.choose.wt i none := by
  change _ ≤ 1 - ∑ x, p*d.wt i x
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (d.total i) (by norm_num [p] : 0 ≤ p)]

end Centers

/-- Upper bound on the chance of no hit. This proves the two-term
inclusion-exclusion estimate without introducing auxiliary random coins. -/
theorem no_hit {D : Type*} (S : Finset D) (v : D → ℝ)
    (hn : ∀ i, 0 ≤ v i) (hl : ∀ i, v i ≤ 1) :
    ∏ i ∈ S, (1 - v i) ≤ 1 - (∑ i ∈ S, v i) + (∑ i ∈ S, v i)^2 / 2 := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hl i))
    have hh := mul_nonneg (hn i) (sq_nonneg (∑ i ∈ S, v i))
    linarith only [h,hh,sq_nonneg (v i)]


namespace Attach

/- Raw gains may be negative. The option of doing nothing contributes
zero, and choosing a center on one's own list excludes all attachments. -/
variable (a₀ : D) (G : D → X → ℝ)
def value (i : D) : Option X → ℝ
  | none => 0
  | some x => max (G i x) 0

def best (s : D → Option X) : ℝ :=
  if s a₀ = none then Levels.highest (univ.image (fun i => value G i (s i))) else 0

def levels : Finset ℝ :=
  (univ.image (fun ix : D × X => G ix.1 ix.2)).filter (0 < ·)

omit [DecidableEq D] in
theorem level_pos {t : ℝ} (ht : t ∈ levels G) : 0 < t := (mem_filter.mp ht).2

omit [DecidableEq D] in
theorem level (i : D) (x : Option X) : value G i x = 0 ∨ value G i x ∈ levels G := by
  cases x with
  | none => exact Or.inl rfl
  | some c =>
    rcases le_or_gt (G i c) 0 with h|h
    · exact Or.inl (max_eq_right h)
    · rw [value, max_eq_left h.le]
      exact Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨(i,c),mem_univ _,rfl⟩,h⟩)

def event (t : ℝ) (s : D → Option X) : ℝ :=
  if s a₀ = none ∧ (∃ i, t ≤ value G i (s i)) then 1 else 0

omit [DecidableEq D] in
theorem expand (s : D → Option X) :
    best a₀ G s = ∑ t ∈ levels G, Levels.width (levels G) t * event a₀ G t s := by
  by_cases hu : s a₀ = none
  · let S := univ.image (fun i => value G i (s i))
    have hb : best a₀ G s = Levels.highest S := by rw [best,ite_eq_left hu]
    have hm : Levels.highest S ∈ insert 0 S := max'_mem _ _
    have hl : Levels.highest S = 0 ∨ Levels.highest S ∈ levels G := by
      rcases mem_insert.mp hm with he|hs
      · exact Or.inl he
      obtain ⟨i,_,hi⟩ := mem_image.mp hs
      rw [← hi]
      exact level G i _
    rw [hb]
    refine Eq.trans (Levels.layers _ (fun _ ht => level_pos G ht) hl) ?_
    apply sum_congr rfl
    intro t ht
    have he : t ≤ Levels.highest S ↔ ∃ i, t ≤ value G i (s i) := by
      constructor
      · intro h
        rcases mem_insert.mp hm with h₀|hs
        · exact False.elim ((not_le.mpr (level_pos G ht)) (h.trans_eq h₀))
        obtain ⟨i,_,hi⟩ := mem_image.mp hs
        exact ⟨i,h.trans_eq hi.symm⟩
      · rintro ⟨i,hi⟩
        exact hi.trans (le_max' (insert 0 S) _
          (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    simp only [event,hu,true_and,he]
  · simp [best,event,hu]

variable (μ : Law D (Option X))

def pass (t : ℝ) (i : D) : ℝ := ∑ x, if t ≤ value G i x then μ.wt i x else 0

omit [Fintype D] [DecidableEq D] in
theorem pass_bounds (t : ℝ) (i : D) : 0 ≤ pass G μ t i ∧ pass G μ t i ≤ 1 := by
  unfold pass
  constructor
  · exact sum_nonneg (fun x _ => by split <;> simp [μ.nn])
  · rw [← μ.total i]
    exact sum_le_sum (fun x _ => by split <;> simp [μ.nn])

def hitProb (t : ℝ) : ℝ :=
  μ.wt a₀ none * (1 - ∏ i ∈ univ.erase a₀, (1 - pass G μ t i))

/-- The probability of an eligible chosen center above a threshold,
conditional on preserving the specified law for every row. -/
theorem event_exp {t : ℝ} (ht : 0 < t) :
    μ.exp (event a₀ G t) = hitProb a₀ G μ t := by
  let idle (x : Option X) : ℝ := if x = none then 1 else 0
  let miss (i : D) (x : Option X) : ℝ := if i=a₀ then idle x
    else if t ≤ value G i x then 0 else 1
  have he : event a₀ G t = fun s => idle (s a₀) - ∏ i, miss i (s i) := by
    funext s
    by_cases h : s a₀ = none
    · by_cases hx : ∃ i, t ≤ value G i (s i)
      · have hz : ∏ i, miss i (s i) = 0 := by
          obtain ⟨i,hi⟩ := hx
          have hne : i ≠ a₀ := by
            intro eq
            subst i
            rw [h,value] at hi
            exact (not_le.mpr ht) hi
          exact prod_eq_zero (mem_univ i) (by simp [miss,hne,hi])
        simp [event,h,hx,hz,idle]
      · have ho : ∏ i, miss i (s i) = 1 := by
          apply prod_eq_one
          intro i _
          by_cases hi : i=a₀
          · simp [miss,hi,idle,h]
          · simp [miss,hi,show ¬t ≤ value G i (s i) from fun he => hx ⟨i,he⟩]
        simp [event,h,hx,ho,idle]
    · have hz : ∏ i, miss i (s i) = 0 :=
        prod_eq_zero (mem_univ a₀) (by simp [miss,h,idle])
      simp [event,h,hz,idle]
  have hi : ∑ x, μ.wt a₀ x * idle x = μ.wt a₀ none := by simp [idle]
  have hm : ∑ x, μ.wt a₀ x * miss a₀ x = μ.wt a₀ none := by simpa [miss] using hi
  have hr : ∏ i ∈ univ.erase a₀, (∑ x, μ.wt i x * miss i x) =
      ∏ i ∈ univ.erase a₀, (1-pass G μ t i) := by
    refine prod_congr rfl fun i hi' => ?_
    have hne := (mem_erase.mp hi').1
    rw [pass,← μ.total i,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hxt : t ≤ value G i x <;> simp [miss,hne,hxt]
  rw [he,μ.exp_sub,μ.exp_block,μ.exp_prod,hi,← mul_prod_erase _ _ (mem_univ a₀),hm,hr]
  unfold hitProb
  ring

/-- Exact, finite threshold formula, still valid after any list has been
fixed. The number of thresholds is at most the number of options. -/
theorem best_exp :
    μ.exp (best a₀ G) = ∑ t ∈ levels G, Levels.width (levels G) t * hitProb a₀ G μ t := by
  rw [funext (expand a₀ G),μ.exp_sum]
  exact sum_congr rfl fun t ht => by rw [μ.exp_mul,event_exp _ _ _ (level_pos G ht)]


variable {d : Centers D X} {a₀ : D}

/-- Comparison mass for one attachment. The sums exclude the attaching
demand and weights on that list are irrelevant. -/
structure Witness (d : Centers D X) (a₀ : D) where
  m : D → X → ℝ
  nn : ∀ i x, 0 ≤ m i x
  cap : ∀ i x, m i x ≤ d.wt i x
  total : ∑ i ∈ univ.erase a₀, ∑ x, m i x ≤ 1

variable (w : Witness d a₀)

def levelMass (t : ℝ) (i : D) : ℝ :=
  ∑ x : X, w.m i x * (if t ≤ value G i (some x) then 1 else 0)

theorem mass_bounds (t : ℝ) (i : D) :
    0 ≤ levelMass G w t i ∧ levelMass G w t i ≤ ∑ x, w.m i x := by
  constructor
  · exact sum_nonneg fun x _ => by split <;> simp [w.nn]
  · exact sum_le_sum fun x _ => by split <;> simp [w.nn]

theorem pass_lower (t : ℝ) (i : D) :
    p * levelMass G w t i ≤ pass G d.choose t i := by
  rw [pass,Fintype.sum_option,levelMass,mul_sum]
  refine le_add_of_nonneg_of_le ?_ ?_
  · split
    · exact d.choose.nn _ _
    · exact le_rfl
  · apply sum_le_sum
    intro x _
    split
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (w.cap i x) (by norm_num [p])
    · simp

theorem hit_lower (t : ℝ) :
    q * (∑ i ∈ univ.erase a₀, levelMass G w t i) ≤ hitProb a₀ G d.choose t := by
  let S := univ.erase a₀
  let M := ∑ i ∈ S, levelMass G w t i
  let v (i : D) := p * levelMass G w t i
  let Q₀ := ∏ i ∈ S, (1 - pass G d.choose t i)
  have hp : 0 ≤ p := by norm_num [p]
  have hM : 0 ≤ M := sum_nonneg fun i _ => (mass_bounds G w t i).1
  have hM₁ : M ≤ 1 := (sum_le_sum (s:=S) (fun i _ => (mass_bounds G w t i).2)).trans w.total
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg hp (mass_bounds G w t i).1
  have hv' : ∀ i, v i ≤ 1 := fun i =>
    (pass_lower G w t i).trans (pass_bounds G d.choose t i).2
  have he : ∑ i ∈ S, v i = p * M := (mul_sum S (levelMass G w t) p).symm
  have hq : Q₀ ≤ ∏ i ∈ S, (1 - v i) := by
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact sub_nonneg.mpr (pass_bounds G d.choose t i).2
    · exact sub_le_sub_left (pass_lower G w t i) _
  have hn := hq.trans (no_hit S v hv hv')
  rw [he] at hn
  have hb : p * (1-p/2) * M ≤ 1 - Q₀ := by
    have hu := mul_nonneg (sq_nonneg p) (mul_nonneg hM (sub_nonneg.mpr hM₁))
    linarith only [hn,hu]
  change q * M ≤ d.choose.wt a₀ none * (1-Q₀)
  calc
    _ = (1-p) * (p * (1-p/2) * M) := by unfold q; ring
    _ ≤ _ := mul_le_mul (d.idle a₀) hb
      (mul_nonneg (by norm_num [p]) hM) (d.choose.nn _ _)

/-- Threshold expansion for the comparison mass. -/
theorem witness_expand :
    ∑ i ∈ univ.erase a₀, ∑ x, w.m i x * max (G i x) 0 =
      ∑ t ∈ levels G, Levels.width (levels G) t *
        (∑ i ∈ univ.erase a₀, levelMass G w t i) := by
  simp only [levelMass,mul_sum]
  rw [sum_comm (s := levels G)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := levels G)]
  refine sum_congr rfl fun x _ => ?_
  have he := Levels.layers _ (fun t ht => level_pos G ht) (level G i (some x))
  calc
    _ = w.m i x * value G i (some x) := rfl
    _ = _ := by
      conv_lhs => rhs; rw [he]
      simp only [mul_sum,mul_left_comm]

/-- Attachment guarantee in Lemma 4.1 (Center selection). -/
theorem lower :
    q * (∑ i ∈ univ.erase a₀, ∑ x, w.m i x * max (G i x) 0) ≤
      d.choose.exp (best a₀ G) := by
  rw [best_exp,witness_expand G w,mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hit_lower G w t)
    (Levels.width_nn (level_pos G ht).le _)

end Attach

namespace Centers
variable {I : Type*} [Fintype I] (v : D → X → ℝ) (a₀ : I → D) (G : I → D → X → ℝ)

def fixed (i : D) : Option X → ℝ
  | none => 0
  | some x => v i x

def score (s : D → Option X) : ℝ :=
  (∑ i, fixed v i (s i)) + ∑ j, Attach.best (a₀ j) (G j) s

/-- Exact score formula applies to the original law and to every
conditional law in the iteration. -/
theorem expected (ν : Law D (Option X)) :
    ν.exp (score v a₀ G) =
      (∑ i, ∑ x, ν.wt i (some x) * v i x) +
        ∑ j, ∑ t ∈ Attach.levels (G j),
          Levels.width (Attach.levels (G j)) t * Attach.hitProb (a₀ j) (G j) ν t := by
  unfold score
  rw [ν.exp_add,ν.exp_sum,ν.exp_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by
      rw [ν.exp_block,Fintype.sum_option]
      simp [fixed]
  · exact sum_congr rfl fun j _ => Attach.best_exp _ _ _

/-- One selection attains the full expected score. All witness weight
systems are compared to this same selection, after it has been fixed. -/
theorem select (d : Centers D X) :
    ∃ s : D → Option X, (∀ i, 0 < d.choose.wt i (s i)) ∧
      d.choose.exp (score v a₀ G) ≤ score v a₀ G s ∧
      ∀ w : (j : I) → Attach.Witness d (a₀ j),
      (∑ i, ∑ x, p * d.wt i x * v i x) +
        (∑ j, q * (∑ i ∈ univ.erase (a₀ j), ∑ x,
          (w j).m i x * max (G j i x) 0)) ≤ score v a₀ G s := by
  obtain ⟨s,hp,hs⟩ := d.choose.attain (score v a₀ G)
  refine ⟨s,hp,hs,?_⟩
  intro w
  refine le_trans ?_ hs
  rw [expected]
  apply add_le_add
  · exact le_rfl
  · exact sum_le_sum fun j _ => by
      rw [← Attach.best_exp]
      exact Attach.lower _ (w j)

end Centers
end ForestBCR.Selection
end
