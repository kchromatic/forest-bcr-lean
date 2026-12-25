import ForestBCR.Geometric
import ForestBCR.Triples
import ForestBCR.Sweep

/-! # Third endpoints: finite witness estimates

This file assembles the geometric-grid argument. The combinatorial inputs
for one offset consist of matches, their mass bounds and excess cost, and
the map from comparison triples to the tested triples. Each comparison
may use its own connection.
-/

noncomputable section
namespace ForestBCR.Width
open Params Finset
open scoped Classical

variable {I W T D : Type*} [Fintype I] [Fintype W] [LinearOrder T]

theorem local_profit {l z H left right debt cost extra post bad D₀ : ℝ}
    (rank : 2*(left+right+l-H) ≤ debt)
    (connection : cost ≤ 2*H + 2*D₀ + post + l+z+bad+D₀+extra)
    (loss : 2*(2*H-left-right)+post ≤ 2*bad) :
    l-z-3*(bad+D₀)-extra ≤ debt-cost := by
  linarith only [rank,connection,loss]

/-- At one location subtract a common allowance only once. -/
theorem deficit {c F : ℝ} (hc : 0 ≤ c) (hF : 0 ≤ F) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ F+c) :
    ∑ i, max (a i-c) 0 ≤ F := by
  by_cases h : ∃ i, c ≤ a i
  · obtain ⟨i,hi⟩ := h
    have hu : ∑ j ∈ univ.erase i, max (a j-c) 0 ≤ ∑ j ∈ univ.erase i, a j :=
      sum_le_sum fun j _ => max_le (sub_le_self _ hc) (ha _)
    rw [← add_sum_erase _ _ (mem_univ i),max_eq_left (sub_nonneg.mpr hi)]
    rw [← add_sum_erase _ _ (mem_univ i)] at hs
    linarith only [hu,hs]
  · have hh (i : I) : max (a i-c) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (not_le.mp (fun he => h ⟨i,he⟩)).le)
    simpa only [hh,sum_const_zero] using hF

/-- Enough capacity for both lists after processing previous levels. -/
theorem available {u base service δ consumed unmatched : ℝ}
    (hu : 0 ≤ u) (hs : u ≤ service) (hd : 0 ≤ δ)
    (hm : unmatched ≤ base/5 + δ)
    (hc : consumed ≤ (u-base)/5) :
    3/5*u - δ ≤ 4/5*u - unmatched - consumed ∧
    max (3/5*u - δ) 0 ≤ service - base/5 - consumed := by
  exact ⟨by linarith, max_le (by linarith) (by linarith)⟩

/-- A fixed grid over all rows. Costs in err are the sum of the owner's
separating-root duration and the time of bad locations at this level. -/
structure Grid (I : Type*) where
  level : I → ℝ
  length : I → ℝ
  err : I → ℝ
  nn : ∀ i, 0 ≤ length i
  err_nn : ∀ i, 0 ≤ err i

namespace Grid
variable (d : Grid I)
def work := ∑ i, d.level i * d.length i
def penalty := ∑ i, d.level i * d.err i
def loss (δ : I → ℝ) := ∑ i, δ i * d.length i

/-- A collection of comparison pieces for one offset, charged at the
actual profits of their connections. -/
structure Sample (d : Grid I) (W : Type*) [Fintype W] (trial : Triples.Trial T D)
    (tests : Finset T) (X u : ℝ) (δ : I → ℝ) where
  idx : W → I
  test : W → T
  mass : W → ℝ
  profit : W → ℝ
  extra : W → ℝ
  available : ∀ w, test w ∈ tests
  nn : ∀ w, 0 ≤ mass w
  deficit_nn : ∀ i, 0 ≤ δ i
  upper : ∀ i, ∑ w with idx w = i, mass w ≤ 3/5*d.level i
  lower : ∀ i, 3/5*d.level i - δ i ≤ ∑ w with idx w = i, mass w
  bound : ∀ w, (1-u) * d.length (idx w) - 3*d.err (idx w) - extra w ≤ profit w
  price : ∀ w, profit w ≤ trial.score (test w)
  load : ∀ k, ∑ w with trial.uses (test w) k, mass w ≤ 3/4
  excess : ∑ w, mass w * extra w ≤ 5*X

variable {d} {trial : Triples.Trial T D} {tests : Finset T} {X u : ℝ} {δ : I → ℝ}

omit [Fintype I] [LinearOrder T] in
theorem Sample.level_bound (f : Sample d W trial tests X u δ) (hu : 0 ≤ u) (hu' : u ≤ 1) (i : I) :
    3/5 * (1-u) * (d.level i * d.length i) -
      3 * (3/5) * (d.level i * d.err i) - δ i*d.length i ≤
      ∑ w with f.idx w = i, f.mass w * ((1-u)*d.length i - 3*d.err i) := by
  rw [← sum_mul]
  have h₀ := mul_le_mul_of_nonneg_right (f.lower i)
    (mul_nonneg (sub_nonneg.mpr hu') (d.nn i))
  have h₁ := mul_le_mul_of_nonneg_right (f.upper i) (d.err_nn i)
  have h₂ := mul_nonneg hu (mul_nonneg (f.deficit_nn i) (d.nn i))
  linarith only [h₀,h₁,h₂]

theorem Sample.offset (f : Sample d W trial tests X u δ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {t : ℝ} (htrial : ∑ i ∈ trial.greedy tests.card tests, trial.score i ≤ t) :
    3/5 * (1-u) * d.work ≤ 3/2*t + 5*X + 3 * (3/5) * d.penalty + d.loss δ := by
  have ht := trial.triple_selection tests (by norm_num : (0:ℝ) ≤ 3/4) f.test f.available
    f.mass f.profit f.nn f.price f.load htrial
  have hupp : ∑ w, f.mass w * ((1-u)*d.length (f.idx w) - 3*d.err (f.idx w)) ≤
      ∑ w, f.mass w * f.profit w + ∑ w, f.mass w * f.extra w := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (f.bound w)) (f.nn w)
  rw [← sum_fiberwise univ f.idx (fun w => f.mass w * ((1-u)*d.length (f.idx w) -
      3*d.err (f.idx w)))] at hupp
  have he := sum_le_sum (s:=univ) (fun i _ => f.level_bound hu hu' i)
  have hh : ∑ i, ∑ w with f.idx w = i, f.mass w * ((1-u)*d.length i - 3*d.err i) ≤
      ∑ w, f.mass w * f.profit w + ∑ w, f.mass w * f.extra w := by
    refine le_trans (le_of_eq ?_) hupp
    refine sum_congr rfl fun i _ => sum_congr rfl fun w hw => ?_
    rw [(mem_filter.mp hw).2]
  simp only [sum_sub_distrib,← mul_sum] at he
  unfold work penalty loss
  linarith only [he.trans hh,ht,f.excess]

theorem averaged (s : Sweep h) (δ : ℕ → I → ℝ)
    {F t X : ℝ} (htrial : ∑ i ∈ trial.greedy tests.card tests, trial.score i ≤ t)
    (samples : ∀ i ∈ range s.n, Nonempty (Sample d W trial tests X (s.u i) (δ i)))
    (hcost : ∑ i ∈ range s.n, s.width i * d.loss (δ i) ≤ F) :
    3/5 * (1-h/2) * d.work ≤ 3/2*t + 5*X + F/h + 3*(3/5)*d.penalty := by
  have hu (i : ℕ) (hi : i ∈ range s.n) :
      3/5*d.work + (-(3/5)*d.work)*s.u i ≤
        (3/2*t + 5*X + 3 * (3/5) * d.penalty) + d.loss (δ i) := by
    obtain ⟨f⟩ := samples i hi
    have h₀ := s.inside hi
    have h₁ : s.u i ≤ 1 := h₀.2.le.trans (by norm_num [h])
    linarith only [f.offset h₀.1.le h₁ htrial]
  have he := s.average (by norm_num [h]) (fun i => d.loss (δ i)) hu hcost
  linarith only [he]

end Grid

/-- Combining the two averages. The sets of level occurrences and matching
pieces may vary with the geometric shift and the number of retained levels.
All comparisons use one fixed greedy trial. -/
theorem width {J : Type*} [Fintype J] (d : Geometric.Steps I) (e : Geometric.Steps J)
    (trial : Triples.Trial T D) (tests : Finset T) {P t F D₀ X : ℝ}
    (hp : d.area = P) (he : e.area ≤ F+D₀)
    (ht : 0 ≤ t) (hx : 0 ≤ X) (hf : 0 ≤ F)
    (htrial : ∑ i ∈ trial.greedy tests.card tests, trial.score i ≤ t)
    (grids : ∀ N u, Geometric.r < u → u ≤ 1 →
      ∃ (I₀ W₀ : Type) (_ : Fintype I₀) (_ : Fintype W₀) (z : Grid I₀) (s : Sweep h)
        (δ : ℕ → I₀ → ℝ),
        z.work = d.grid N u ∧ z.penalty ≤ e.grid N u ∧
        (∀ i ∈ range s.n, Nonempty (Grid.Sample z W₀ trial tests X (s.u i) (δ i))) ∧
        ∑ i ∈ range s.n, s.width i * z.loss (δ i) ≤ F) :
    (1-h/2)*P ≤ 5 * Real.log 5 / 3 * (3/2*t + 5*X + F/h) + 3*(F+D₀) := by
  apply d.width_bound e hp he ht hx hf
  intro N u h₀ h₁
  obtain ⟨I₀,W₀,fi,fw,z,s,δ,hz,hp',hs,hc⟩ := grids N u h₀ h₁
  rw [← hz]
  linarith only [Grid.averaged s δ htrial hs hc,hp']

end ForestBCR.Width
end
