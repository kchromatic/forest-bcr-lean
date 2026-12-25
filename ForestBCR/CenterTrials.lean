import ForestBCR.Centers
import ForestBCR.Sweep

/-! # The two center trials

We use the same deterministic center selection in both comparisons. A
witness associates mass to each link but never enters the formula for
the algorithm's score. Separate witnesses may be used for every offset
of a finite sweep.
-/

noncomputable section
namespace ForestBCR.CenterTrials
open Selection Params Finset
open scoped Classical

variable {D X I W : Type*} [Fintype D] [Fintype X] [DecidableEq D] [Fintype I] [Fintype W]

/-- Comparison with an attachment choice. A null alternative is useful
for a direct ending at the physical root. -/
structure Links (I W : Type*) [Fintype W] (cap gain : I → ℝ) where
  alt : W → Option I
  mass : W → ℝ
  nn : ∀ j, 0 ≤ mass j
  fit : ∀ i, ∑ j with alt j = some i, mass j ≤ cap i

namespace Links
variable {cap gain : I → ℝ} (f : Links I W cap gain)

theorem bound (v : W → ℝ)
    (hv : ∀ j, v j ≤ ((f.alt j).map (fun i => max (gain i) 0)).getD 0) :
    ∑ j, f.mass j * v j ≤ ∑ i, cap i * max (gain i) 0 := by
  let cost (a : Option I) := (a.map (fun i => max (gain i) 0)).getD 0
  calc
    _ ≤ ∑ j, f.mass j * cost (f.alt j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (f.nn j)
    _ = ∑ i : Option I, (∑ j with f.alt j = i, f.mass j) * cost i := by
      rw [← sum_fiberwise univ f.alt]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ ≤ _ := by
      rw [Fintype.sum_option, show cost none = 0 from rfl, mul_zero,zero_add]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (f.fit i) (le_max_right _ _)
end Links

/-- A fixed center trial, abstracting from which physical paths are used. -/
structure Trial (D X I : Type*) [Fintype X] where
  centers : Centers D X
  centerScore : D → X → ℝ
  attach : I → D
  gain : I → D → X → ℝ

namespace Trial
variable (d : Trial D X I)

def fixed : ℝ := ∑ i, ∑ x, d.centers.wt i x * d.centerScore i x
def predicted : ℝ := d.centers.choose.exp (Centers.score d.centerScore d.attach d.gain)
abbrev Weights := (j : I) → Attach.Witness d.centers (d.attach j)
def cap (w : d.Weights) (z : I × D × X) : ℝ :=
  if z.2.1 = d.attach z.1 then 0 else (w z.1).m z.2.1 z.2.2
def value (z : I × D × X) := d.gain z.1 z.2.1 z.2.2

theorem expectation (w : d.Weights) :
    p*d.fixed + q*(∑ z, d.cap w z * max (d.value z) 0) ≤ d.predicted := by
  have he : ∑ z, d.cap w z * max (d.value z) 0 =
      ∑ j, ∑ i ∈ univ.erase (d.attach j), ∑ x,
        (w j).m i x * max (d.gain j i x) 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (d.attach j))]
    have hzero : (∑ x, d.cap w (j,d.attach j,x) * max (d.value (j,d.attach j,x)) 0) = 0 := by
      simp [cap]
    rw [hzero,zero_add]
    refine sum_congr rfl fun i hi => ?_
    simp [cap,value,(mem_erase.mp hi).1]
  rw [he,predicted,Centers.expected,fixed,mul_sum,mul_sum]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by
        change p * (d.centers.wt i x * d.centerScore i x) = p * d.centers.wt i x * _
        rw [mul_assoc])
  · apply sum_le_sum
    intro j _
    rw [← Attach.best_exp]
    exact Attach.lower _ (w j)

theorem attain :
    ∃ s, (∀ i, 0 < d.centers.choose.wt i (s i)) ∧
      d.predicted ≤ Centers.score d.centerScore d.attach d.gain s :=
  d.centers.choose.attain _

theorem links (w : d.Weights) (f : Links (I × D × X) W (d.cap w) d.value)
    (v : W → ℝ)
    (hv : ∀ j, v j ≤ ((f.alt j).map (fun i => max (d.value i) 0)).getD 0) :
    p*d.fixed + q*(∑ j, f.mass j * v j) ≤ d.predicted :=
  (add_le_add_right (mul_le_mul_of_nonneg_left (f.bound v hv)
    (by norm_num [q,p] : 0 ≤ q)) _).trans (d.expectation w)

end Trial

/-- Weighted comparison for fixed center contributions. Unlike an attachment,
a chosen center can cost more than it saves. Its full mass must be accounted for. -/
structure Coupling (W : Type*) [Fintype W] (d : Trial D X I) where
  center : W → D × X
  mass : W → ℝ
  nn : ∀ i, 0 ≤ mass i
  marginal : ∀ j, ∑ i with center i = j, mass i = d.centers.wt j.1 j.2

namespace Coupling
variable {d : Trial D X I} (f : Coupling W d)
omit [Fintype I] in
theorem bound (v : W → ℝ)
    (hv : ∀ j, v j ≤ d.centerScore (f.center j).1 (f.center j).2) :
    ∑ j, f.mass j * v j ≤ d.fixed := by
  rw [← sum_fiberwise univ f.center]
  have he : d.fixed = ∑ z : D × X, d.centers.wt z.1 z.2 * d.centerScore z.1 z.2 :=
    (Fintype.sum_prod_type (fun z : D × X => d.centers.wt z.1 z.2 * d.centerScore z.1 z.2)).symm
  rw [he]
  refine sum_le_sum fun z _ => ?_
  rw [← f.marginal z,sum_mul]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (f.nn j)
  have hc := hv j
  rw [(mem_filter.mp hj).2] at hc
  exact hc
end Coupling


variable {W' : Type*} [Fintype W']

/-- Two comparisons at a suffix location. The same-demand pieces complete a
coupling. The other-demand pieces use each prospective center only up to the
mass of that center in the attachment. Both have an independent loss budget. -/
structure Suffix (W W' : Type*) [Fintype W] [Fintype W'] (d : Trial D X I)
    (D₀ C₀ u loss : ℝ) where
  own : Coupling W d
  w : d.Weights
  other : Links (I × D × X) W' (d.cap w) d.value
  sameLen : W → ℝ
  crossLen : W' → ℝ
  sameErr : W → ℝ
  crossErr : W' → ℝ
  nn : ∀ i, 0 ≤ sameLen i
  center : ∀ i, sameLen i - sameErr i ≤ d.centerScore (own.center i).1 (own.center i).2
  link : ∀ i, crossLen i - crossErr i ≤
    ((other.alt i).map (fun z => max (d.value z) 0)).getD 0
  matched : (1-h+u)*D₀ ≤ (∑ i, own.mass i * sameLen i) + (∑ i, other.mass i * crossLen i) + loss
  same : ∑ i, own.mass i * sameErr i ≤ C₀
  cross : ∑ i, other.mass i * crossErr i ≤ C₀

variable {d : Trial D X I}

theorem suffix_estimate {D₀ C₀ u loss : ℝ} (f : Suffix W W' d D₀ C₀ u loss) :
    (1-h+u)*D₀ ≤ d.predicted/q + (1+p/q)*C₀ + loss := by
  have hc := f.own.bound _ f.center
  have ht := d.links f.w f.other _ f.link
  have hm := f.matched
  have hn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (f.own.nn i) (f.nn i))
  simp only [mul_sub,sum_sub_distrib] at hc ht
  norm_num [p,q,h,div_eq_mul_inv] at ht hm ⊢
  linarith only [ht,hc,f.cross,f.same,hm,hn]

/-- The suffix estimate after a common relative offset is averaged. -/
theorem root {D₀ C₀ t F X₀ : ℝ} (s : Sweep h)
    (ht : d.predicted ≤ t) (hcost : C₀ ≤ 2*F+2*X₀)
    (loss : ℕ → ℝ) (hl : ∑ i ∈ range s.n, s.width i * loss i ≤ F)
    (parts : ∀ i ∈ range s.n, Nonempty (Suffix W W' d D₀ C₀ (s.u i) (loss i))) :
    (1-h/2)*D₀ ≤ t/q + F/h + 2*(1+p/q)*(F+X₀) := by
  have hc (i : ℕ) (hi : i ∈ range s.n) :
      (1-h)*D₀ + D₀*s.u i ≤ d.predicted/q + (1+p/q)*C₀ + loss i := by
    obtain ⟨f⟩ := parts i hi
    linarith only [suffix_estimate f]
  have ha := s.average (by norm_num [h]) loss hc hl
  norm_num [p,q,h,div_eq_mul_inv] at ha ⊢
  linarith only [ha,ht,hcost]

/-- A matched path. The continuation inequality is needed only if the
owner is shorter than the attaching label. -/
theorem matched_gain {l H u link drop deficit extra : ℝ}
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hd : 0 ≤ deficit)
    (hd' : A*l - deficit ≤ drop)
    (hpath : link ≤ (1+u)*l + extra)
    (hs : H < l → drop ≤ (1+u)*l+H) :
    (2*A-3-3*u)*l - 2*deficit - extra ≤ 2*min l H - link := by
  rcases le_or_gt l H with hh|hh
  · rw [min_eq_left hh]
    norm_num [A]
    linarith only [mul_nonneg hu hl,hd,hpath,hl]
  · rw [min_eq_right hh.le]
    linarith only [hd',hpath,hs hh]

theorem direct_gain {l u drop deficit extra : ℝ}
    (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ extra)
    (hd : A*l-deficit ≤ drop) (hstop : drop ≤ (1+u)*l) :
    (2*A-3-3*u)*l - 2*deficit - extra ≤ 0 := by
  linarith only [mul_nonneg hu hl,hl,he,hd,hstop]

/-- Surviving pieces at one exterior offset. The mass-weighted lost durations
come from port failures and discarded same-demand matches. -/
structure Exterior (W : Type*) [Fintype W] (d : Trial D X I) (G₀ P X₀ u loss : ℝ) where
  w : d.Weights
  links : Links (I × D × X) W (d.cap w) d.value
  length : W → ℝ
  gap : W → ℝ
  extra : W → ℝ
  gain : ∀ i, (2*A-3-3*u)*length i - 2*gap i - extra i ≤
    ((links.alt i).map (fun z => max (d.value z) 0)).getD 0
  available : G₀ - loss - 2*P ≤ ∑ i, links.mass i * length i
  deficits : ∑ i, links.mass i * gap i ≤ A*P + X₀
  excess : ∑ i, links.mass i * extra i ≤ X₀

theorem exterior_estimate {G₀ P X₀ u loss : ℝ}
    (hl : 0 ≤ loss) (hp : 0 ≤ P) (hu : 0 ≤ u) (hu' : u ≤ hG)
    (f : Exterior W d G₀ P X₀ u loss) :
    (2*A-3)*G₀ + (-3*G₀)*u ≤ (d.predicted - p*d.fixed)/q + 3*X₀ + 2*(A+1)*P + loss := by
  have hv := d.links f.w f.links _ f.gain
  have hh : ∑ i, f.links.mass i * ((2*A-3-3*u)*f.length i - 2*f.gap i - f.extra i) =
      (2*A-3-3*u) * (∑ i, f.links.mass i * f.length i) -
      2 * (∑ i, f.links.mass i * f.gap i) - ∑ i, f.links.mass i * f.extra i := by
    simp only [mul_sub,sum_sub_distrib,mul_sum,mul_left_comm]
  rw [hh] at hv
  have h₀ : 0 ≤ 2*A-3-3*u := by
    norm_num [A,hG] at hu' ⊢
    linarith only [hu']
  have h₁ : 2*A-3-3*u ≤ 1 := by norm_num [A]; linarith only [hu]
  have hs := mul_le_mul_of_nonneg_left f.available h₀
  have he := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ loss + 2*P by linarith only [hl,hp])
  norm_num [p,q,div_eq_mul_inv] at hv ⊢
  linarith only [hv,hs,he,f.deficits,f.excess]

theorem exterior {P D₀ G G₀ L t X₀ F : ℝ}
    (s : Sweep hG) (ht : d.predicted ≤ t)
    (howner : -(2*D₀+2*F+2*X₀) ≤ d.fixed) (hG₀ : G - L ≤ G₀)
    (hp : 0 ≤ P) (loss : ℕ → ℝ)
    (hn : ∀ i ∈ range s.n, 0 ≤ loss i)
    (hl : ∑ i ∈ range s.n, s.width i * loss i ≤ F+2*P)
    (parts : ∀ i ∈ range s.n, Nonempty (Exterior W d G₀ P X₀ (s.u i) (loss i))) :
    (2*A-3-3*hG/2)*(G-L) ≤ t/q + p/q*(2*D₀+2*F+2*X₀) +
    3*X₀ + 2*(A+1)*P + (F+2*P)/hG := by
  have hc (i : ℕ) (hi : i ∈ range s.n) :=
    exterior_estimate (hn i hi) hp (s.inside hi).1.le (s.inside hi).2.le (parts i hi).some
  have ha := s.average (by norm_num [hG]) loss hc hl
  norm_num [p,q,hG,A,div_eq_mul_inv] at ha ⊢
  linarith only [ha,ht,howner,hG₀]

end ForestBCR.CenterTrials
end
