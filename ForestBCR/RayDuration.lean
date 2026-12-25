import ForestBCR.Overlap
import ForestBCR.Groups

/-!
# Combining the ray estimates

The common offset is chosen on a finite partition by comparing one-sided
endpoint scores. The ray estimate below connects four bounds proved from
their finite data: shortcut charges, overlap multiplicities, collisions
among selected groups, and the two comparisons for the winning children.
The input relations identify the same token masses in those calculations.
-/

noncomputable section
namespace ForestBCR.Ray
open Params Finset Restoration
open scoped Classical

structure Windows where
  n : ℕ
  cut : ℕ → ℝ
  loss : ℕ → ℝ
  start : cut 0 = 0
  stop : cut n = ε
  ordered : ∀ i < n, cut i ≤ cut (i+1)

namespace Windows
variable (d : Windows)

def width (i : ℕ) := d.cut (i+1) - d.cut i
def integral : ℝ := ∑ i ∈ range d.n, d.width i * d.loss i
def objective (T : ℝ) (i : ℕ) : ℝ := d.cut i * T + 2 * d.loss i

theorem lengths : ∑ i ∈ range d.n, d.width i = ε := by
  rw [show (∑ i ∈ range d.n, d.width i) = d.cut d.n - d.cut 0 from sum_range_sub d.cut d.n,
    d.start,d.stop,sub_zero]

theorem firstMoment : ∑ i ∈ range d.n, d.width i * d.cut i ≤ ε^2 / 2 := by
  calc
    _ ≤ ∑ i ∈ range d.n, (d.cut (i+1)^2 - d.cut i^2) * (1/2) := by
      refine sum_le_sum fun i _ => ?_
      unfold width
      linarith only [sq_nonneg (d.cut (i+1) - d.cut i)]
    _ = _ := by
      rw [← sum_mul, sum_range_sub (fun i => d.cut i ^ 2), d.start,d.stop]
      ring

theorem nonempty : (range d.n).Nonempty := by
  have hn : d.n ≠ 0 := by
    intro h
    have hh := d.stop
    rw [h,d.start] at hh
    norm_num [ε] at hh
  exact ⟨0,mem_range.mpr (Nat.pos_of_ne_zero hn)⟩

def optimum (T : ℝ) : ℕ := ((range d.n).exists_min_image (d.objective T) d.nonempty).choose

theorem average {T : ℝ} (hT : 0 ≤ T) :
    d.objective T (d.optimum T) ≤ ε/2*T + 2*(d.integral / ε) := by
  have hm := ((range d.n).exists_min_image (d.objective T) d.nonempty).choose_spec
  have h₁ : ε * d.objective T (d.optimum T) ≤
      (∑ i ∈ range d.n, d.width i * d.cut i) * T + 2 * d.integral := by
    conv_lhs => lhs; rw [← d.lengths]
    rw [sum_mul, sum_mul, integral, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hn : 0 ≤ d.width i := sub_nonneg.mpr (d.ordered i (mem_range.mp hi))
    have hb : d.width i * d.objective T (d.optimum T) ≤
        d.width i * d.objective T i := mul_le_mul_of_nonneg_left (hm.2 i hi) hn
    refine hb.trans_eq ?_
    unfold objective
    ring
  have h₂ := mul_le_mul_of_nonneg_right d.firstMoment hT
  norm_num [ε,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
end Windows

/-- Winners. The coefficient 5 for excess is obtained by combining
the two comparisons in the ratio 4 to 1. -/
theorem winners {z H w V E M : ℝ} (hroot : A*z ≤ w+H+E)
    (htriple : 2*H ≤ w+M) (hwalk : w ≤ a*z+V) :
    2*(z-H) ≤ 4*E+M+5*V := by
  norm_num [A,a,ε] at hroot hwalk
  linarith only [hroot,htriple,hwalk]

/-- Aggregated token statistics. Full and partial masses are disjoint.
The missed-length budget on full walks is used for *both* windows and
initial segments. -/
structure Tokens (J T : Type*) [LinearOrder J] where
  v : T → Token J
  mass : T → ℝ
  nn : ∀ t, 0 ≤ mass t

namespace Tokens
variable {J T : Type*} [LinearOrder J] [Fintype T]
variable (d : Tokens J T)

def duration : ℝ := ∑ i, d.mass i * (d.v i).l
def fullLength : ℝ := ∑ i, if (d.v i).full then d.mass i * (d.v i).l else 0
def shortLength : ℝ := ∑ i, if (d.v i).full then 0 else d.mass i * (d.v i).l
def excess : ℝ := ∑ i, if (d.v i).full then d.mass i * (d.v i).v else 0
def missed : ℝ := ∑ i, if (d.v i).full then d.mass i * (d.v i).missed else 0
def uncovered : ℝ := ∑ i, if (d.v i).full then 0 else d.mass i * ((1-(d.v i).t) * (d.v i).l)
def charge : ℝ := ∑ i, d.mass i * (d.v i).charge

theorem full_nn : 0 ≤ d.fullLength := by
  exact sum_nonneg fun i _ => by split; exact mul_nonneg (d.nn _) (d.v i).pos.le; exact le_rfl

theorem duration_split : d.duration = d.fullLength + d.shortLength := by
  rw [duration,fullLength,shortLength,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem charge_eq :
    d.charge = Λ*d.excess + Kstar*d.missed + U*d.shortLength + Kstar*d.uncovered := by
  simp only [charge,excess,missed,shortLength,uncovered,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (d.v i).full
  · simp only [Token.charge, ite_eq_left h]; ring
  · simp only [Token.charge, ite_eq_right h]; ring

end Tokens


/-- Eliminate full/partial choices, misses, the offset, and the winner
deficit from the inequalities supplied by the preceding constructions. -/
theorem aggregate
    {t F L D P X T Tf Tp V I Tail Ic Ip R Def Us Opt Cost Charge Earn : ℝ}
    (hv : 0 ≤ V) (hc : 0 ≤ Ic) (hi : Ip + Ic ≤ I)
    (ht : T = Tf+Tp)
    (hrest : Λ*V + Kstar*I + U*Tp + Kstar*Tail = Charge)
    (hcharge : Charge ≤ y*T + Q*X)
    (howner : Cost ≤ 2*(1+μ)*(D+F) + 2*((g:ℝ)+1)*X)
    (hport : R ≤ F + 2*μ*P/lam^(g-1) + L + Tail + Ip)
    (hfail : 2*Us ≤ Kstar*R + 2*Ic/ε + R₀*(Ω*Tf+V))
    (hoff : Opt ≤ ε/2*Tf+2*Us)
    (hwin : Def ≤ 4*(X+A*lam*P) + (2*D+2*F+2*X+6*t) + 5*V)
    (hraw : Tf - Opt - V - B'*Tp - Cost - Def ≤ Earn)
    (hscore : Earn ≤ t/α + 5*α*T + 4*lam*P) :
    χ*T ≤ t/α + 2*(1+μ)*(D+F) + (2*(g:ℝ)+2+Q)*X +
      (4*lam+2*Kstar*μ/lam^(g-1))*P + Kstar*(F+L) +
      4*(X+A*lam*P) + (2*D+2*F+2*X+6*t) := by
  have ha : cstar*T - Charge - Cost - Kstar * (F + 2*μ*P/lam^(g-1) + L) -
      4*(X + A*lam*P) - (2*D+2*F+2*X+6*t) ≤ Earn := by
    norm_num [Λ_eq,Kstar_eq,R₀_eq,U,cstar_eq,Ω,β,a,b,ε,A,B',g,lam,μ,div_eq_mul_inv]
      at hrest hport hfail hoff hwin hraw ⊢
    linarith only [hv,hc,hi,ht,hrest,hport,hfail,hoff,hwin,hraw]
  unfold χ
  norm_num [g,lam,μ,div_eq_mul_inv,Kstar_eq] at ha howner hscore ⊢
  linarith only [ha,hcharge,howner,hscore]

/-- Movable geometric data. Each relation refers either to a port measure,
a comparison with a particular packed path, a restored token, or an additive
group score. The free variables X and L are directed excess and deleted
duration. -/
structure Comparisons {J T D G S E : Type*} [LinearOrder J] [Fintype T]
    [DecidableEq D] [Fintype G] [Fintype S] [Fintype E]
    (v : Tokens J T) (u : Selection.Groups D G) (z : u.Slots S)
    (o : Overlap.Layout J T E) (off : Windows)
    (t F L Do P X : ℝ) (score : G → ℝ) where
  Ic : ℝ
  Ip : ℝ
  c_nn : 0 ≤ Ic
  disjoint : Ip + Ic ≤ v.missed
  dur_eq : z.T = v.duration
  v_nn : 0 ≤ v.excess
  full_eq : o.fullTerm = Ω * v.fullLength + v.excess
  volume : ∑ e, o.vol e ≤ F + 2*μ*P/lam^(g-1) + L + v.uncovered + Ip
  offsets : off.integral = o.total + Ic
  same : z.same ≤ 2 * lam * P
  owner : ℝ
  owners : owner ≤ 2*(1+μ)*(Do+F) + 2*((g:ℝ)+1)*X
  win : ℝ
  height : ℝ
  walk : ℝ
  root : A*win ≤ walk+height+(X+A*lam*P)
  triple : 2*height ≤ walk+(2*Do+2*F+2*X+6*t)
  kept : walk ≤ a*win+v.excess
  groups : v.fullLength - off.objective v.fullLength (off.optimum v.fullLength) -
    v.excess - B'*v.shortLength - owner - 2*(win-height) ≤ ∑ i, u.mass i * score i

/-- Section 9's duration conclusion from finite comparison data, the two
charge accounts, and an upper bound on the expected score attained by the
timed trial. -/
theorem duration {J T D G S E E₁ E₂ : Type*} [LinearOrder J] [Fintype T] [Fintype J]
    [DecidableEq D] [Fintype D] [Fintype G] [Fintype S] [Fintype E] [Fintype E₁] [Fintype E₂]
    {v : Tokens J T} {u : Selection.Groups D G} {z : u.Slots S}
    {o : Overlap.Layout J T E} {off : Windows} {t F L Do P X : ℝ} {score : G → ℝ}
    (c : Comparisons v u z o off t F L Do P X score)
    (first : Account J T E₁ pT v.mass (fun i => (v.v i).wT))
    (second : Account J T E₂ pF v.mass (fun i => (v.v i).wF))
    (hfirst : ∑ e, first.c e ≤ X) (hsecond : ∑ e, second.c e ≤ X)
    (htrial : u.law.exp (z.score score) ≤ t) :
    χ * v.duration ≤ t / α + 2 * (1 + μ) * (Do + F) + (2 * (g : ℝ) + 2 + Q) * X +
      (4 * lam + 2 * Kstar * μ / lam ^ (g - 1)) * P + Kstar * (F + L) +
      4 * (X + A * lam * P) + (2 * Do + 2 * F + 2 * X + 6 * t) := by
  have hr := restoration v.v v.mass v.nn first second hfirst hsecond
  have hh : ε * (off.integral / ε) = o.total + c.Ic := by
    rw [mul_div_cancel₀ _ (by norm_num [ε] : ε ≠ 0),c.offsets]
  have hf := o.failures c.volume hh
  rw [c.full_eq] at hf
  have hscore := (z.repeat_bound score c.same).trans htrial
  rw [c.dur_eq] at hscore
  refine aggregate c.v_nn c.c_nn c.disjoint v.duration_split v.charge_eq.symm hr
    c.owners le_rfl hf (off.average v.full_nn) (winners c.root c.triple c.kept) c.groups ?_
  norm_num [α,div_eq_mul_inv] at hscore ⊢
  linarith only [hscore]

end ForestBCR.Ray
end
