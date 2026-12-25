import ForestBCR.Regions

/-!
# Restoration: containment, clipping, and capacity charging

Each scan runs on a finite subdivision. For containment we prove the tests at
*any* charged endpoint, so they also apply when the clipping point is interior
to a raw traversal. The finite family of cells for the charge calculation can
be any common refinement of the directed segments. The two runs may use
different refinements. Within a run, capacity is needed separately for each
label, with no simultaneous constraint on two different labels.
-/

noncomputable section
namespace ForestBCR.Restoration
open Params Finset
open scoped Classical

variable {J : Type*} [LinearOrder J]

namespace Prefix

variable (f : Prefix J) {m l : ℝ} (x : Contact m)

/-- The charged prefix satisfies both inequalities of the partial region.
The argument uses the result of the deterministic scan for this endpoint. -/
theorem first_contained {V : Finset J} {N : ℕ} (hV : V.card ≤ N)
    (hp : f.Packed (firstRule N) V)
    (he : f.drop = x.drop)
    (hd : x.dist ≤ f.rawCost) (hs : x.dist ≤ f.cost (firstRule N) V)
    (hstop : x.proj + f.discounted (firstRule N) V ≤ l) :
    x.Partial (γ N) l := by
  have hγ := γ_pos N
  have hlo := f.first_lower hV
  have hdist : x.off ≤ f.rawCost - f.drop := by
    rw [he]
    unfold Contact.drop
    linarith only [x.off_nn, x.metric, hd]
  refine ⟨?_, ?_⟩
  · exact (add_le_add_right ((mul_le_mul_of_nonneg_left hdist hγ.le).trans hlo) _).trans hstop
  · have hcos := f.first_bound hp
    rw [he] at hcos
    unfold Contact.drop at hcos
    norm_num [B'] at hcos ⊢
    linarith only [hs,hcos,hstop,x.off_nn]

theorem full_excess {V : Finset J} (hp : f.Packed secondRule V)
    (hdrop : f.drop ≤ a*l) (hc : f.discounted secondRule V ≤ dstar*l) :
    f.cost secondRule V - f.drop + k * f.lost secondRule V ≤ b*l := by
  have hζ : 0 ≤ ζ := by norm_num [ζ_eq]
  have hid : ζ * a + (1 + ζ) * dstar = b := by
    norm_num [ζ_eq, dstar, y, Λ_eq, U, cstar_eq, B', b, a, ε]
  calc
    _ ≤ _ := f.second_bound hp
    _ ≤ ζ * (a*l) + (1 + ζ) * (dstar*l) :=
      add_le_add (mul_le_mul_of_nonneg_left hdrop hζ)
        (mul_le_mul_of_nonneg_left hc (add_nonneg zero_le_one hζ))
    _ = b*l := by rw [← hid]; ring

/-- Containment also holds at equality in the full clipping test. -/
theorem second_contained {V : Finset J} (hp : f.Packed secondRule V)
    (he : f.drop = x.drop) (hs : x.dist ≤ f.cost secondRule V)
    (hproj : x.proj ≤ a*l) (hc : f.discounted secondRule V ≤ dstar*l) :
    x.Full l := by
  have hdrop : f.drop ≤ a*l := by
    rw [he]; unfold Contact.drop; linarith only [x.off_nn,hproj]
  have hex := f.full_excess hp hdrop hc
  have hnn := mul_nonneg (by norm_num [k_eq] : 0 ≤ k) (f.lost_nonneg secondRule V)
  exact ⟨hproj, by linarith only [hex,hs,he,hnn]⟩

end Prefix

/-- Two prefixes tested for a token. The partial walk ends at the *first
visit* to the coordinate selected by the stopping event. Consequently its
discounted excess is only bounded above by wT. The full prefix continues to
the specified endpoint even if its charge will be clipped. -/
structure Token (J : Type*) [LinearOrder J] where
  N : ℕ
  V : Finset J
  l : ℝ
  pos : 0 < l
  t : ℝ
  t_nn : 0 ≤ t
  wT : ℝ
  event : t*l + wT = l
  short : Prefix J
  long : Prefix J
  short_stop : short.drop ≤ t*l
  first_visit : short.discounted (firstRule N) V ≤ wT
  long_stop : long.drop ≤ a*l
  packShort : short.Packed (firstRule N) V
  packLong : long.Packed secondRule V

namespace Token
variable (u : Token J)

def fullWeight : ℝ := u.long.discounted secondRule u.V
def wF : ℝ := min u.fullWeight (dstar * u.l)
def full : Prop := u.fullWeight ≤ dstar * u.l
def v : ℝ := u.long.cost secondRule u.V - u.long.drop
def missed : ℝ := u.long.lost secondRule u.V
def charge : ℝ :=
  if u.full then Λ * u.v + Kstar * u.missed else (U + Kstar * (1-u.t)) * u.l

theorem short_spec :
    u.t ≤ 1 ∧ u.short.cost (firstRule u.N) u.V ≤ B' * u.l ∧
    u.short.lost (firstRule u.N) u.V = 0 := by
  have hw := (u.short.discounted_nonneg _ _).trans u.first_visit
  refine ⟨?_, ?_, u.short.first_no_miss _ _⟩
  · apply le_of_mul_le_mul_right _ u.pos
    linarith only [hw,u.event]
  · apply (u.short.first_bound u.packShort).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num [B'])
    linarith only [u.short_stop,u.event,u.first_visit]

theorem long_spec (hf : u.full) : u.v ≤ b*u.l ∧ 0 ≤ u.missed := by
  have hh := u.long.full_excess u.packLong u.long_stop hf
  have hi := u.long.lost_nonneg secondRule u.V
  have hnn := mul_nonneg (by norm_num [k_eq] : 0 ≤ k) hi
  exact ⟨by unfold v; linarith only [hh,hnn], hi⟩

/-- One charge bound covers both branches of the stopping rule. -/
theorem charge_bound :
    u.charge ≤ y*u.l + Λ*(1+ζ)*u.wF + Kstar*u.wT := by
  have hΛ : 0 ≤ Λ := by norm_num [Λ_eq]
  have hz : 0 ≤ ζ := by norm_num [ζ_eq]
  have hk : 0 ≤ Kstar := by norm_num [Kstar_eq]
  have hw := (u.short.discounted_nonneg _ _).trans u.first_visit
  have he : Λ * k = Kstar := by norm_num [Λ_eq, k_eq, Kstar_eq]
  have hy : Λ * ζ * a = y := by norm_num [Λ_eq, ζ_eq, a, ε, y]
  by_cases hf : u.full
  · rw [charge, ite_eq_left hf, wF, min_eq_left hf]
    have hu : u.v + k*u.missed ≤ ζ * u.long.drop + (1+ζ) * u.fullWeight :=
      u.long.second_bound u.packLong
    calc
      _ = Λ * (u.v + k*u.missed) := by rw [mul_add, ← mul_assoc, he]
      _ ≤ Λ * (ζ * (a*u.l) + (1+ζ) * u.fullWeight) :=
        mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left u.long_stop hz) _)) hΛ
      _ = y*u.l + Λ*(1+ζ)*u.fullWeight := by rw [← hy]; ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hk hw)
  · have heq : y + Λ * (1+ζ) * dstar = U := by
      norm_num [dstar, Λ_eq, ζ_eq, y, U, cstar_eq, B']
    have hwT : u.wT = (1-u.t)*u.l := by linarith only [u.event]
    rw [charge, ite_eq_right hf, wF, min_eq_right (le_of_not_ge hf), hwT, ← heq]
    exact le_of_eq (by ring)
end Token


/-- A directed excess cell has one budget. The labels may each use that
entire budget, as long as a label only charges the cells in its own region.
The factor on a cell for label i is computed before i takes its turn. -/
theorem one_cell {p' : ℝ} (hp : 0 ≤ p') (hp' : p' ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (S : Finset J) (covered : J → Prop) (usage : J → ℝ)
    (hu : ∀ i ∈ S, usage i ≤ if covered i then c else 0) :
    p' * (∑ i ∈ S, (∏ j ∈ S with j < i, (1 - if covered j then p' else 0)) * usage i) ≤ c := by
  let v (j : J) : ℝ := if covered j then p' else 0
  have hn : ∀ j, 0 ≤ 1 - v j := by
    intro j
    unfold v
    split
    · exact sub_nonneg.mpr hp'
    · simp
  have ht := prod_one_sub_ordered S v
  have hpn : 0 ≤ ∏ i ∈ S, (1 - v i) := prod_nonneg (fun i _ => hn i)
  have he : ∑ i ∈ S, v i * (∏ j ∈ S with j < i, (1-v j)) ≤ 1 := by
    linarith only [ht,hpn]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he hc).trans_eq (one_mul c))
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  have hw : 0 ≤ ∏ j ∈ S with j < i, (1-v j) := prod_nonneg (fun j _ => hn j)
  have hx : p' * usage i ≤ v i * c := by
    have hu' := mul_le_mul_of_nonneg_left (hu i hi) hp
    by_cases hz : covered i
    · simpa only [v, ite_eq_left hz] using hu'
    · simpa only [v, ite_eq_right hz, mul_zero, zero_mul] using hu'
  change p' * ((∏ j ∈ S with j < i, (1-v j)) * usage i) ≤ _
  rw [mul_left_comm, mul_comm (v i), mul_assoc]
  exact mul_le_mul_of_nonneg_left hx hw

variable {T E : Type*} [Fintype J] [Fintype T] [Fintype E]

/-- Account on a finite common refinement of the directed edges. A cell
includes its row as part of its identity. The usage is raw excess before
discounting and before multiplication by the weight of the token. -/
structure Account (J T E : Type*) [LinearOrder J] [Fintype J] [Fintype T] [Fintype E]
    (p' : ℝ) (mass charge : T → ℝ) where
  label : T → J
  c : E → ℝ
  c_nonneg : ∀ e, 0 ≤ c e
  covered : J → E → Prop
  used : T → E → ℝ
  supported : ∀ t e, ¬ covered (label t) e → used t e = 0
  feasible : ∀ i e, ∑ t with label t = i, mass t * used t e ≤ c e
  discount : ∀ t, charge t = ∑ e, (∏ j with j < label t,
    (1 - if covered j e then p' else 0)) * used t e

namespace Account
variable {p' : ℝ} {mass charge : T → ℝ} (q : Account J T E p' mass charge)

def factor (i : J) (e : E) : ℝ :=
  ∏ j with j < i, (1 - if q.covered j e then p' else 0)

def usage (i : J) (e : E) : ℝ :=
  ∑ t with q.label t = i, mass t * q.used t e

theorem usage_bound (i : J) (e : E) :
    q.usage i e ≤ if q.covered i e then q.c e else 0 := by
  by_cases h : q.covered i e
  · rw [ite_eq_left h]
    exact q.feasible i e
  · rw [ite_eq_right h]
    exact le_of_eq (sum_eq_zero (fun t ht => by
      have hl := (mem_filter.mp ht).2
      rw [q.supported t e (by rw [hl]; exact h),mul_zero]))

theorem swap (e : E) :
    ∑ t, mass t * (q.factor (q.label t) e * q.used t e) =
    ∑ i, q.factor i e * q.usage i e := by
  rw [← sum_fiberwise univ q.label]
  refine sum_congr rfl fun i _ => ?_
  unfold usage
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2, mul_left_comm]

theorem total (hp : 0 ≤ p') (hp' : p' ≤ 1) :
    p' * ∑ t, mass t * charge t ≤ ∑ e, q.c e := by
  simp_rw [q.discount, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [← mul_sum]
  change p' * (∑ t, mass t * (q.factor (q.label t) e * q.used t e)) ≤ q.c e
  rw [q.swap e]
  exact one_cell hp hp' (q.c_nonneg e) univ (fun j => q.covered j e)
    (fun j => q.usage j e) (fun i _ => q.usage_bound i e)

end Account

/-- Aggregate restoration charge. Both accounts use the same token weights.
For the full account only the part up to the clipping point is charged. -/
theorem restoration {E' : Type*} [Fintype E']
    (v : T → Token J) (mass : T → ℝ) (hm : ∀ t, 0 ≤ mass t) {X : ℝ}
    (first : Account J T E pT mass (fun t => (v t).wT))
    (second : Account J T E' pF mass (fun t => (v t).wF))
    (hfirst : ∑ e, first.c e ≤ X) (hsecond : ∑ e, second.c e ≤ X) :
    ∑ t, mass t * (v t).charge ≤ y * (∑ t, mass t * (v t).l) + Q * X := by
  have ht := (first.total (by norm_num [pT_eq]) (by norm_num [pT_eq])).trans hfirst
  have hf := (second.total (by norm_num [pF_eq]) (by norm_num [pF_eq])).trans hsecond
  have hmulT : 0 ≤ Kstar / pT := by norm_num [Kstar_eq,pT_eq]
  have hmulF : 0 ≤ Λ*(1+ζ) / pF := by norm_num [Λ_eq,ζ_eq,pF_eq]
  calc
    _ ≤ ∑ t, mass t * (y*(v t).l + Λ*(1+ζ)*(v t).wF + Kstar*(v t).wT) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (v t).charge_bound (hm t))
    _ = y * (∑ t, mass t * (v t).l) + Λ*(1+ζ) * (∑ t, mass t * (v t).wF) +
        Kstar * (∑ t, mass t * (v t).wT) := by
      simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left ht hmulT
      have h₂ := mul_le_mul_of_nonneg_left hf hmulF
      rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num [pT_eq] : pT ≠ 0)] at h₁
      rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num [pF_eq] : pF ≠ 0)] at h₂
      unfold Q
      linarith only [h₁,h₂]

end ForestBCR.Restoration
end
