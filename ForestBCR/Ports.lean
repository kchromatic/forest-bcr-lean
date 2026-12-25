import ForestBCR.Gain

/-!
# Matching first entries without a matching algorithm

In each port of capacity x match the product measure divided by x.
A portion present at one port cannot also be used at another port.
-/
noncomputable section
namespace ForestBCR.Ports
open Finset
open scoped Classical
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {x : E → ℝ} {a : I → E → ℝ} {b : J → E → ℝ}

structure Load (x : E → ℝ) (a : I → E → ℝ) : Prop where
  nn : ∀ i e, 0 ≤ a i e
  cap : ∀ e, (∑ i, a i e) ≤ x e

def couple (x : E → ℝ) (a : I → E → ℝ) (b : J → E → ℝ) (i : I) (j : J) :=
  ∑ e, a i e * (b j e / x e)

omit [Fintype E] in
theorem Load.total (h : Load x a) (e) : 0 ≤ ∑ i, a i e :=
  sum_nonneg fun i _ => h.nn i e

omit [Fintype E] in
theorem Load.capacity (h : Load x a) (e) : 0 ≤ x e := (h.total e).trans (h.cap e)

omit [Fintype I] [Fintype J] in
theorem symmetry (x : E → ℝ) (a : I → E → ℝ) (b : J → E → ℝ) (i j) :
    couple x a b i j = couple x b a j i := sum_congr rfl fun _ _ => by ring

theorem nonneg (ha : Load x a) (hb : Load x b) (i j) : 0 ≤ couple x a b i j :=
  sum_nonneg fun e _ => mul_nonneg (ha.nn i e) (div_nonneg (hb.nn j e) (ha.capacity e))

omit [Fintype I] [Fintype J] in
theorem support {i j} (h : couple x a b i j ≠ 0) : ∃ e, a i e ≠ 0 ∧ b j e ≠ 0 := by
  by_contra! h'
  apply h
  apply sum_eq_zero
  intro e _
  by_cases hh : a i e = 0
  · rw [hh,zero_mul]
  · rw [h' e hh,zero_div,mul_zero]

theorem row (ha : Load x a) (hb : Load x b) (i) :
    ∑ j, couple x a b i j ≤ ∑ e, a i e := by
  unfold couple
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  simp_rw [← mul_sum,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  apply mul_le_of_le_one_right (ha.nn i e)
  rcases (ha.capacity e).eq_or_lt with he|he
  · simp [← he]
  exact (div_le_iff₀ he).mpr (by simpa using hb.cap e)

theorem col (ha : Load x a) (hb : Load x b) (j) :
    ∑ i, couple x a b i j ≤ ∑ e, b j e := by
  simp_rw [symmetry x a b]
  exact row hb ha j

theorem deficit (ha : Load x a) (hb : Load x b) :
    (∑ i, ((∑ e, a i e) - ∑ j, couple x a b i j)) ≤
      (∑ e, x e) - ∑ j, ∑ e, b j e := by
  unfold couple
  simp_rw [sum_comm (f:=fun j e => _ * (b j e / x e)),sum_comm (f:=b)]
  rw [sum_sub_distrib,sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun i e => ∑ j, a i e * (b j e / x e)),
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  simp_rw [← mul_sum,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  have h₁ := ha.cap e
  have h₂ := hb.cap e
  rcases (ha.capacity e).eq_or_lt with he|he
  · rw [← he] at h₁ h₂ ⊢
    simp [le_antisymm h₁ (ha.total e),le_antisymm h₂ (hb.total e)]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
end ForestBCR.Ports


namespace ForestBCR.Routing
open Finset Pruning
open scoped Classical
variable {V E I : Type} {a b : E → V} {r : V} {U : Finset V}
    {s : I → V} {d : I → ℝ} {w : I → Finset E → ℝ} {x : E → ℝ}

def Port (a b : E → V) (U : Finset V) (P : Finset E) (e : E) :=
  e ∈ P ∧ a e ∈ U ∧ b e ∉ U

theorem Route.exit_port {v P} (hr : r ∉ U) (hv : v ∈ U) (hp : Route a b r v P) :
    ∃ e, Port a b U P e := by
  induction hp with
  | stop => exact (hr hv).elim
  | @cons e P tail _ _ ih =>
    by_cases h : b e ∈ U
    · obtain ⟨f,hf,hu⟩ := ih h
      exact ⟨f,mem_insert_of_mem hf,hu⟩
    exact ⟨e,mem_insert_self ..,hv,h⟩

def ticket (a b : E → V) (U : Finset V) (P : Finset E) (e : E) :=
  ∃ h : ∃ f, Port a b U P f, e = h.choose

def traffic (a b : E → V) (U : Finset V) (w : I → Finset E → ℝ) (S : Finset I)
    (j : I × Finset E) (e : E) :=
  if j.1 ∈ S ∧ ticket a b U j.2 e then w j.1 j.2 else 0

theorem traffic_support {j : I × Finset E} {S : Finset I} {e : E}
    (h : traffic a b U w S j e ≠ 0) : w j.1 j.2 ≠ 0 ∧ Port a b U j.2 e := by
  rw [traffic] at h
  split at h
  next hh =>
    obtain ⟨ht,rfl⟩ := hh.2
    exact ⟨h,ht.choose_spec⟩
  contradiction

variable [Fintype I] [Fintype E]
theorem Packing.traffic_load (hp : Packing a b x r s d w)
    (S : Finset I) (U : Finset V) :
    Ports.Load (fun e => leaves U (a e) (b e) * x e) (traffic a b U w S) := by
  constructor
  · intro j e
    unfold traffic
    split
    · exact hp.nn _ _
    · exact le_rfl
  intro e
  by_cases h : a e ∈ U ∧ b e ∉ U
  · rw [leaves,ite_eq_left h,one_mul,Fintype.sum_prod_type]
    apply le_trans _ (hp.cap e)
    refine sum_le_sum fun i _ => sum_le_sum fun P _ => ?_
    have h₀ := hp.nn i P
    by_cases hh : traffic a b U w S (i,P) e = 0
    · rw [hh];split <;> first | assumption | exact le_rfl
    have hm : e ∈ P := (traffic_support hh).2.1
    rw [ite_eq_left hm,traffic]; split
    · exact le_rfl
    · exact h₀
  rw [leaves,ite_eq_right h,zero_mul]
  exact (sum_eq_zero fun j _ => by
    by_contra hn
    exact h (traffic_support hn).2.2).le

theorem Packing.traffic_amount (hp : Packing a b x r s d w) (hr : r ∉ U)
    {S : Finset I} (hs : ∀ i ∈ S, s i ∈ U) (i : I) (P : Finset E) :
    ∑ e, traffic a b U w S (i,P) e = if i ∈ S then w i P else 0 := by
  by_cases hi : i ∈ S
  · by_cases hw : w i P = 0
    · simp [traffic,hw]
    have he := (hp.support i P hw).exit_port hr (hs i hi)
    have hh (e) : ticket a b U P e ↔ e = he.choose :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨he,h⟩⟩
    simp [traffic,hi,hh]
  simp [traffic,hi]

theorem Packing.traffic_mass (hp : Packing a b x r s d w) (hr : r ∉ U)
    {S : Finset I} (hs : ∀ i ∈ S, s i ∈ U) :
    ∑ j, ∑ e, traffic a b U w S j e = ∑ i ∈ S, d i := by
  rw [Fintype.sum_prod_type]
  simp_rw [hp.traffic_amount hr hs]
  simp only [← ite_sum_zero,hp.amount]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
end ForestBCR.Routing
