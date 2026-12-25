import ForestBCR.Ports

/-!
For the owner part of a port, allow any rule choosing a single
outgoing arc of a masked path. This isolates the tie decision from
the capacity and mass identities. In the binary machine we choose
the least directed index, and no search over paths is needed.
-/
noncomputable section
namespace ForestBCR.Routing
open Finset Pruning
open scoped Classical
variable {V E I : Type} {a b : E → V} {r : V} {U : Finset V}
    {s : I → V} {d : I → ℝ} {w : I → Finset E → ℝ} {x : E → ℝ}

structure Router (a b : E → V) (U : Finset V) where
  chosen : Finset E → E → Prop
  valid : ∀ {P e}, chosen P e → Port a b U P e
  unique : ∀ {P e f}, chosen P e → chosen P f → e = f
  total : ∀ {P}, (∃ e, Port a b U P e) → ∃ e, chosen P e

namespace Router

def arbitrary (a b : E → V) (U : Finset V) : Router a b U where
  chosen := ticket a b U
  valid := by rintro P e ⟨h,rfl⟩;exact h.choose_spec
  unique := by rintro P e f ⟨h,rfl⟩ ⟨h',rfl⟩;rfl
  total := fun h => ⟨_,h,rfl⟩

variable (q : Router a b U)

def flow (w : I → Finset E → ℝ) (S : Finset I) (j : I × Finset E) (e : E) :=
  if j.1 ∈ S ∧ q.chosen j.2 e then w j.1 j.2 else 0

theorem support {j : I × Finset E} {S : Finset I} {e : E} (h : q.flow w S j e ≠ 0) :
    w j.1 j.2 ≠ 0 ∧ Port a b U j.2 e := by
  rw [flow] at h
  split at h
  next hh => exact ⟨h,q.valid hh.2⟩
  contradiction

variable [Fintype I] [Fintype E]
theorem load (hp : Packing a b x r s d w) (S : Finset I) :
    Ports.Load (fun e => leaves U (a e) (b e) * x e) (q.flow w S) := by
  constructor
  · intro j e
    unfold flow
    split
    · exact hp.nn _ _
    · exact le_rfl
  intro e
  by_cases h : a e ∈ U ∧ b e ∉ U
  · rw [leaves,ite_eq_left h,one_mul,Fintype.sum_prod_type]
    apply le_trans _ (hp.cap e)
    refine sum_le_sum fun i _ => sum_le_sum fun P _ => ?_
    have h₀ := hp.nn i P
    by_cases hh : q.flow w S (i,P) e = 0
    · rw [hh];split <;> first | assumption | exact le_rfl
    have hm : e ∈ P := (q.support hh).2.1
    rw [ite_eq_left hm,flow];split
    · exact le_rfl
    · exact h₀
  rw [leaves,ite_eq_right h,zero_mul]
  exact (sum_eq_zero fun j _ => by
    by_contra hn
    exact h (q.support hn).2.2).le

theorem amount (hp : Packing a b x r s d w) (hr : r ∉ U)
    {S : Finset I} (hs : ∀ i ∈ S, s i ∈ U) (i : I) (P : Finset E) :
    ∑ e, q.flow w S (i,P) e = if i ∈ S then w i P else 0 := by
  by_cases hi : i ∈ S
  · by_cases hw : w i P = 0
    · simp [flow,hw]
    obtain ⟨e,he⟩ := q.total ((hp.support i P hw).exit_port hr (hs i hi))
    have hh (f) : q.chosen P f ↔ f = e := ⟨fun h => q.unique h he,fun h => h.symm ▸ he⟩
    simp [flow,hi,hh]
  simp [flow,hi]

theorem mass (hp : Packing a b x r s d w) (hr : r ∉ U)
    {S : Finset I} (hs : ∀ i ∈ S, s i ∈ U) :
    ∑ j, ∑ e, q.flow w S j e = ∑ i ∈ S, d i := by
  rw [Fintype.sum_prod_type]
  simp_rw [q.amount hp hr hs]
  simp only [← ite_sum_zero,hp.amount]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
end Router
end ForestBCR.Routing
