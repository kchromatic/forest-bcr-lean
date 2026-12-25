import ForestBCR.PolyCouple

/-! # Exact changes of linear statistics under a partial transfer -/
namespace ForestBCR.Poly.Couple
open Finset
noncomputable section

def eval (l : Groups) (f : Nodes → ℝ) : ℝ :=
  (l.map fun g => (g.2:ℝ) * f g.1).sum

def capacity (l : Groups) (e : Rule) : ℕ := (l.map (debit e)).sum

@[simp] theorem eval_cons (g : Group) (l : Groups) (f : Nodes → ℝ) :
    eval (g::l) f = g.2 * f g.1 + eval l f := by simp [eval]

@[simp] theorem eval_nil (f : Nodes → ℝ) : eval [] f = 0 := rfl

theorem eval_append (l l' : Groups) (f : Nodes → ℝ) :
    eval (l ++ l') f = eval l f + eval l' f := by simp [eval]

theorem eval_add (l : Groups) (f h : Nodes → ℝ) :
    eval l (fun s => f s + h s) = eval l f + eval l h := by
  induction l with
  | nil => simp
  | cons g l ih => simp only [eval_cons,ih];ring

theorem eval_sum {U : Type} (l : Groups) (P : Finset U) (f : U → Nodes → ℝ) :
    eval l (fun s => ∑ y ∈ P, f y s) = ∑ y ∈ P, eval l (f y) := by
  induction l with
  | nil => simp
  | cons g l ih => simp only [eval_cons,ih,mul_sum,sum_add_distrib]

theorem eval_congr {f h : Nodes → ℝ} {l : Groups} (hfh : ∀ g ∈ l, f g.1 = h g.1) :
    eval l f = eval l h :=
  congrArg List.sum (List.map_congr_left fun g hg => congrArg ((g.2:ℝ)*·) (hfh g hg))

theorem capacity_eq (l : Groups) (e : Rule) :
    (capacity l e : ℝ) = eval l (fun s => if allowed e s then 1 else 0) := by
  induction l with
  | nil => simp [capacity]
  | cons g l ih =>
    rw [eval_cons,← ih,show capacity (g::l) e = debit e g + capacity l e from rfl]
    simp [debit,apply_ite Nat.cast]

theorem fragments_eq {f : Nodes → ℝ} {e : Rule} {g : Group} (w : ℕ) {b : ℝ}
    (h : allowed e g.1 → f (e.1.2::g.1) = f g.1 + b) :
    eval (fragments e w g) f = g.2 * f g.1 + (min w (debit e g) : ℕ) * b := by
  by_cases ha : allowed e g.1
  · rcases Nat.eq_zero_or_pos w with rfl|hw
    · simp [fragments]
    rcases le_or_gt g.2 w with hc|hc
    · simp [fragments,ha,hw,h ha,debit,hc,mul_add]
    simp [fragments,ha,hw,h ha,debit,hc.not_ge,min_eq_left hc.le,Nat.cast_sub hc.le]
    ring
  simp [fragments,ha,debit]

theorem transfer_eval {f : Nodes → ℝ} {e : Rule} {l : Groups} (w : ℕ) {b : ℝ}
    (h : ∀ g ∈ l, allowed e g.1 → f (e.1.2::g.1) = f g.1 + b) :
    eval (transfer l (e,w)) f = eval l f + (min w (capacity l e) : ℕ) * b := by
  induction l generalizing w with
  | nil => simp [capacity]
  | cons g l ih =>
    have hm : min w (debit e g + capacity l e) =
        min w (debit e g) + min (w - debit e g) (capacity l e) := by omega
    rw [transfer_cons,eval_append,fragments_eq _ (h g List.mem_cons_self),
      ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz)),eval_cons,
      show capacity (g::l) e = debit e g + capacity l e from rfl,hm,Nat.cast_add]
    ring

theorem transfer_all {e : Rule} {l : Groups} (w : ℕ) {P : Nodes → Prop}
    (hm : ∀ g ∈ l, 0 < g.2)
    (h : ∀ g ∈ l, P g.1)
    (h' : ∀ g ∈ l, allowed e g.1 → P (e.1.2::g.1)) :
    ∀ g ∈ transfer l (e,w), 0 < g.2 ∧ P g.1 := by
  induction l generalizing w with
  | nil => simp
  | cons u l ih =>
    intro g hg
    rw [transfer_cons,List.mem_append] at hg
    have hu := hm u List.mem_cons_self
    have hv := h u List.mem_cons_self
    rcases hg with hg|hg
    · simp only [fragments,Bool.and_eq_true,decide_eq_true_eq] at hg
      split at hg
      next ha =>
        have hx := h' u List.mem_cons_self ha.1
        split at hg
        · obtain rfl := List.mem_singleton.mp hg
          exact ⟨hu,hx⟩
        next hw =>
          simp at hg
          rcases hg with rfl|rfl
          · exact ⟨ha.2,hx⟩
          exact ⟨Nat.sub_pos_of_lt (lt_of_not_ge hw),hv⟩
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨hu,hv⟩
    exact ih _ (fun _ hz => hm _ (List.mem_cons_of_mem _ hz))
      (fun _ hz => h _ (List.mem_cons_of_mem _ hz))
      (fun _ hz => h' _ (List.mem_cons_of_mem _ hz)) _ hg

end
end ForestBCR.Poly.Couple
