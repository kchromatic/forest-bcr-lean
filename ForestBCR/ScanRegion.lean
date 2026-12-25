import ForestBCR.ScanProfile

/-! # Exact binary evaluation of both price-tree region tests -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Finset Restoration
open scoped Classical
variable {J : Type} [LinearOrder J] {f : Prefix J} {p : Profile}
    {v : Frame} {t n : ℕ} {r : J ≃ Fin n} {u : ℝ} {w : Contact u}

def rule (b : Bool) (n : ℕ) := if b then firstRule n else secondRule

structure Coordinates (y : Point) (w : Contact u) : Prop where
  proj : (y.1 : ℝ) = w.proj
  off : (y.2.1 : ℝ) = w.off
  dist : (y.2.2 : ℝ) = w.dist

def frame (p : Profile) (i : ℕ) := p.2.2.getD i (0,[])

structure DescribesProfile (r : J ≃ Fin n) (p : Profile) (f : Prefix J) : Prop where
  mono : ∀ i j, (r i).val ≤ (r j).val ↔ i ≤ j
  rows : p.2.2.length = n
  cells : p.1.length = f.n
  length : ∀ t < f.n, (p.1.getD t 0 : ℝ) = f.length t
  height : ∀ t ≤ f.n, (p.2.1.getD t 0 : ℝ) = f.height t
  duration : ∀ i, ((frame p (r i).val).1 : ℝ) = f.dur i
  contact : ∀ i t, t ≤ f.n → Coordinates (sample (frame p (r i).val) t) (f.c i t)

theorem gamma_eq (n : ℕ) : (gamma n : ℝ) = γ n := by
  simp only [gamma,List.map_range_eq_ofFn,List.prod_ofFn,prod_const,card_univ,Fintype.card_fin,
    Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,γ,Params.pT_eq]

lemma constants_eq (b : Bool) (n : ℕ) :
    ((constants b).1 : ℝ) = 1 - (rule b n).discount ∧
    ((constants b).2 : ℝ) = 1 + (rule b n).bonus := by
  cases b <;> norm_num [constants,rule,firstRule,secondRule,Params.pT_eq,Params.pF_eq,
    Params.ζ_eq,Params.B']

lemma hit_eq (h : Coordinates (sample v t) w) (b : Bool) (n : ℕ) :
    hit b n v t = true ↔ (rule b n).member w v.1 := by
  cases b <;> simp only [hit,rule,firstRule,secondRule,Bool.false_eq_true,ite_false,ite_true,
    Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),Rat.cast_mul,Rat.cast_add,
    Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,gamma_eq,h.proj,h.off,h.dist,
    Contact.Partial,Contact.Full,Contact.drop,Params.B',Params.a,Params.ε,Params.b]
  norm_num

lemma jumpScore_eq (h : Coordinates (sample v t) w) (b : Bool) (n : ℕ) :
    let q := rule b n
    (jumpScore b v t : ℝ) = (1+q.bonus) * (q.extra w v.1 * v.1) +
      q.penalty * (q.missed w v.1 * v.1) - q.bonus * (Params.A*v.1) := by
  cases b <;> norm_num [jumpScore,rule,firstRule,secondRule,h.proj,h.off,
    Contact.offset,Contact.drop,Params.A,Params.β,Params.a,Params.ε,Params.b,Params.B',
    Params.ζ_eq,Params.k_eq,Params.cap]

lemma max_index (m : ℕ) (g : ℕ → Bool) :
    (((List.range (m+1)).filter g).reverse).getD 0 0 =
      (insert 0 ((range (m+1)).filter fun i => g i = true)).max' (insert_nonempty _ _) := by
  let l := ((List.range (m+1)).filter g).reverse
  let T := (range (m+1)).filter fun i => g i = true
  have he (j) : j ∈ T ↔ j ∈ l := by simp [T,l]
  have ho : l.Pairwise (· > ·) := List.pairwise_reverse.mpr (List.pairwise_lt_range.filter g)
  change l.getD 0 0 = (insert 0 T).max' _
  apply le_antisymm
  · apply le_max'
    cases h : l with
    | nil => exact mem_insert_self ..
    | cons j y =>
      exact mem_insert_of_mem ((he j).mpr (by rw [h];simp))
  · apply max'_le
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.zero_le _
    have ht := (he _).mp hj
    cases h : l with
    | nil => simp [h] at ht
    | cons i y =>
      rw [h] at ht ho
      rcases List.mem_cons.mp ht with hh|hh
      · exact hh.le
      exact ((List.pairwise_cons.mp ho).1 _ hh).le

lemma log_eq {B : Type} (f : ℕ → B) {m t : ℕ} (ht : t < m) (x : B) :
    ((List.range m).map f).getD t x = f t := by
  rw [List.map_range_eq_ofFn]
  exact List.getD_ofFn _ ⟨t,ht⟩ _

end ForestBCR.Poly.Scan
end
