import ForestBCR.WidthInequality

/-!
# Probing the actual profiles on a geometric grid

Take only levels with a positive longest-child time, choose their
children, and index owners by the image of the owner map. The outcome
is a nonnegative vector of comparison weights on the fixed triple
tests, with one incident bound per demand per row.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Width Geometric
open Params (h)
open scoped Classical
variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]
    {H : Run V E D R} {r : R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}

def penaltyAt (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (u : ℝ) :=
  H.badTime k L r u + ∑ i with owns (share H.x r) u i, H.thirdTime L r i

lemma penalty_nn (hist : H.G.History x P c L) (k r u) :
    0 ≤ H.penaltyAt k L r u := by
  have hn : 0 ≤ H.badTime k L r u := by
    have hz : integrate L (fun _ => 0) = 0 := by simp [integrate]
    rw [← hz]
    exact hist.on_phases (fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
  exact add_nonneg hn (sum_nonneg fun _ _ => Window.len_nn hist ..)

namespace Probes
variable (d : H.Probes k L r I J)

def weights (e : Triple D) := ∑ i with d.t i = e, d.amt i

omit [Fintype J] in
lemma weight_nn (e) : 0 ≤ d.weights e := sum_nonneg fun i _ => d.amt_nn i

omit [Fintype J] in
lemma weight_rule (f : Triple D → ℝ) :
    ∑ e, d.weights e * f e = ∑ i, d.amt i * f (d.t i) := by
  rw [← sum_fiberwise univ d.t (fun i => d.amt i * f (d.t i))]
  refine sum_congr rfl fun e _ => ?_
  rw [weights,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

omit [Fintype J] in
lemma weight_cap (c : E → ℝ) (a : D) :
    ∑ e with (H.tripleTrial k L c).uses e a, d.weights e ≤ 3/4 * H.x.p a r := by
  let f (e : Triple D) : ℝ := if (H.tripleTrial k L c).uses e a then 1 else 0
  have he := d.weight_rule f
  simp only [f,mul_ite,mul_one,mul_zero,← sum_filter] at he
  rw [he]
  exact d.appearances _ _ (fun i hi => (mem_filter.mp hi).2)

omit [Fintype I] [Fintype J] in
lemma penalty_eq (i) : d.err i = H.penaltyAt k L r (d.level i) := by
  have he : univ.filter (owns (share H.x r) (d.level i)) = {d.name (d.idx i)} := by
    ext j
    rw [mem_filter,and_iff_right (mem_univ _),mem_singleton]
    exact ⟨fun h => h.unique (d.owner i),fun h => h.symm ▸ d.owner i⟩
  rw [penaltyAt,he,sum_singleton,add_comm]
  rfl

end Probes

def probesAt (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (N : ℕ) (t : ℝ) :=
  (range N).filter fun n => 0 < H.longest k L r (t*Geometric.r^n)

lemma sample_gap {t : ℝ} (ht : 0 < t) (i j : ℕ) (hij : i < j) :
    t*Geometric.r^j ≤ t*Geometric.r^i / 5 := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r_pos.le r_lt.le hij) ht.le
  rw [pow_succ] at hp
  convert hp using 1
  unfold Geometric.r
  ring

lemma sample_probes (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (r : R) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ (J : Type) (_ : Fintype J) (d : H.Probes k L r (H.probesAt k L r N t) J),
      ∀ i, d.level i = t*Geometric.r^i.val := by
  let I := H.probesAt k L r N t
  let a (i : ↥I) := t*Geometric.r^i.val
  have ha (i : ↥I) : 0 < a i := mul_pos ht (pow_pos r_pos _)
  have hl (i : ↥I) : 0 < H.longest k L r (a i) := (mem_filter.mp i.property).2
  choose v hv using fun i => longest_child hs ho hk (ha i) (hl i)
  choose g hg using fun i => (hv i).owner (ha i)
  let J := univ.image g
  let f : ↥I → ↥J := fun i => ⟨g i,mem_image_of_mem g (mem_univ i)⟩
  have honto : Function.Surjective f := by
    intro j
    obtain ⟨i,_,he⟩ := mem_image.mp j.property
    exact ⟨i,Subtype.ext he⟩
  refine ⟨↥J,inferInstance,⟨a,ha,?_,f,honto,Subtype.val,Subtype.val_injective,v,
    fun i => (hg i).1,hv,hl⟩,fun i => rfl⟩
  intro i j h
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Subtype.ext he)) with h|h
  · exact Or.inr (sample_gap ht _ _ h)
  · exact Or.inl (sample_gap ht _ _ h)

def rowWork (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (N : ℕ) (t : ℝ) :=
  sample (H.longest k L r) N t

def rowPenalty (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (N : ℕ) (t : ℝ) :=
  sample (H.penaltyAt k L r) N t

lemma probe_row (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (r : R) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ w : Triple D → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ a, ∑ e with (H.tripleTrial k L c).uses e a, w e ≤ 3/4 * H.x.p a r) ∧
      3/5*(1-h/2)*H.rowWork k L r N t ≤ (∑ e, w e * H.offer k L c e) +
        5*H.rowBudget L r c + H.rowGap k L r / h + 3*(3/5)*H.rowPenalty k L r N t := by
  obtain ⟨J,fj,d,hd⟩ := sample_probes hs ho hk r N ht
  refine ⟨d.weights,d.weight_nn,d.weight_cap c,?_⟩
  have hw : H.rowWork k L r N t ≤ d.work := by
    have he : d.work = ∑ n ∈ H.probesAt k L r N t,
        (t*Geometric.r^n)*H.longest k L r (t*Geometric.r^n) := by
      rw [← sum_coe_sort]
      exact sum_congr rfl fun i _ => by rw [Probes.len,hd]
    rw [he,probesAt,sum_filter,rowWork,sample]
    exact sum_le_sum fun i _ => by
      split
      · exact le_rfl
      · next h =>
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le (pow_pos r_pos _).le)
            (not_lt.mp h)
  have hp : d.penalty ≤ H.rowPenalty k L r N t := by
    have he : d.penalty = ∑ n ∈ H.probesAt k L r N t,
        (t*Geometric.r^n)*H.penaltyAt k L r (t*Geometric.r^n) := by
      rw [← sum_coe_sort]
      exact sum_congr rfl fun i _ => by rw [d.penalty_eq,hd]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
      mul_nonneg (mul_nonneg ht.le (pow_pos r_pos _).le) (penalty_nn hist k r _)
  rw [d.weight_rule]
  have hi := d.inequality hist hs ho hk
  unfold Probes.reward Probes.price at hi
  exact le_trans (mul_le_mul_of_nonneg_left hw (by norm_num [h]))
    (hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp (by norm_num)) _))

end ForestBCR.Pruning.Run
end
