import ForestBCR.PruningResidual
import ForestBCR.Levels

/-!
Repeated exterior witnesses. A direct peak proof avoids naming the
witness chosen at an isolated pair. For each separating part we take
all high-mass demands other than its primary whose excess over this
part's load totals at most 3/40. The excess at the part, rather than at
a witness, is what enters the inequality.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i j : D} {U : Finset V}

lemma peak_step {F : Finset D} (h : ∀ j ∈ F, j < i) (p : D → ℝ) :
    peak p F + increment p i ≤ peak p (insert i F) := by
  have hh : peak p F ≤ ForestBCR.before p i := by
    rcases peak_mem p F with hz|⟨j,hj,hj'⟩
    · rw [hz]; exact peak_nonneg _ _
    · rw [← hj']; exact before_le (h _ hj)
  have he : peak p F ≤ peak p (insert i F) := by
    rcases peak_mem p F with hz|⟨j,hj,hj'⟩
    · rw [hz]; exact peak_nonneg _ _
    · rw [← hj']; exact le_peak (mem_insert_of_mem hj)
  unfold increment base
  rcases le_total (p i) (ForestBCR.before p i) with h1|h1
  · rw [min_eq_left h1]; linarith
  rw [min_eq_right h1]
  linarith only [hh, le_peak (p:=p) (mem_insert_self i F)]

lemma peak_prefix (H : Run V E D R) (F : Finset D) (hf : F.Nonempty) :
    1 + (∑ i ∈ F, min (Network.theta H.x i) (3/20)) - 3/20 ≤
      ∑ r, peak (Network.share H.x r) F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨i,hi,hmax⟩ := F.exists_max_image id hf
    let T := F.erase i
    have ht (j) (hj : j ∈ T) : j < i :=
      lt_of_le_of_ne (hmax _ (mem_erase.mp hj).2) (mem_erase.mp hj).1
    have hi' : i ∉ T := notMem_erase i F
    have he : F = insert i T := (insert_erase hi).symm
    rw [he,sum_insert hi']
    rcases T.eq_empty_or_nonempty with h|h
    · calc
        _ ≤ 1 := by rw [h,sum_empty]; linarith [min_le_right (Network.theta H.x i) (3/20)]
        _ = ∑ r, H.x.p i r := (H.valid.mass _).symm
        _ ≤ _ := sum_le_sum fun r _ =>
          le_peak (p:=Network.share H.x r) (mem_insert_self _ _)
    · have hsum := sum_le_sum (s:=univ) fun r _ => peak_step ht (Network.share H.x r)
      rw [sum_add_distrib] at hsum
      have hh := ih T (erase_ssubset hi) h
      have hi'' := min_le_left (Network.theta H.x i) (3/20)
      change (∑ r, peak (Network.share H.x r) T) + Network.theta H.x i ≤ _ at hsum
      linarith only [hsum,hh,hi'']

def gap (H : Run V E D R) (U : Finset V) (i : D) (r : R) :=
  max (H.x.p i r - H.q r U) 0

def closeSet (H : Run V E D R) (U : Finset V) (k : D) :=
  univ.filter fun i => i ≠ k ∧ 3/20 ≤ Network.theta H.x i ∧ ∑ r, H.gap U i r ≤ 3/40

def slack (H : Run V E D R) (U : Finset V) := (∑ r, H.q r U) - 1

def debt (H : Run V E D R) (U : Finset V) (k : D) (r : R) :=
  (∑ i ∈ H.closeSet U k, H.gap U i r) +
    if Network.theta H.x k < 3/20 then increment (Network.share H.x r) k else 0

def free (H : Run V E D R) (k : D) : ℝ := if ∃ t, H.Good t k then 0 else 1

omit [Fintype D] [LinearOrder D] in
lemma q_nonneg (H : Run V E D R) (r : R) (U : Finset V) : 0 ≤ H.q r U := by
  rw [← boundary_eq_q]; exact boundary_nonneg (H.arc_nonneg _) _ _ _

omit [Fintype D] [LinearOrder D] in
lemma gap_nonneg (H : Run V E D R) (U : Finset V) (i : D) (r : R) :
    0 ≤ H.gap U i r := le_max_right _ _

lemma debt_nonneg (H : Run V E D R) (U : Finset V) (k : D) (r : R) :
    0 ≤ H.debt U k r := add_nonneg (sum_nonneg fun _ _ => H.gap_nonneg _ _ _)
  (by split <;> first | exact increment_nonneg _ _ | exact le_rfl)

lemma repeated (H : Run V E D R) (U : Finset V) (k : D)
    (hk : ∀ r, H.x.p k r ≤ H.q r U) :
    (∑ r, ∑ i ∈ H.closeSet U k, H.gap U i r) + min (Network.theta H.x k) (3/20) ≤
      H.slack U + 3/20 := by
  let F := H.closeSet U k
  have hn : k ∉ F := by simp [F,closeSet]
  have hp := H.peak_prefix (insert k F) ⟨k,mem_insert_self _ _⟩
  have hh : (∑ i ∈ F, min (Network.theta H.x i) (3/20)) = ∑ _ ∈ F, (3/20:ℝ) :=
    sum_congr rfl fun i hi => min_eq_right (mem_filter.mp hi).2.2.1
  rw [sum_insert hn, hh] at hp
  have hu (r) : peak (Network.share H.x r) (insert k F) ≤
      H.q r U + ∑ i ∈ F, H.gap U i r := by
    have hnn := sum_nonneg (s:=F) fun i _ => H.gap_nonneg U i r
    rcases peak_mem (Network.share H.x r) (insert k F) with h|⟨i,hi,he⟩
    · rw [h]; exact add_nonneg (H.q_nonneg _ _) hnn
    rw [← he]
    rcases mem_insert.mp hi with h|h
    · subst i; exact (hk r).trans (le_add_of_nonneg_right hnn)
    have hgap := single_le_sum (f:=fun i => H.gap U i r) (fun j _ => H.gap_nonneg U j r) h
    change H.x.p i r ≤ _
    unfold gap at hgap ⊢
    linarith only [hgap,le_max_left (H.x.p i r - H.q r U) 0]
  have hu' := sum_le_sum (s:=univ) fun r _ => hu r
  rw [sum_add_distrib] at hu'
  have hg : 2 * (∑ r, ∑ i ∈ F, H.gap U i r) ≤ ∑ _ ∈ F, (3/20:ℝ) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [(mem_filter.mp hi).2.2.2]
  unfold slack
  change (∑ r, ∑ i ∈ F, H.gap U i r) + _ ≤ _
  linarith only [hp,hu',hg]

lemma debt_total (hθ : ∀ i, H.owner i = Network.theta H.x i) (U : Finset V) (k : D)
    (hk : ∀ r, H.x.p k r ≤ H.q r U) :
    ∑ r, H.debt U k r ≤ H.slack U + 3/20 * H.free k := by
  have h := H.repeated U k hk
  unfold debt
  rw [sum_add_distrib]
  by_cases hlt : Network.theta H.x k < 3/20
  · have hn : ¬∃ t, H.Good t k := by
      rintro ⟨_,hg⟩
      exact hlt.not_ge ((hθ k) ▸ hg.threshold)
    rw [min_eq_left hlt.le] at h
    simp only [free, hlt, hn, ite_false, ite_true, mul_one]
    exact h
  · rw [min_eq_right (not_lt.mp hlt)] at h
    simp only [hlt, ite_false, sum_const_zero, add_zero]
    unfold free
    split <;> linarith
end ForestBCR.Pruning.Run
