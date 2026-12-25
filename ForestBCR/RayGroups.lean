import ForestBCR.Identification
import ForestBCR.WidthProfiles
import ForestBCR.Records
import ForestBCR.BundleRank

/-!
# Ray groups: repeated designations in a physical growth history

An owner is either original or supplied from a supplementary list.
The sum of these two masses controls exclusive group blocks. At a
same-group collision only original mass can occur. Its disjoint interval
lies below λ times the geometric width in its row.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Selection Params
open scoped Classical

variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t : ℕ}

structure Family (H : Run V E D R) (G : Type) [Fintype G] where
  row : G → R
  labels : G → Finset (D × Bool)
  owner : G → Option D
  mass : G → ℝ
  nn : ∀ i, 0 ≤ mass i
  free : ∀ i, owner i = none → mass i ≤ 2
  rays : ∀ r u, ∑ i with row i = r ∧ u ∈ labels i, mass i ≤ H.mass r u
  pairs : ∀ r a, ∑ i with row i = r ∧ owner i = some a, mass i ≤
    increment (share H.x r) a + Record.extraMass (share H.x r) a

namespace Family
variable (d : Family H G)

def block (i : G) : D ⊕ G :=
  match d.owner i with
  | none => .inr i
  | some a => .inl a

lemma owner_cap (a : D) : ∑ i with d.owner i = some a, d.mass i ≤ 2 := by
  have he : ∑ i with d.owner i = some a, d.mass i =
      ∑ r, ∑ i with d.row i = r ∧ d.owner i = some a, d.mass i := by
    rw [← sum_fiberwise (univ.filter fun i => d.owner i = some a) d.row]
    refine sum_congr rfl fun r _ => ?_
    rw [filter_filter]
    exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
  rw [he]
  exact (sum_le_sum (fun r _ => d.pairs r a)).trans (Record.combined_mass H.valid a)

lemma block_cap (y : D ⊕ G) : ∑ i with d.block i = y, d.mass i ≤ 2 := by
  cases y with
  | inl a =>
    refine le_trans (le_of_eq ?_) (d.owner_cap a)
    apply sum_congr _ fun _ _ => rfl
    ext i; rw [mem_filter,mem_filter]; cases h : d.owner i <;> simp [block,h]
  | inr i =>
    have hsub : univ.filter (fun j => d.block j = .inr i) ⊆ {i} := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      cases h : d.owner j <;> simp [block,h] at hh
      exact mem_singleton.mpr hh
    by_cases h : d.owner i = none
    · refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => d.nn j)) ?_
      rw [sum_singleton]; exact d.free i h
    · have he : univ.filter (fun j => d.block j = .inr i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have hji := mem_singleton.mp (hsub hj)
        subst j
        have hn := (mem_filter.mp hj).2
        cases hh : d.owner i <;> simp [block,hh] at hn
        exact h hh
      rw [he,sum_empty]; norm_num

def groups : Groups (D ⊕ G) G := ⟨d.block,d.mass,d.nn,d.block_cap⟩

def ray (k : Finset E → Finset V → D) (P : Finset E) (u : D × Bool) (i : G) : ℝ :=
  if u ∈ d.labels i ∧ u ∈ H.rays k (d.row i) P then 1 else 0

def own (k : Finset E → Finset V → D) (P : Finset E) (u : D × Bool) (i : G) : ℝ :=
  if d.owner i = some u.1 ∧ u ∈ H.labels k P then 1 else 0

variable (k : Finset E → Finset V → D) (P : Finset E)

lemma own_block (u i j) (hi : d.own k P u i = 1) (hj : d.own k P u j = 1) :
    d.groups.block i = d.groups.block j := by
  have he (m) (h : d.own k P u m = 1) : d.owner m = some u.1 := by
    unfold own at h; split at h
    · rename_i h'; exact h'.1
    · simp at h
  simp [groups,block,he i hi,he j hj]

lemma ray_cap (u) : ∑ i, d.mass i * d.ray k P u i ≤ 1 := by
  have hh (r : R) : ∑ i with d.row i = r, d.mass i * d.ray k P u i ≤ H.mass r u := by
    simp only [ray,mul_ite,mul_one,mul_zero,← sum_filter,filter_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.nn _)) (d.rays r u)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1⟩
  rw [← sum_fiberwise univ d.row]
  exact (sum_le_sum (fun r _ => hh r)).trans_eq (H.valid.mass _)

lemma own_cap (u) : ∑ i, d.mass i * d.own k P u i ≤ 2 := by
  simp only [own,mul_ite,mul_one,mul_zero,← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.nn _)) (d.owner_cap u.1)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩

def slots : d.groups.Slots (D × Bool) where
  dt := fun _ => 1
  dt_nn := fun _ => zero_le_one
  ray := d.ray k P
  owner := d.own k P
  ray_nn := by intro u i; unfold ray; split <;> simp
  owner_nn := by intro u i; unfold own; split <;> simp
  rays := d.ray_cap k P
  owners := d.own_cap k P

def hits (r : R) (u : D × Bool) :=
  ∑ i with d.row i = r, d.mass i * (d.ray k P u i * d.own k P u i)

lemma hits_le (r : R) (u : D × Bool) :
    d.hits k P r u ≤ if u ∈ H.rays k r P then increment (share H.x r) u.1 else 0 := by
  by_cases hu : u ∈ H.rays k r P
  · rw [ite_eq_left hu]
    have hb := d.pairs r u.1
    rw [Record.weight,ite_eq_right (mem_filter.mp hu).2.2,add_zero] at hb
    refine le_trans ?_ hb
    rw [hits,sum_filter,sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h : d.row i = r
    · by_cases he : d.owner i = some u.1
      · simp [ray,own,h,he,hu,(mem_filter.mp hu).1]; split <;> simp [d.nn]
      · simp [own,h,he]
    simp [h]
  · rw [ite_eq_right hu]
    exact (sum_eq_zero fun i hi => by simp [ray,(mem_filter.mp hi).2,hu]).le


lemma same_eq : (d.slots k P).same = ∑ r, ∑ u, d.hits k P r u := by
  simp only [Groups.Slots.same,slots,groups,one_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun u _ => (sum_fiberwise univ d.row _).symm

lemma row_same (_hk : H.Primary t (k (H.edges t))) (r : R) :
    ∑ u, d.hits k (H.edges t) r u ≤ 2 * lam * H.heightP k r (H.edges t) := by
  let T := H.rays k r (H.edges t)
  let Y := T.image Prod.fst
  let p := share H.x r
  let M := lam * H.heightP k r (H.edges t)
  have hn : 0 ≤ M := mul_nonneg (by norm_num [lam]) (peak_nonneg ..)
  have hu (a : D) (ha : a ∈ Y) : p a ≤ M := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp ha
    exact ray_width h
  have hh := (disjoint_owners p).bound Y hn (fun i _ =>
    le_min (H.valid.p ..) (peak_nonneg ..)) hu (fun _ _ => min_le_left _ _)
  rw [sub_zero] at hh
  refine le_trans (sum_le_sum fun u _ => d.hits_le k (H.edges t) r u) ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_assoc]
  exact (two_ends T (increment_nonneg p)).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))

lemma same_bound (hk : H.Primary t (k (H.edges t))) :
    (d.slots k (H.edges t)).same ≤ 2 * lam * H.phaseP (k (H.edges t)) (H.edges t) := by
  rw [same_eq,phaseP,mul_sum]
  exact sum_le_sum fun r _ => d.row_same k hk _

def tree (i : G) := d.labels i ∪ univ.filter (fun u : D × Bool => d.owner i = some u.1)

def active (i : G) := univ.filter fun u => d.ray k P u i = 1 ∨ d.own k P u i = 1

lemma active_mem {u : D × Bool} {i : G} (h : u ∈ d.active k P i) :
    u ∈ d.tree i ∧ u ∈ H.labels k P := by
  rcases (mem_filter.mp h).2 with h|h
  · by_cases hm : u ∈ d.labels i ∧ u ∈ H.rays k (d.row i) P
    · exact ⟨mem_union_left _ hm.1,(mem_filter.mp hm.2).1⟩
    · simp [ray,hm] at h
  · by_cases hm : d.owner i = some u.1 ∧ u ∈ H.labels k P
    · exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hm.1⟩),hm.2⟩
    · simp [own,hm] at h

def raw (i : G) :=
  max (2 * ((∑ u, (d.ray k P u i + d.own k P u i)) - 1)) 0

def time (i : G) := ∑ u, d.ray k P u i

lemma total_time : (d.slots k P).T = ∑ i, d.mass i * d.time k P i := by
  simp only [Groups.Slots.T,slots,groups,time,one_mul,mul_sum]
  exact sum_comm

end Family
end ForestBCR.Pruning.Run
end
