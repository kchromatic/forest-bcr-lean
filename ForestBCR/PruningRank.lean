import ForestBCR.PruningPrice
import ForestBCR.Routing

/-! A simultaneous maximum for every prefix of a chain of source sets.
We prove the greedy property on the cut-rank function, directly for real
capacities, then use the real-valued path theorem. -/
noncomputable section
namespace ForestBCR.Pruning.Rank
open Finset
open scoped Classical
variable {V E I : Type} [Fintype V] [Fintype E] {tail head : E → V} {x : E → ℝ}
    {r : V} {s : I → V} {m : I → ℝ}

def charge (s : I → V) (m : I → ℝ) (A : Finset I) (U : Finset V) (i : I) :=
  if i ∈ A ∧ s i ∉ U then m i else 0

def value [Fintype I] (tail head : E → V) (x : E → ℝ)
    (s : I → V) (m : I → ℝ) (A : Finset I) (U : Finset V) :=
  outgoing tail head x U + ∑ i, charge s m A U i

def cuts (r : V) := univ.filter fun U : Finset V => r ∉ U

omit [Fintype E] in
lemma cut_ne (r : V) : (cuts r).Nonempty := ⟨∅,by simp [cuts]⟩

variable [Fintype I]
def mincut (tail head : E → V) (x : E → ℝ) (r : V) (s : I → V) (m : I → ℝ) (A : Finset I) :=
  ((cuts r).exists_min_image (value tail head x s m A) (cut_ne r)).choose

def rank (tail head : E → V) (x : E → ℝ) (r : V) (s : I → V) (m : I → ℝ) (A : Finset I) :=
  value tail head x s m A (mincut tail head x r s m A)

theorem avoids (A : Finset I) : r ∉ mincut tail head x r s m A :=
  (mem_filter.mp ((cuts r).exists_min_image (value tail head x s m A) (cut_ne r)).choose_spec.1).2

theorem upper (A : Finset I) (U : Finset V) (hu : r ∉ U) :
    rank tail head x r s m A ≤ value tail head x s m A U :=
  ((cuts r).exists_min_image (value tail head x s m A) (cut_ne r)).choose_spec.2 U
    (mem_filter.mpr ⟨mem_univ _,hu⟩)

theorem mono (hm : ∀ i, 0 ≤ m i) : Monotone (rank tail head x r s m) := by
  intro A B h
  let U := mincut tail head x r s m B
  apply (upper A U (avoids _)).trans
  change _ ≤ value tail head x s m B U
  unfold value
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  by_cases ha : i ∈ A
  · simp [charge, ha, h ha]
  · unfold charge
    rw [ite_eq_right (not_and.mpr fun h => (ha h).elim)]
    split <;> first | exact hm _ | exact le_rfl

theorem submod (hx : ∀ e, 0 ≤ x e) (hm : ∀ i, 0 ≤ m i) (A B : Finset I) :
    rank tail head x r s m (A ∪ B) + rank tail head x r s m (A ∩ B) ≤
      rank tail head x r s m A + rank tail head x r s m B := by
  let U := mincut tail head x r s m A
  let W := mincut tail head x r s m B
  have ha : r ∉ U := avoids _
  have hb : r ∉ W := avoids _
  have hh : ∑ i, (charge s m (A ∪ B) (U ∪ W) i + charge s m (A ∩ B) (U ∩ W) i) ≤
      ∑ i, (charge s m A U i + charge s m B W i) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;>
      by_cases h3 : s i ∈ U <;> by_cases h4 : s i ∈ W <;>
      simp [charge, h1,h2,h3,h4,hm i]
  rw [sum_add_distrib,sum_add_distrib] at hh
  apply le_trans (add_le_add (upper _ (U ∪ W) (by simp [ha,hb]))
    (upper _ (U ∩ W) (by simp [ha])))
  change _ ≤ value tail head x s m A U + value tail head x s m B W
  unfold value
  linarith only [hh,outgoing_submodular hx tail head U W]

theorem bounded (A : Finset I) : rank tail head x r s m A ≤ ∑ i ∈ A, m i := by
  apply le_trans (upper A ∅ (notMem_empty _))
  simp [value, charge, outgoing, leaves]

theorem empty (hx : ∀ e, 0 ≤ x e) : rank tail head x r s m ∅ = 0 := by
  have hb := bounded (tail:=tail) (head:=head) (x:=x) (r:=r) (s:=s) (m:=m) ∅
  refine le_antisymm (by simpa using hb) ?_
  unfold rank value
  simp only [charge, notMem_empty, false_and, ite_false, sum_const_zero, add_zero]
  exact outgoing_nonneg hx _ _ _

omit [Fintype V] [Fintype E] [Fintype I] in
lemma greedy {f : Finset I → ℝ} (hf : Monotone f) (h0 : f ∅ = 0)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    {C : Finset (Finset I)} (hc : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A)
    (S : Finset I) :
    ∃ n : I → ℝ, (∀ i, 0 ≤ n i) ∧ (∀ A ⊆ S, ∑ i ∈ A, n i ≤ f A) ∧
      (∀ A ∈ C, A ⊆ S → ∑ i ∈ A, n i = f A) ∧ ∑ i ∈ S, n i = f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; exact ⟨fun _ => 0,by simp, by simp [h0], by simp [h0], by simp [h0]⟩
    let B (i : I) := C.filter fun A => i ∈ A
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun x => (B x).card) h
    let T := S.erase i
    have ht : T ⊆ S := erase_subset _ _
    have hproper (A : Finset I) (ha : A ∈ C) (hs : A ⊆ S) (hne : A ≠ S) : i ∉ A := by
      intro hi'
      obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬ S ⊆ A from fun h' => hne (Subset.antisymm hs h'))
      have hh : B j ⊂ B i := by
        refine ssubset_def.mpr ⟨?_,fun h' => hj' (mem_filter.mp
          (h' (mem_filter.mpr ⟨ha,hi'⟩))).2⟩
        intro X hx
        obtain ⟨hx',hm⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx', ((hc A ha X hx').resolve_right (fun h => hj' (h hm))) hi'⟩
      exact (card_lt_card hh).not_ge (hmin _ hj)
    obtain ⟨n,hn,hbound,hfull,heq⟩ := ih T (erase_ssubset hi)
    let w := fun j => if i = j then f S - f T else n j
    have same (A : Finset I) (h : i ∉ A) : ∑ j ∈ A, w j = ∑ j ∈ A, n j := by
      refine sum_congr rfl fun j hj => ?_
      exact ite_eq_right (fun (he : i = j) => h (he.symm ▸ hj))
    have step (A : Finset I) (h : i ∈ A) :
        ∑ j ∈ A, w j = (f S - f T) + ∑ j ∈ A.erase i, n j := by
      rw [← add_sum_erase _ w h,same _ (notMem_erase i A)]
      simp [w]
    have eq : ∑ j ∈ S, w j = f S := by rw [step _ hi,heq]; ring
    refine ⟨w,fun j => ?_,?_,?_,eq⟩
    · unfold w; split
      · exact sub_nonneg.mpr (hf ht)
      exact hn _
    · intro A hs
      by_cases hm : i ∈ A
      · have hu : A ∪ T = S := by
          ext j
          by_cases h : j = i
          · simp [h,hm,hi]
          simp [T,h]
          exact fun hj => hs hj
        have he : A ∩ T = A.erase i := by
          ext j
          simp [T,and_comm]
          exact fun hj _ => hs hj
        have h1 := hsub A T
        rw [hu,he] at h1
        rw [step _ hm]
        linarith only [h1,hbound (A.erase i) (erase_subset_erase i hs)]
      rw [same _ hm]
      exact hbound _ (subset_erase.mpr ⟨hs,hm⟩)
    · intro A ha hs
      by_cases he : A = S
      · exact he.symm ▸ eq
      have hh := hproper A ha hs he
      rw [same _ hh]
      exact hfull _ ha (subset_erase.mpr ⟨hs,hh⟩)

theorem route_maxima (tail head : E → V) (r : V) (s : I → V)
    (hx : ∀ e, 0 ≤ x e) (hm : ∀ i, 0 ≤ m i)
    {C : Finset (Finset I)} (hc : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) :
    ∃ n w, Routing.Packing tail head x r s n w ∧ (∀ i, n i ≤ m i) ∧
      ∀ A ∈ C, ∑ i ∈ A, n i = rank tail head x r s m A := by
  obtain ⟨n,hn,hb,he,_⟩ := greedy (f:=rank tail head x r s m) (mono hm)
    (empty hx) (submod hx hm) hc univ
  have hh : Routing.Simultaneous tail head x r s n := by
    intro S hs
    let A := univ.filter fun i => s i ∈ S
    apply le_trans _ ((hb A (subset_univ _)).trans (upper A S hs) |>.trans
      (show value tail head x s m A S ≤ outgoing tail head x S by simp [value,charge,A]))
    rw [← sum_filter]
  obtain ⟨w,hw⟩ := Routing.route_all hh hx hn
  refine ⟨n,w,hw,fun i => ?_,fun A h => he A h (subset_univ _)⟩
  simpa using (hb {i} (subset_univ _)).trans (bounded _)

end ForestBCR.Pruning.Rank
