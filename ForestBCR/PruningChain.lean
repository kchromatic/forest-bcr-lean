import ForestBCR.PruningUncross

/-!
The laminar tree argument, expressed as finite sums of edge lengths.
For an edge indexed by S, its depth range starts at the total weight
of strict supersets. The two images share the prefix of that range up
to the lesser of their new heights. No integration is needed.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {y : Finset V → ℝ}

private def ancestors (y : Finset V → ℝ) (S : Finset V) : Finset (Finset V) :=
  univ.filter fun T => 0 < y T ∧ S ⊂ T

private def spanAt (y : Finset V → ℝ) (a : ℝ) (S : Finset V) : ℝ :=
  min (y S) (max (a - ∑ T ∈ ancestors y S, y T) 0)

private lemma span_sum (a : ℝ) (ha : 0 ≤ a) (F : Finset (Finset V))
    (hpos : ∀ S ∈ F, 0 < y S)
    (hchain : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S)
    (hupper : ∀ S ∈ F, ∀ T : Finset V, 0 < y T → S ⊂ T → T ∈ F) :
    ∑ S ∈ F, spanAt y a S = min a (∑ S ∈ F, y S) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · simp [h, min_eq_right ha]
    obtain ⟨S,hs,hmin⟩ := F.exists_min_image Finset.card h
    have hleast (T : Finset V) (ht : T ∈ F.erase S) : S ⊂ T := by
      obtain ⟨hts,htf⟩ := mem_erase.mp ht
      rcases hchain S hs T htf with h1|h1
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1,Ne.symm hts⟩
      exact (hts (eq_of_subset_of_card_le h1 (hmin _ htf))).elim
    have hanc : ancestors y S = F.erase S := by
      ext T
      rw [ancestors, mem_filter, and_iff_right (mem_univ _)]
      constructor
      · intro ht
        exact mem_erase.mpr ⟨(Finset.ssubset_iff_subset_ne.mp ht.2).2.symm,
          hupper S hs T ht.1 ht.2⟩
      · intro ht
        exact ⟨hpos _ (mem_erase.mp ht).2, hleast _ ht⟩
    have ht := ih (F.erase S) (erase_ssubset hs)
      (fun T hT => hpos _ (mem_erase.mp hT).2)
      (fun T hT U hU => hchain T (mem_erase.mp hT).2 U (mem_erase.mp hU).2)
      (fun T hT U hp hu => mem_erase.mpr ⟨by
        intro he
        subst U
        exact (ssubset_def.mp hu).2 (ssubset_def.mp (hleast _ hT)).1,
        hupper _ (mem_erase.mp hT).2 _ hp hu⟩)
    rw [← add_sum_erase _ (spanAt y a) hs, ← add_sum_erase _ y hs, ht, spanAt, hanc]
    let b := ∑ T ∈ F.erase S, y T
    change min (y S) (max (a - b) 0) + min a b = min a (y S + b)
    have hS := hpos S hs
    rcases le_total a b with h1|h1
    · rw [max_eq_right (sub_nonpos.mpr h1), min_eq_right hS.le,
        min_eq_left h1, min_eq_left (by linarith : a ≤ y S + b), zero_add]
    rw [min_eq_right h1, max_eq_left (sub_nonneg.mpr h1)]
    rcases le_total a (y S + b) with h2|h2
    · rw [min_eq_left h2, min_eq_right (by linarith : a-b ≤ y S), sub_add_cancel]
    · rw [min_eq_right h2, min_eq_left (by linarith : y S ≤ a-b)]

private def depth (y : Finset V → ℝ) (u v : V) : ℝ :=
  ∑ S, if u ∈ S ∧ v ∈ S then y S else 0

private lemma depth_le (hy : ∀ S, 0 ≤ y S) (u v : V) :
    depth y u v ≤ depth y v v := by
  apply sum_le_sum
  intro S _
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hv,hu,hy]

private lemma depth_nonneg (hy : ∀ S, 0 ≤ y S) (u v : V) :
    0 ≤ depth y u v :=
  sum_nonneg fun S _ => by split <;> first | exact hy S | exact le_rfl

private lemma depth_length (y : Finset V → ℝ) (u v : V) :
    length y u v = depth y u u + depth y v v - 2*depth y u v := by
  unfold length form depth
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [crosses, leaves, hu, hv] ; ring

private lemma packed (hy : ∀ S, 0 ≤ y S) (hn : Nested y) (u v : V) (a : ℝ)
    (ha : 0 ≤ a) :
    (∑ S, if u ∈ S ∧ v ∈ S then spanAt y a S else 0) = min a (depth y u v) := by
  let F : Finset (Finset V) := univ.filter fun S => u ∈ S ∧ v ∈ S ∧ 0 < y S
  have hf (S) : S ∈ F ↔ u ∈ S ∧ v ∈ S ∧ 0 < y S := by simp [F]
  have h := span_sum a ha F (fun S h => ((hf S).mp h).2.2)
    (fun S hs T ht => hn ((hf S).mp hs).2.2 ((hf T).mp ht).2.2
      ((hf S).mp hs).1 ((hf T).mp ht).1)
    (fun S hs T ht hst => (hf T).mpr
      ⟨hst.1 ((hf S).mp hs).1, hst.1 ((hf S).mp hs).2.1, ht⟩)
  have he (f : Finset V → ℝ) (hf0 : ∀ S, y S = 0 → f S = 0) :
      ∑ S ∈ F, f S = ∑ S, if u ∈ S ∧ v ∈ S then f S else 0 := by
    unfold F
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases h : 0 < y S
    · simp [h]
    · simp [h, hf0 S (le_antisymm (not_lt.mp h) (hy S))]
  rw [he _ (fun S hs => by simp [spanAt,hs]), he _ (fun _ hs => hs)] at h
  exact h

private def height (y : Finset V → ℝ) (l : V → ℝ) (u : V) : ℝ :=
  max (depth y u u - l u) 0

/-- Weight of edge S occupied by the shifted vertex. -/
def shifted (y : Finset V → ℝ) (l : V → ℝ) (S : Finset V) (u : V) : ℝ :=
  if u ∈ S then spanAt y (height y l u) S else 0

lemma shifted_nonneg (hy : ∀ S, 0 ≤ y S) (l : V → ℝ) (S : Finset V) (u : V) :
    0 ≤ shifted y l S u := by
  unfold shifted
  split
  · exact le_min (hy _) (le_max_right _ _)
  · exact le_rfl

lemma shifted_zero (y : Finset V → ℝ) (l : V → ℝ) {S : Finset V} {u : V} (hu : u ∉ S) :
    shifted y l S u = 0 := by simp [shifted, hu]

private lemma shift_sum (hy : ∀ S, 0 ≤ y S) (hn : Nested y)
    {l : V → ℝ} (hl : ∀ v, 0 ≤ l v) (u : V) :
    (∑ S, shifted y l S u) = height y l u := by
  have ha : height y l u ≤ depth y u u :=
    max_le (sub_le_self _ (hl _)) (depth_nonneg hy _ _)
  have he := packed hy hn u u (height y l u) (le_max_right _ _)
  rw [min_eq_left ha] at he
  simpa only [shifted, and_self] using he

/-- If the multiplier at a vertex is zero, it holds its full original
weight in each cut containing it. -/
lemma shifted_fixed (hy : ∀ S, 0 ≤ y S) (hn : Nested y)
    {l : V → ℝ} (hl : ∀ v, 0 ≤ l v) {S : Finset V} {u : V} (hu : u ∈ S) (h0 : l u = 0) :
    shifted y l S u = y S := by
  have he := shift_sum hy hn hl u
  rw [height, h0, sub_zero, max_eq_left (depth_nonneg hy _ _), depth] at he
  have hle (T : Finset V) (_ : T ∈ univ) :
      shifted y l T u ≤ if u ∈ T ∧ u ∈ T then y T else 0 := by
    by_cases h : u ∈ T
    · simp [shifted, h, spanAt]
    · simp [shifted, h]
  simpa only [hu, and_self, ite_true] using (sum_eq_sum_iff_of_le hle).mp he S (mem_univ _)

private lemma span_min (y : Finset V → ℝ) (S : Finset V) (a b : ℝ) :
    min (spanAt y a S) (spanAt y b S) = spanAt y (min a b) S := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact min_eq_left (min_le_min le_rfl (max_le_max (by linarith) le_rfl))
  · rw [min_eq_right h]
    exact min_eq_right (min_le_min le_rfl (max_le_max (by linarith) le_rfl))

private lemma common_sum (hy : ∀ S, 0 ≤ y S) (hn : Nested y)
    (l : V → ℝ) (u v : V) :
    (∑ S, min (shifted y l S u) (shifted y l S v)) =
      min (min (height y l u) (height y l v)) (depth y u v) := by
  rw [← packed hy hn u v (min (height y l u) (height y l v)) (le_min (le_max_right _ _) (le_max_right _ _))]
  apply sum_congr rfl
  intro S _
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simp [shifted, hu, hv, span_min]
    · rw [shifted_zero y l hv, min_eq_right (shifted_nonneg hy l S u)]
      simp [hv]
  · rw [shifted_zero y l hu, min_eq_left (shifted_nonneg hy l S v)]
    simp [hu]

private lemma ascend (a b c s t : ℝ) (hb : c ≤ b) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    max (a-s) 0 - min (min (max (a-s) 0) (max (b-t) 0)) c ≤
     max (a+b-2*c-s+t) 0 := by
  have hm := le_max_right (a+b-2*c-s+t) 0
  have hg := le_max_left (a+b-2*c-s+t) 0
  have hne := le_max_right (b-t) 0
  have hmb := le_max_left (b-t) 0
  rw [sub_le_comm]
  apply le_min
  · apply le_min
    · linarith
    · rcases le_total 0 (a-s) with h|h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
  · rcases le_total 0 (a-s) with h|h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith

/-- The directed ascending length after both shifts is bounded by the
positive part of the dual coefficient for this arc. -/
theorem shifted_ascent (hy : ∀ S, 0 ≤ y S) (hn : Nested y)
    {l : V → ℝ} (hl : ∀ v, 0 ≤ l v) (u v : V) :
    (∑ S, max (shifted y l S u - shifted y l S v) 0) ≤
      max (length y u v - l u + l v) 0 := by
  have eq (a b : ℝ) : max (a-b) 0 = a - min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  simp_rw [eq (shifted y l _ u)]
  rw [sum_sub_distrib, shift_sum hy hn hl, common_sum hy hn, depth_length]
  exact ascend _ _ _ _ _ (depth_le hy u v) (hl _) (depth_nonneg hy u v)

end ForestBCR.Pruning
