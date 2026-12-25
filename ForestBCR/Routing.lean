import ForestBCR.Pruning
import ForestBCR.Growth

/-!
# Directed paths for simultaneous real-valued services

We prove the cut-to-path implication directly, including decomposition.
There is one variable per request and simple path. To discharge the
finite box alternative, assign costs to arcs, truncate all distances at
the largest multiplier on a request, and integrate the cuts at distance
thresholds. No capacity denomination, genericity or connectivity
assumption is needed.
-/
noncomputable section
namespace ForestBCR.Routing
open Finset Pruning
open scoped Classical
variable {V E I : Type} {a b : E → V} {r : V}

/-- Arc sets admitting an ordering as a simple directed path to r.
The empty path is available at the root. -/
inductive Route (a b : E → V) (r : V) : V → Finset E → Prop
  | stop : Route a b r r ∅
  | cons {e : E} {P : Finset E} (tail : Route a b r (b e) P)
      (nr : a e ≠ r) (fresh : ∀ f ∈ P, a f ≠ a e) :
      Route a b r (a e) (insert e P)

theorem Route.suffix {v : V} {P : Finset E} (h : Route a b r v P)
    {e : E} (he : e ∈ P) : ∃ T ⊆ P, Route a b r (a e) T := by
  induction h with
  | stop => simp at he
  | @cons f Q tail nr fresh ih =>
    rcases mem_insert.mp he with h|h
    · subst e; exact ⟨_,Subset.rfl,.cons tail nr fresh⟩
    · obtain ⟨T,ht,hT⟩ := ih h
      exact ⟨T,ht.trans (subset_insert _ _),hT⟩

theorem prepend {e : E} {P : Finset E} (hp : Route a b r (b e) P) :
    ∃ T ⊆ insert e P, Route a b r (a e) T := by
  by_cases hn : a e = r
  · rw [hn]; exact ⟨_,empty_subset _,.stop⟩
  by_cases h : ∀ f ∈ P, a f ≠ a e
  · exact ⟨_,Subset.rfl,.cons hp hn h⟩
  push Not at h
  obtain ⟨f,hf,heq⟩ := h
  obtain ⟨T,ht,hT⟩ := hp.suffix hf
  exact ⟨T,ht.trans (subset_insert _ _),heq ▸ hT⟩

variable [Fintype E] {l : E → ℝ} {M : ℝ}

def options (a b : E → V) (r : V) (l : E → ℝ) (M : ℝ) (v : V) : Finset ℝ :=
  insert M ((univ.filter (Route a b r v)).image (price l))
def dist (a b : E → V) (r : V) (l : E → ℝ) (M : ℝ) (v : V) : ℝ :=
  (options a b r l M v).min' ⟨M,mem_insert_self _ _⟩

theorem dist_cap (v : V) : dist a b r l M v ≤ M :=
  min'_le _ _ (mem_insert_self _ _)

theorem dist_le {v : V} {P : Finset E} (h : Route a b r v P) :
    dist a b r l M v ≤ price l P :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr
    ⟨P,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

theorem dist_attained (v : V) :
    dist a b r l M v = M ∨ ∃ P, Route a b r v P ∧ price l P = dist a b r l M v := by
  have hh : dist a b r l M v ∈ options a b r l M v := min'_mem _ _
  simpa only [options,mem_insert,mem_image,mem_filter,mem_univ,true_and] using hh

theorem dist_nn (hl : ∀ e, 0 ≤ l e) (hm : 0 ≤ M) (v : V) :
    0 ≤ dist a b r l M v := by
  rcases dist_attained (a:=a) (b:=b) (l:=l) (M:=M) (r:=r) v with h|⟨P,_,h⟩
  · exact h.symm ▸ hm
  · rw [← h]; exact sum_nonneg fun e _ => hl e

theorem dist_zero (hl : ∀ e, 0 ≤ l e) (hm : 0 ≤ M) :
    dist a b r l M r = 0 := by
  apply le_antisymm _ (dist_nn hl hm _)
  simpa [price] using dist_le (a:=a) (b:=b) (r:=r) (l:=l) (M:=M) Route.stop

theorem dist_step (hl : ∀ e, 0 ≤ l e) (e : E) :
    dist a b r l M (a e) - dist a b r l M (b e) ≤ l e := by
  rcases dist_attained (a:=a) (b:=b) (r:=r) (l:=l) (M:=M) (b e) with h|⟨P,hP,h⟩
  · exact sub_le_iff_le_add.mpr (h.symm ▸ (dist_cap _).trans (le_add_of_nonneg_left (hl e)))
  obtain ⟨T,ht,hT⟩ := prepend (e:=e) hP
  apply sub_le_iff_le_add.mpr
  rw [← h]
  refine (dist_le hT).trans ((price_mono hl ht).trans ?_)
  simpa [price] using price_union hl {e} P

variable [Fintype I] [Fintype V] {x : E → ℝ} {s : I → V} {d : I → ℝ}

/-- The whole sum of requests separated from the root must fit. -/
def Simultaneous (a b : E → V) (x : E → ℝ) (r : V) (s : I → V) (d : I → ℝ) :=
  ∀ S : Finset V, r ∉ S → (∑ i, if s i ∈ S then d i else 0) ≤ outgoing a b x S

theorem layers (H : Simultaneous a b x r s d) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hr : f r = 0) :
    ∑ i, f (s i) * d i ≤ ∑ e, max (f (a e) - f (b e)) 0 * x e := by
  suffices ∀ S : Finset V, ∀ g : V → ℝ, (∀ v, v ∈ S ↔ 0 < g v) →
      (∀ v, 0 ≤ g v) → g r = 0 →
      ∑ i, g (s i) * d i ≤ ∑ e, max (g (a e) - g (b e)) 0 * x e from
    this (univ.filter fun v => 0 < f v) f (by simp) hf hr
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro g hs hg hg0
    rcases S.eq_empty_or_nonempty with h0|hne
    · have hzero (v) : g v = 0 :=
        le_antisymm (not_lt.mp fun ht => by simpa [h0] using (hs v).mpr ht) (hg _)
      simp [hzero]
    obtain ⟨w,hw,hmin⟩ := S.exists_min_image g hne
    have hw0 := (hs w).mp hw
    let u := fun v => max (g v - g w) 0
    let T := univ.filter fun v => 0 < u v
    have ht (v) : v ∈ T ↔ 0 < u v := by simp [T]
    have hsub : T ⊂ S := by
      refine ssubset_def.mpr ⟨fun v hv => (hs v).mpr ?_, fun h => ?_⟩
      · exact hw0.trans (sub_pos.mp ((lt_max_iff.mp ((ht v).mp hv)).resolve_right (lt_irrefl _)))
      · have := (ht w).mp (h hw)
        simp [u] at this
    have hi := ih T hsub u ht (fun _ => le_max_right _ _) (by simp [u,hg0,hw0.le])
    have hcut := H S (by simp [hs,hg0])
    calc
      _ = g w * (∑ i, if s i ∈ S then d i else 0) + ∑ i, u (s i) * d i := by
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hv : s i ∈ S
        · rw [ite_eq_left hv,show u (s i) = g (s i) - g w from max_eq_left (sub_nonneg.mpr (hmin _ hv))]
          ring
        · have hz := le_antisymm (not_lt.mp (mt (hs _).mpr hv)) (hg _)
          simp [u,hv,hz,hw0.le]
      _ ≤ _ := by
        apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hcut hw0.le) hi)
        rw [outgoing,mul_sum,← sum_add_distrib]
        exact le_of_eq (sum_congr rfl fun e _ => by
          rw [layer hg hs hw0.le hmin (a e) (b e),add_mul,mul_assoc])

/-- Route costs capped at M, integrated against all supplies. -/
theorem distance_budget (H : Simultaneous a b x r s d) (hx : ∀ e, 0 ≤ x e)
    (hl : ∀ e, 0 ≤ l e) (hm : 0 ≤ M) :
    ∑ i, dist a b r l M (s i) * d i ≤ ∑ e, l e * x e := by
  exact (layers H (dist_nn hl hm) (dist_zero hl hm)).trans
    (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
      (max_le (dist_step hl e) (hl e)) (hx e))

/-- The nonnegative route weights and both packing constraints. -/
structure Packing (a b : E → V) (x : E → ℝ) (r : V) (s : I → V) (d : I → ℝ)
    (w : I → Finset E → ℝ) : Prop where
  nn : ∀ i P, 0 ≤ w i P
  support : ∀ i P, w i P ≠ 0 → Route a b r (s i) P
  amount : ∀ i, ∑ P, w i P = d i
  cap : ∀ e, (∑ i, ∑ P, if e ∈ P then w i P else 0) ≤ x e

/-- For every vector of multipliers, one shortest route per request or
no route is a witness for the aggregated box inequality. -/
theorem dual_choice (H : Simultaneous a b x r s d) (hx : ∀ e, 0 ≤ x e)
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ e, 0 ≤ l e) (z : I → ℝ) :
    ∃ w : I → Finset E → ℝ,
      (∀ i P, 0 ≤ w i P ∧ w i P ≤ if Route a b r (s i) P then d i else 0) ∧
      (∑ i, z i * d i) - (∑ e, l e * x e) ≤
        (∑ i, z i * ∑ P, w i P) - ∑ e, l e * ∑ i, ∑ P, if e ∈ P then w i P else 0 := by
  let Z := insert (0:ℝ) (univ.image z)
  let M := Z.max' ⟨0,mem_insert_self _ _⟩
  have hm : 0 ≤ M := le_max' _ _ (mem_insert_self _ _)
  have hz (i) : z i ≤ M := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem z (mem_univ i)))
  have each (i) : ∃ w : Finset E → ℝ,
      (∀ P, 0 ≤ w P ∧ w P ≤ if Route a b r (s i) P then d i else 0) ∧
      z i * d i - dist a b r l M (s i) * d i ≤
        z i * ∑ P, w P - ∑ P, price l P * w P := by
    rcases dist_attained (a:=a) (b:=b) (r:=r) (l:=l) (M:=M) (s i) with h|⟨P,hP,h⟩
    · refine ⟨fun _ => 0,fun Q => ⟨le_rfl,by split <;> simp [hd]⟩,?_⟩
      simpa [h] using mul_le_mul_of_nonneg_right (hz i) (hd i)
    · refine ⟨fun Q => if P = Q then d i else 0,?_,?_⟩
      · intro Q
        by_cases he : P = Q
        · subst Q; simp [hP,hd]
        · simp only [ite_eq_right he,le_refl,true_and]
          split <;> simp [hd]
      · simp [mul_ite,h]
  choose w hw hcost using each
  refine ⟨w,hw,?_⟩
  have hi := sum_le_sum (s:=univ) (fun i _ => hcost i)
  rw [sum_sub_distrib,sum_sub_distrib] at hi
  have heq : (∑ e, l e * ∑ i, ∑ P, if e ∈ P then w i P else 0) =
      ∑ i, ∑ P, price l P * w i P := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro P _
    rw [price,sum_mul]
    simp [mul_ite]
  rw [heq]
  exact le_trans (sub_le_sub_left (distance_budget H hx hl hm) _) hi

/-- Simultaneous path routing with exact real amounts. The source index
can repeat a physical vertex and a source may itself equal the root. -/
theorem route_all (H : Simultaneous a b x r s d) (hx : ∀ e, 0 ≤ x e)
    (hd : ∀ i, 0 ≤ d i) : ∃ w, Packing a b x r s d w := by
  let X (j : I × Finset E) := if Route a b r (s j.1) j.2 then d j.1 else 0
  let C : (I ⊕ I ⊕ E) → (I × Finset E) → ℝ :=
    Sum.elim (fun i j => if i = j.1 then 1 else 0)
      (Sum.elim (fun i j => if i = j.1 then -1 else 0)
        (fun e j => if e ∈ j.2 then -1 else 0))
  let B : (I ⊕ I ⊕ E) → ℝ := Sum.elim d (Sum.elim (fun i => -d i) (fun e => -x e))
  have pos (j) : 0 ≤ X j := by unfold X; split <;> simp [hd]
  have eval1 (w : I × Finset E → ℝ) (i : I) :
      ∑ j, C (.inl i) j * w j = ∑ P, w (i,P) := by
    rw [Fintype.sum_prod_type,sum_comm]; simp [C,ite_mul]
  have eval2 (w : I × Finset E → ℝ) (i : I) :
      ∑ j, C (.inr (.inl i)) j * w j = -(∑ P, w (i,P)) := by
    rw [Fintype.sum_prod_type,sum_comm]; simp [C,ite_mul]
  have eval3 (w : I × Finset E → ℝ) (e : E) :
      ∑ j, C (.inr (.inr e)) j * w j = -(∑ i, ∑ P, if e ∈ P then w (i,P) else 0) := by
    rw [Fintype.sum_prod_type]; simp [C,ite_mul,← sum_filter]
  suffices ∃ w ∈ Set.Icc (0 : I × Finset E → ℝ) X, ∀ k, B k ≤ ∑ j, C k j * w j by
    obtain ⟨w,hw,h⟩ := this
    refine ⟨fun i P => w (i,P),fun i P => hw.1 (i,P),?_,?_,?_⟩
    · intro i P hp
      by_contra hn
      have hh := hw.2 (i,P)
      simp [X,hn] at hh
      exact hp (le_antisymm hh (hw.1 _))
    · intro i
      have h1 := h (.inl i)
      have h2 := h (.inr (.inl i))
      rw [eval1] at h1
      rw [eval2] at h2
      exact le_antisymm (neg_le_neg_iff.mp h2) h1
    · intro e
      have h3 := h (.inr (.inr e))
      rw [eval3] at h3
      exact neg_le_neg_iff.mp h3
  apply box_feasible X pos C B
  intro y hy
  obtain ⟨w,hw,hh⟩ := dual_choice H hx hd (fun e => hy (.inr (.inr e)))
    (fun i => y (.inl i) - y (.inr (.inl i)))
  refine ⟨fun j => w j.1 j.2,⟨fun j => (hw _ _).1,fun j => (hw _ _).2⟩,?_⟩
  simp only [Fintype.sum_sum_type,eval1,eval2,eval3,B,Sum.elim_inl,Sum.elim_inr,
    mul_neg,sum_neg_distrib]
  simp only [sub_mul,sum_sub_distrib] at hh
  linarith only [hh]

end ForestBCR.Routing
