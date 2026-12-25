import ForestBCR.Groups

/-!
# Splitting the matched pieces into groups

We use a finite coupling rather than endpoint translations. All ray
tokens of one label have parents of the same label, even if they map
to different tokens. A parent has unit conditional capacity per label.
Add one label at a time in decreasing order, splitting each old group
according to its unique eligible parent. This proves existence with
the specified marginals. It does not assert that enumerating the
conditional product is an efficient implementation.
-/

noncomputable section
namespace ForestBCR.Ray
open Finset
open scoped Classical

structure Matching (I U : Type) [Fintype U] where
  label : U → I
  height : I → ℝ
  terminal : U → Prop
  successor : I → I
  mass : U → ℝ
  amount : ∀ u, 0 ≤ mass u
  take : U → U → ℝ
  nn : ∀ v u, 0 ≤ take v u
  capacity : ∀ v i, ∑ u with label u = i, take v u ≤ 1
  support : ∀ v u, 0 < take v u →
    ¬ terminal u ∧ label v = successor (label u) ∧ height (label u) < height (label v)
  balance : ∀ u, ¬ terminal u → ∑ v, mass v * take v u = mass u

namespace Matching
variable {I U G : Type} [Fintype U] [Fintype G] (d : Matching I U)

def Valid (S : Finset U) :=
  Set.InjOn d.label ↑S ∧ ∃ x ∈ S, d.terminal x ∧
    ∀ y ∈ S, y ≠ x → ¬ d.terminal y ∧ d.height (d.label y) < d.height (d.label x) ∧
      ∃ v ∈ S, 0 < d.take v y

def active (A : Finset I) (u : U) := d.terminal u ∨ d.label u ∈ A

structure Stage (d : Matching I U) (A : Finset I) (G : Type) [Fintype G] where
  members : G → Finset U
  mass : G → ℝ
  nn : ∀ g, 0 ≤ mass g
  valid : ∀ g, 0 < mass g → d.Valid (members g)
  known : ∀ g, 0 < mass g → ∀ u ∈ members g, d.active A u
  marginal : ∀ u, ∑ g with u ∈ members g, mass g = if d.active A u then d.mass u else 0

def start : d.Stage ∅ U where
  members u := {u}
  mass u := if d.terminal u then d.mass u else 0
  nn u := by split; exact d.amount _; exact le_rfl
  valid u h := by
    have hu : d.terminal u := by by_contra ht; simp [ht] at h
    exact ⟨by simp, u, mem_singleton_self _, hu, by simp⟩
  known u h v hv := by
    have hu : d.terminal u := by by_contra ht; simp [ht] at h
    rw [mem_singleton.mp hv]; exact Or.inl hu
  marginal u := by simp [active,sum_filter]

def rate (i : I) (S : Finset U) (u : U) :=
  if d.label u = i then ∑ v ∈ S, d.take v u else 0

lemma rate_nn (i S u) : 0 ≤ d.rate i S u := by
  unfold rate; split; exact sum_nonneg fun _ _ => d.nn ..;exact le_rfl

lemma rate_pos {i S u} (h : 0 < d.rate i S u) :
    d.label u = i ∧ ∃ v ∈ S, 0 < d.take v u := by
  unfold rate at h
  split at h
  next he =>
    refine ⟨he,?_⟩
    by_contra! hn
    exact h.not_ge (sum_nonpos hn)
  · exact False.elim (lt_irrefl _ h)

lemma cap {S} (h : d.Valid S) (i) : ∑ u, d.rate i S u ≤ 1 := by
  unfold rate
  rw [← sum_filter,sum_comm]
  let R := S.filter fun v => d.label v = d.successor i
  have he : ∑ v ∈ R, ∑ u with d.label u = i, d.take v u =
      ∑ v ∈ S, ∑ u with d.label u = i, d.take v u := by
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    refine sum_eq_zero fun u hu => le_antisymm (le_of_not_gt fun hp => hn ?_) (d.nn ..)
    exact mem_filter.mpr ⟨hv,(d.support _ _ hp).2.1.trans
      (congrArg d.successor (mem_filter.mp hu).2)⟩
  rw [← he]
  have hc : R.card ≤ 1 := card_le_one.mpr fun v hv w hw =>
    h.1 (mem_filter.mp hv).1 (mem_filter.mp hw).1
      ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  refine (sum_le_sum (s:=R) fun v _ => d.capacity v i).trans ?_
  simpa using (show (R.card:ℝ) ≤ 1 by exact_mod_cast hc)

def prob (i : I) (S : Finset U) : Option U → ℝ
  | none => 1 - ∑ u, d.rate i S u
  | some u => d.rate i S u

lemma prob_sum (i S) : ∑ u, d.prob i S u = 1 := by
  rw [Fintype.sum_option]
  simp [prob]

lemma prob_nn (i) {S} (h : d.Valid S) (u) : 0 ≤ d.prob i S u := by
  cases u
  · exact sub_nonneg.mpr (d.cap h i)
  · exact d.rate_nn ..

def extend (S : Finset U) : Option U → Finset U
  | none => S
  | some u => insert u S

lemma added {A : Finset I} {S : Finset U} {i u}
    (hv : d.Valid S) (ha : ∀ y ∈ S, d.active A y) (hi : i ∉ A)
    (hu : 0 < d.rate i S u) :
    d.Valid (insert u S) ∧ ∀ y ∈ S, d.label y ≠ i := by
  obtain ⟨hl,v,hm,hp⟩ := d.rate_pos hu
  obtain ⟨hn,_,ht⟩ := d.support v u hp
  obtain ⟨hinj,x,hx,h₁,h₂⟩ := hv
  have h₃ : d.height (d.label u) < d.height (d.label x) := by
    rcases eq_or_ne v x with rfl|h
    · exact ht
    · exact ht.trans (h₂ v hm h).2.1
  have he (y) (hy : y ∈ S) (hy' : d.label y = i) : False := by
    rcases ha _ hy with h|h
    · have hxy : y = x := by by_contra h'; exact (h₂ y hy h').1 h
      rw [hxy] at hy'
      rw [hl,hy'] at h₃
      exact lt_irrefl _ h₃
    · exact hi (hy' ▸ h)
  refine ⟨⟨?_,x,mem_insert_of_mem hx,h₁,?_⟩,he⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with h₄|h₄
    · rcases mem_insert.mp hb with h₅|h₅
      · exact h₄.trans h₅.symm
      · exact False.elim (he _ h₅ (hab.symm.trans ((congrArg d.label h₄).trans hl)))
    rcases mem_insert.mp hb with h₅|h₅
    · exact False.elim (he _ h₄ (hab.trans ((congrArg d.label h₅).trans hl)))
    exact hinj h₄ h₅ hab
  · intro y hy hy'
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨hn,h₃,v,mem_insert_of_mem hm,hp⟩
    obtain ⟨h,h',v,hv,hv'⟩ := h₂ y hy hy'
    exact ⟨h,h',v,mem_insert_of_mem hv,hv'⟩

namespace Stage
variable {d} {A : Finset I} {i : I} (s : d.Stage A G) (hi : i ∉ A)
    (ht : ∀ j, d.height i < d.height j → j ∈ A)

include hi in
lemma split_mass (u : U) (x : G) :
    (∑ y : Option U, if u ∈ extend (s.members x) y then s.mass x * d.prob i (s.members x) y else 0) =
      (if u ∈ s.members x then s.mass x else 0) + s.mass x * d.rate i (s.members x) u := by
  rcases (s.nn x).eq_or_lt with h|h
  · simp [← h]
  by_cases hu : u ∈ s.members x
  · have he : d.rate i (s.members x) u = 0 := by
      refine le_antisymm (le_of_not_gt fun h' => ?_) (d.rate_nn ..)
      exact (d.added (s.valid _ h) (s.known _ h) hi h').2 u hu (d.rate_pos h').1
    have hh (y : Option U) : u ∈ extend (s.members x) y := by
      cases y <;> simp [extend,hu]
    simp only [hh,hu,ite_true,← mul_sum,d.prob_sum,he,mul_zero,add_zero,mul_one]
  rw [Fintype.sum_option]
  simp [prob,extend,hu]

lemma rate_sum (u) :
    ∑ x, s.mass x * (∑ v ∈ s.members x, d.take v u) =
      ∑ v, (if d.active A v then d.mass v else 0) * d.take v u := by
  have he (x) : ∑ v ∈ s.members x, d.take v u =
      ∑ v, if v ∈ s.members x then d.take v u else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← s.marginal,sum_mul,sum_filter]
  exact sum_congr rfl fun x _ => by split <;> simp

include hi ht in
lemma new_marginal (u : U) :
    ∑ z : G × Option U with u ∈ extend (s.members z.1) z.2,
        s.mass z.1 * d.prob i (s.members z.1) z.2 =
      if d.active (insert i A) u then d.mass u else 0 := by
  rw [sum_filter,Fintype.sum_prod_type]
  simp_rw [s.split_mass hi u]
  rw [sum_add_distrib,← sum_filter,s.marginal]
  by_cases hu : d.label u = i
  · simp only [rate,ite_eq_left hu]
    rw [s.rate_sum]
    have hn (v) : (if d.active A v then d.mass v else 0) * d.take v u = d.mass v * d.take v u := by
      rcases (d.nn v u).eq_or_lt with h|h
      · simp [← h]
      rw [ite_eq_left (show d.active A v from Or.inr
        (ht _ (hu ▸ (d.support _ _ h).2.2)))]
    rw [sum_congr rfl (fun v _ => hn v)]
    by_cases h : d.terminal u
    · have he : ∑ v, d.mass v * d.take v u = 0 := by
        refine sum_eq_zero fun v _ => ?_
        rw [show d.take v u = 0 from le_antisymm
          (le_of_not_gt fun hp => (d.support _ _ hp).1 h) (d.nn ..),mul_zero]
      simp [active,h,he]
    simp [active,hu,h,hi,d.balance u h]
  simp [active,hu,rate]; split_ifs <;> simp_all

include hi ht in
def next : d.Stage (insert i A) (G × Option U) where
  members z := extend (s.members z.1) z.2
  mass z := s.mass z.1 * d.prob i (s.members z.1) z.2
  nn z := by
    rcases (s.nn z.1).eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonneg h.le (d.prob_nn _ (s.valid _ h) _)
  valid z hz := by
    obtain ⟨x,y⟩ := z
    have hh := pos_of_mul_pos_right hz (s.nn x)
    have hx := pos_of_mul_pos_left hz hh.le
    cases y
    · exact s.valid _ hx
    · exact (d.added (s.valid _ hx) (s.known _ hx) hi hh).1
  known z hz u hu := by
    obtain ⟨x,y⟩ := z
    have hh := pos_of_mul_pos_right hz (s.nn x)
    have hx := pos_of_mul_pos_left hz hh.le
    have ha (h : u ∈ s.members x) : d.active (insert i A) u :=
      (s.known _ hx _ h).imp id (fun h => mem_insert_of_mem h)
    cases y
    · exact ha hu
    · rcases mem_insert.mp hu with rfl|hu
      · exact Or.inr (mem_insert.mpr (.inl (d.rate_pos hh).1))
      · exact ha hu
  marginal := s.new_marginal hi ht

end Stage

variable [Fintype I]

lemma complete (A : Finset I) (s : d.Stage A G) :
    ∃ (K : Type) (_ : Fintype K), Nonempty (d.Stage univ K) := by
  suffices ∀ B : Finset I, ∀ (A : Finset I), B = Aᶜ → ∀ (G : Type) [Fintype G],
      d.Stage A G → ∃ (K : Type) (_ : Fintype K), Nonempty (d.Stage univ K) from
    this Aᶜ A rfl G s
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro A he G inst s
    rcases B.eq_empty_or_nonempty with h|h
    · have ha : A = univ := by rw [← compl_compl A,← he,h,compl_empty]
      rw [ha] at s
      exact ⟨G,inst,⟨s⟩⟩
    obtain ⟨i,hi,hm⟩ := B.exists_max_image d.height h
    have hn : i ∉ A := mem_compl.mp (he ▸ hi)
    have ht (j) (hj : d.height i < d.height j) : j ∈ A := by
      by_contra h'
      exact hj.not_ge (hm _ (he.symm ▸ mem_compl.mpr h'))
    refine ih _ (erase_ssubset hi) (insert i A) ?_ _ (s.next hn ht)
    ext j; simp [he]

/-- Every positive-mass group is valid. In particular it has a single
terminal and never contains the same ray label twice. -/
theorem split :
    ∃ (G : Type) (_ : Fintype G) (members : G → Finset U) (mass : G → ℝ),
      (∀ g, 0 < mass g) ∧ (∀ g, d.Valid (members g)) ∧
        ∀ u, ∑ g with u ∈ members g, mass g = d.mass u := by
  obtain ⟨K,inst,⟨s⟩⟩ := d.complete _ d.start
  let A := univ.filter (fun x => 0 < s.mass x)
  refine ⟨A,inferInstance,fun x => s.members x,fun x => s.mass x,
    fun x => (mem_filter.mp x.2).2,fun x => s.valid _ (mem_filter.mp x.2).2,?_⟩
  intro u
  rw [sum_filter]
  change ∑ x ∈ A.attach, (if u ∈ s.members x.val then s.mass x.val else 0) = d.mass u
  rw [sum_attach A (fun x => if u ∈ s.members x then s.mass x else 0)]
  refine Eq.trans (sum_subset (subset_univ A) ?_) ?_
  · intro x hx hn
    have he := le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hx,h⟩)) (s.nn x)
    simp [he]
  rw [← sum_filter,s.marginal,ite_eq_left (show d.active univ u from Or.inr (mem_univ _))]
end Matching
end ForestBCR.Ray
end
