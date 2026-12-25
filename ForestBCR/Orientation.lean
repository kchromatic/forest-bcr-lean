import ForestBCR.Distance

/-!
Acyclicity for multigraphs and the integral side of Forest-BCR.
A private cut at an edge is equivalent to the absence of an alternative
path between its endpoints. To orient a feasible network, start with
one specified vertex per component and grow outward, orienting each
new edge toward the old set. Only a subset of the input edges is used.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {F : Finset E}

theorem forest_iff : G.forest F ↔
    ∀ e ∈ F, ¬ G.Path (F.erase e) (G.left e) (G.right e) := by
  constructor
  · intro h e he hp
    obtain ⟨U,hu,hc⟩ := h e he
    exact hu (hp.stays U hc)
  · intro h e he
    let B := F.erase e
    exact ⟨G.part B (G.left e),fun hm =>
      h _ he (mem_part.mp (hm.mp (G.self_part _ _))),G.part_closed _ _⟩

theorem forest_all_essential : G.forest F ↔
    ∀ T ⊆ F, (∀ u v, G.Path F u v → G.Path T u v) → F = T := by
  rw [forest_iff]
  constructor
  · intro hf T ht hp
    refine Subset.antisymm (fun e he => ?_) ht
    by_contra hn
    have hu : G.closed T (G.part (F.erase e) (G.left e)) := fun j hj =>
      G.part_closed _ _ _ (mem_erase.mpr ⟨fun h => hn (h ▸ hj),ht hj⟩)
    exact hf _ he (mem_part.mp (((hp _ _ (.step he .start)).stays _ hu).mp (G.self_part _ _)))
  intro h e he hp
  have hh (u v) (hv : G.Path F u v) : G.Path (F.erase e) u v := by
    let U := G.part (F.erase e) u
    have hc : G.closed F U := by
      intro j hj
      by_cases he' : j = e
      · subst j; exact hp.stays _ (G.part_closed _ _)
      exact G.part_closed _ _ _ (mem_erase.mpr ⟨he',hj⟩)
    exact mem_part.mp ((hv.stays _ hc).mp (G.self_part _ _))
  exact (erase_ssubset he).2 (h _ (erase_subset _ _) hh).subset

structure Heads (G : Network V E D) (F : Finset E) (ρ : V → V) : Prop where
  inside : ∀ u, ρ u ∈ G.part F u
  local_eq : ∀ u v, v ∈ G.part F u → ρ u = ρ v

structure Oriented (G : Network V E D) (F : Finset E) (ρ : V → V)
    (U : Finset V) (A : Finset (E ⊕ E)) : Prop where
  subset : ∀ e ∈ A, und e ∈ F
  lands : ∀ e ∈ A, G.dst e ∈ U
  tails : ∀ e ∈ A, G.src e ∈ U
  disjoint : ∀ e, Sum.inl e ∈ A → Sum.inr e ∉ A
  unique : ∀ e ∈ A, ∀ j ∈ A, G.src e = G.src j → e = j
  exit : ∀ v ∈ U, ∀ W : Finset V, v ∈ W → ρ v ∉ W → ∃ e ∈ A, G.src e ∈ W ∧ G.dst e ∉ W ∧ ρ (G.src e) = ρ v

variable {ρ : V → V} {U : Finset V} {A : Finset (E ⊕ E)}
lemma Heads.same (h : G.Heads F ρ) (e : E ⊕ E) (he : und e ∈ F) : ρ (G.src e) = ρ (G.dst e) := by
  apply h.local_eq
  cases e with
  | inl j => exact mem_part.mpr (.step he .start)
  | inr j => exact mem_part.mpr (.back he .start)

lemma Oriented.more (h : G.Heads F ρ) (o : G.Oriented F ρ U A)
    {e : E ⊕ E} (he : und e ∈ F) (hu : G.src e ∉ U) (hv : G.dst e ∈ U) :
    G.Oriented F ρ (insert (G.src e) U) (insert e A) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact he
    · exact o.subset j h'
  · intro j hj
    refine mem_insert_of_mem ?_
    rcases mem_insert.mp hj with rfl|h'
    · exact hv
    · exact o.lands j h'
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (o.tails j h')
  · intro j hj hj'
    rcases mem_insert.mp hj with rfl|h' <;> rcases mem_insert.mp hj' with hh|hh
    · contradiction
    · exact hu (o.lands _ hh)
    · subst e; exact hu (o.lands _ h')
    · exact o.disjoint _ h' hh
  · intro j hj k hk heq
    rcases mem_insert.mp hj with rfl|h' <;> rcases mem_insert.mp hk with h₁|h₁
    · exact h₁.symm
    · exact (hu (heq.symm ▸ o.tails k h₁)).elim
    · subst e; exact (hu (heq ▸ o.tails j h')).elim
    · exact o.unique j h' k h₁ heq
  · intro w hw W hW hn
    obtain hh|hh := mem_insert.mp hw
    · subst w
      by_cases hm : G.dst e ∈ W
      · rw [h.same e he] at hn ⊢
        obtain ⟨j,hj,h'⟩ := o.exit _ hv W hm hn
        exact ⟨j,mem_insert_of_mem hj,h'⟩
      exact ⟨e,mem_insert_self ..,hW,hm,rfl⟩
    obtain ⟨j,hj,h'⟩ := o.exit _ hh W hW hn
    exact ⟨j,mem_insert_of_mem hj,h'⟩

lemma Heads.build [Fintype E] (h : G.Heads F ρ) : ∃ A, G.Oriented F ρ univ A := by
  let L := univ.filter (fun U : Finset V => (∀ v, ρ v ∈ U) ∧ ∃ A, G.Oriented F ρ U A)
  have he : G.Oriented F ρ (univ.image ρ) ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,by simp,?_⟩
    intro w hw W hW hn
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact (hn ((h.local_eq v _ (h.inside v)) ▸ hW)).elim
  obtain ⟨U,hu,hmax⟩ := L.exists_max_image card
    ⟨_,mem_filter.mpr ⟨mem_univ _,fun _ => mem_image_of_mem ρ (mem_univ _),_,he⟩⟩
  obtain ⟨hρ,A,o⟩ := (mem_filter.mp hu).2
  have hc : G.closed F U := by
    have hh (e) (he : und e ∈ F) (hv : G.dst e ∈ U) : G.src e ∈ U := by
      by_contra hn
      have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,
        fun v => mem_insert_of_mem (hρ v),_,Oriented.more h o he hn hv⟩)
      rw [card_insert_of_notMem hn] at hh
      omega
    exact fun j hj => ⟨hh (.inr j) hj,hh (.inl j) hj⟩
  have eqU : U = univ := eq_univ_iff_forall.mpr fun v =>
    ((mem_part.mp (h.inside v)).stays U hc).mpr (hρ v)
  exact ⟨A,eqU ▸ o⟩

lemma choose_heads (G : Network V E D) (F : Finset E) : ∃ ρ, G.Heads F ρ := by
  let pick (U : Finset V) (hu : U.Nonempty) := hu.choose
  let ρ v := pick (G.part F v) ⟨v,G.self_part F v⟩
  refine ⟨ρ,fun v => (show (G.part F v).Nonempty from ⟨v,G.self_part F v⟩).choose_spec,?_⟩
  intro u v hv
  unfold ρ
  congr 1
  exact (part_eq hv).symm

lemma Heads.matching (h : G.Heads F ρ) (hs : G.feasible F) (i) :
    ρ (G.first i) = ρ (G.second i) :=
  h.local_eq _ _ (mem_part.mpr (feasible_iff.mp hs i))

def unit (A : Finset (E ⊕ E)) (e : E ⊕ E) : ℝ := if e ∈ A then 1 else 0
def rowUnit (G : Network V E D) (ρ : V → V) (A : Finset (E ⊕ E)) (u : V) (e : E ⊕ E) : ℝ :=
  if ρ (G.src e) = u then unit A e else 0

def orientedPoint (G : Network V E D) (ρ : V → V) (A : Finset (E ⊕ E)) : Point E D V where
  fwd h j := G.rowUnit ρ A h (.inl j)
  rev h j := G.rowUnit ρ A h (.inr j)
  p i h := if ρ (G.first i) = h then 1 else 0

omit [Fintype V] in
lemma unit_nn (A : Finset (E ⊕ E)) (e) : 0 ≤ unit A e := by unfold unit; split <;> norm_num

omit [Fintype V] in
lemma rowUnit_nn (G : Network V E D) (ρ A u e) : 0 ≤ G.rowUnit ρ A u e := by
  unfold rowUnit; split <;> first | apply unit_nn | exact le_rfl

omit [Fintype V] in
lemma Oriented.link (o : G.Oriented F ρ U A) (e) :
    unit A (.inl e) + unit A (.inr e) ≤ if e ∈ F then 1 else 0 := by
  by_cases h : Sum.inl e ∈ A
  · have he : e ∈ F := o.subset _ h
    simp [unit,h,he,o.disjoint e h]
  by_cases hh : Sum.inr e ∈ A
  · have he : e ∈ F := o.subset _ hh
    simp [unit,hh,he,h]
  simp [unit,h,hh];split <;> norm_num

variable [Fintype E]

omit [Fintype V] in
lemma arc_sum (G : Network V E D) (q : E ⊕ E → ℝ) (W) :
    G.outgoing (fun e => q (.inl e)) (fun e => q (.inr e)) W =
      ∑ e, if G.src e ∈ W ∧ G.dst e ∉ W then q e else 0 := by
  simp only [outgoing,src,dst,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
  congr 1

omit [Fintype V] in
lemma out_nn (G : Network V E D) (q : E ⊕ E → ℝ) (hq : ∀ e, 0 ≤ q e) (W) :
    0 ≤ G.outgoing (fun e => q (.inl e)) (fun e => q (.inr e)) W := by
  rw [arc_sum]
  exact sum_nonneg fun e _ => by split <;> first | apply hq | exact le_rfl

lemma Oriented.covers (o : G.Oriented F ρ univ A) (v W) (hv : v ∈ W) (hr : ρ v ∉ W) :
    1 ≤ G.outgoing (fun e => G.rowUnit ρ A (ρ v) (.inl e))
      (fun e => G.rowUnit ρ A (ρ v) (.inr e)) W := by
  obtain ⟨e,he,h₁,h₂,hh⟩ := o.exit v (mem_univ _) W hv hr
  rw [arc_sum]
  apply le_trans _ (single_le_sum (fun j _ => ?_) (mem_univ e))
  · simp [rowUnit,unit,hh,he,h₁,h₂]
  · split <;> first | apply rowUnit_nn | exact le_rfl

lemma Oriented.valid (o : G.Oriented F ρ univ A) (h : G.Heads F ρ) (hs : G.feasible F) :
    G.Valid id (G.orientedPoint ρ A) := by
  refine ⟨fun _ _ => rowUnit_nn ..,fun _ _ => rowUnit_nn ..,
    fun _ _ => by simp only [orientedPoint];split <;> norm_num,
    fun i => by simp [orientedPoint],?_⟩
  intro u i W hr hw
  change (if ρ (G.first i) = u then (1:ℝ) else 0) ≤ _
  split
  · next he =>
    subst u
    rcases hw with hw|hw
    · exact o.covers _ _ hw hr
    rw [h.matching hs i] at hr ⊢
    exact o.covers _ _ hw hr
  exact out_nn G (G.rowUnit ρ A u) (fun _ => rowUnit_nn ..) W

omit [Fintype E] in
lemma Oriented.le (o : G.Oriented F ρ univ A) (e) :
    (G.orientedPoint ρ A).total e ≤ if e ∈ F then 1 else 0 := by
  simpa [orientedPoint,Point.total,rowUnit,sum_add_distrib] using o.link e

def Binary (x : Point E D V) : Prop :=
  (∀ h e, x.fwd h e = 0 ∨ x.fwd h e = 1) ∧ (∀ h e, x.rev h e = 0 ∨ x.rev h e = 1) ∧
  (∀ i h, x.p i h = 0 ∨ x.p i h = 1)

omit [Fintype V] [Fintype E] in
lemma oriented_binary (G : Network V E D) (ρ A) : Binary (G.orientedPoint ρ A) := by
  have he (h e) : G.rowUnit ρ A h e = 0 ∨ G.rowUnit ρ A h e = 1 := by
    unfold rowUnit unit
    split_ifs <;> simp
  exact ⟨fun _ _ => he ..,fun _ _ => he ..,fun _ _ => by simp only [orientedPoint];split <;> simp⟩

theorem feasible.integral (hs : G.feasible F) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    ∃ x : Point E D V, G.Valid id x ∧ Binary x ∧ budget c x.total ≤ price c F := by
  obtain ⟨ρ,h⟩ := G.choose_heads F
  obtain ⟨A,o⟩ := h.build
  refine ⟨_,o.valid h hs,G.oriented_binary _ _,?_⟩
  calc
    _ ≤ ∑ e, c e * (if e ∈ F then 1 else 0) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (o.le e) (hc e)
    _ = _ := by simp [price,mul_ite]

end ForestBCR.Network
