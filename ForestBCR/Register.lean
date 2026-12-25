import ForestBCR.Scans
import ForestBCR.RayAllocation

/-! # The common token set for the two scans -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Restoration Params Segments Routing ForestBCR.Window
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {u : D × Bool} {r : R} [LinearOrder J] [Fintype J]

structure Register (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (S : Finset (D × Bool)) (J : Type) [LinearOrder J] where
  row : J → R
  label : J → D × Bool
  survives : ∀ j, label j ∈ S
  positive : ∀ j, 0 < H.rayTime k L (row j) (label j)
  unique : ∀ i j, row i = row j → label i = label j → i = j
  all : ∀ r u, u ∈ S → 0 < H.rayTime k L r u → ∃ j, row j = r ∧ label j = u
  order : ∀ i j, i < j → H.rayTime k L (row i) (label i) ≤ H.rayTime k L (row j) (label j)

  /-- A register may be furnished with a path decomposition. Invalid
  proposals are ignored. This lets a verified machine supply sparse
  paths while keeping the result applicable over the reals. -/
  raw : J → AP E → ℝ := fun _ _ => 0

namespace Register

abbrev Index (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (S : Finset (D × Bool)) :=
  {p : R × (D × Bool) // p.2 ∈ S ∧ 0 < H.rayTime k L p.1 p.2}

@[instance_reducible]
def ordering (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (S : Finset (D × Bool)) : LinearOrder (Index H k L S) :=
  LinearOrder.lift' (fun j => toLex (H.rayTime k L j.val.1 j.val.2,Fintype.equivFin _ j))
    (fun _ _ h => (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) h))

def canonical (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (S : Finset (D × Bool)) : letI := ordering H k L S; H.Register k L S (Index H k L S) :=
  letI := ordering H k L S
  { row := fun j => j.val.1
    label := fun j => j.val.2
    survives := fun j => j.property.1
    positive := fun j => j.property.2
    unique := fun _ _ h h' => Subtype.ext (Prod.ext h h')
    all := fun r u h h' => ⟨⟨(r,u),h,h'⟩,rfl,rfl⟩
    order := by
      intro i j h
      by_contra! hh
      have hh' : j < i := Prod.Lex.left _ _ hh
      exact h.not_ge hh'.le }

variable (b : H.Register k L S J)

def earlier (j : J) : H.Previous k L (b.row j) S (b.label j) J where
  active := univ.filter (fun i => i < j ∧ b.row i = b.row j)
  label := b.label
  survives := b.survives j
  positive := b.positive j
  distinct _ hi _ hv := b.unique _ _ ((mem_filter.mp hi).2.2.trans (mem_filter.mp hv).2.2.symm)
  good i hi := ⟨b.survives i,fun h => (mem_filter.mp hi).2.1.ne (b.unique _ _ (mem_filter.mp hi).2.2 h)⟩
  smaller i hi := by
    obtain ⟨_,h,hr⟩ := mem_filter.mp hi
    have hh := And.intro (b.positive i) (b.order i j h)
    rwa [hr] at hh

def Flow (j : J) (w : AP E → ℝ) :=
  (∀ B, 0 ≤ w B) ∧
  (∀ B, w B ≠ 0 → Route H.G.src H.G.dst (H.root (b.row j)) (H.loc (b.label j)) B) ∧
  (∑ B, w B) = H.mass (b.row j) (b.label j) ∧
  ∀ e, (∑ B, if e ∈ B then w B else 0) ≤ arcs H.x (b.row j) e

omit [Fintype J] in
theorem flows (j : J) : ∃ w, b.Flow j w := by
  let r := b.row j
  let u := b.label j
  obtain ⟨w,hw⟩ := H.valid.levels r (fun _ : Unit => u.1) (fun _ => H.loc u) (fun _ => by
    unfold loc tip;split <;> simp) (fun _ => 0) (fun _ => H.mass r u)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim) (fun _ => le_rfl)
    (fun _ => H.valid.p _ _) (fun _ => le_rfl)
  refine ⟨w (),hw.nn (),hw.support (),by simpa using hw.amount (),?_⟩
  intro e
  have he := hw.cap e
  rw [Fintype.sum_unique] at he
  refine le_trans (le_of_eq (sum_congr rfl fun B _ => ?_)) he
  by_cases h : e ∈ B <;> simp [h]

def wt (j : J) := if b.Flow j (b.raw j) then b.raw j else (b.flows j).choose
omit [Fintype J] in
theorem flow (j : J) : b.Flow j (b.wt j) := by
  unfold wt
  split
  · assumption
  exact (b.flows j).choose_spec
abbrev Tag := Σ j : J, {B : AP E // b.wt j B ≠ 0}

def mass (t : b.Tag) := b.wt t.1 t.2.val
def path (t : b.Tag) := t.2.val
def xrow (t : b.Tag) := b.row t.1
def name (t : b.Tag) := b.label t.1

omit [Fintype J] in
theorem nn (t : b.Tag) : 0 ≤ b.mass t := (b.flow _).1 _
omit [Fintype J] in
theorem valid (t : b.Tag) : Route H.G.src H.G.dst (H.root (b.xrow t)) (H.loc (b.name t))
    (b.path t) := (b.flow _).2.1 _ t.2.property

theorem sum_tag (j : J) (p : AP E → Prop) [DecidablePred p] :
    (∑ t : b.Tag with t.1 = j ∧ p (b.path t), b.mass t) =
      ∑ B, if p B then b.wt j B else 0 := by
  rw [sum_filter,Fintype.sum_sigma,sum_eq_single j]
  · simp only [path,mass,true_and]
    let F (B : AP E) := if p B then b.wt j B else 0
    rw [← sum_subtype (univ.filter fun B => b.wt j B ≠ 0) (p:=fun B => b.wt j B ≠ 0)
      (fun B => by simp) F]
    apply Fintype.sum_subset
    intro B h
    exact mem_filter.mpr ⟨mem_univ _,fun he => h (by simp [F,he])⟩
  · intro k _ h
    simp [h]
  · simp

theorem one_cap (j : J) (e : E ⊕ E) :
    (∑ t : b.Tag with t.1 = j ∧ e ∈ b.path t, b.mass t) ≤ arcs H.x (b.row j) e := by
  rw [b.sum_tag j (fun B => e ∈ B)]
  exact (b.flow j).2.2.2 e

theorem cap (r : R) (u : D × Bool) (e : E ⊕ E) :
    (∑ t : b.Tag with b.xrow t = r ∧ b.name t = u ∧ e ∈ b.path t, b.mass t) ≤ arcs H.x r e := by
  by_cases h : ∃ j, b.row j = r ∧ b.label j = u
  · obtain ⟨j,rfl,rfl⟩ := h
    apply le_trans _ (b.one_cap j e)
    refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => b.nn _)
    obtain ⟨_,hr,hl,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,b.unique _ _ hr hl,he⟩
  rw [sum_eq_zero (fun t ht => (h ⟨t.1,(mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2.1⟩).elim)]
  exact H.valid.arc_nn .. 

theorem amount (r : R) (u : D × Bool) (hu : u ∈ S) (hl : 0 < H.rayTime k L r u) :
    (∑ t with b.xrow t = r ∧ b.name t = u, b.mass t) = H.mass r u := by
  obtain ⟨j,rfl,rfl⟩ := b.all r u hu hl
  have he (t : b.Tag) : b.xrow t = b.row j ∧ b.name t = b.label j ↔ t.1 = j :=
    ⟨fun h => b.unique _ _ h.1 h.2,fun h => by simp [xrow,name,h]⟩
  simp only [he]
  simpa using (b.sum_tag j (fun _ => True)).trans (by simpa using (b.flow j).2.2.1 :
    (∑ B, if True then b.wt j B else 0) = H.mass (b.row j) (b.label j))

end Register
end ForestBCR.Pruning.Run
