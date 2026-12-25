import ForestBCR.RayFibre

/-!
# Physical realization of the lifted groups

The raw input refers to individual tokens and their actual parent
contacts. An initial offer is retained even if the corresponding token
was itself allocated to another parent. Thus grouping does not alter
the supplied prefix prices.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Plan
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R G U I T J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [Fintype U]
    [LinearOrder J] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {S : Finset (D × Bool)} {c : E → ℝ} {θ : ℝ}

section
variable [Fintype T]
def span (p : H.Plan l k L S v I U) (x : U) := H.rayTime k L (p.row x) (p.loc x)
def age (p : H.Plan l k L S v I U) (x : U) :=
  match p.owner x with
  | none => 0
  | some j => H.G.meetTime L j

def bill (p : H.Plan l k L S v I U) (c : E → ℝ) (x : U) : ℝ :=
  if p.owner x = none then 0 else price (arcCost c) (p.left x) + price (arcCost c) (p.right x)

structure Descent (p : H.Plan l k L S v I U) (c : E → ℝ) (y : U) (z : ℝ → V) : Prop where
  rest : link H.G c (p.age y +
    (if (p.owner y).isSome then H.excessPrice L (p.row y) c (p.left y) else 0))
    z (site (H.root (p.row y)))
  original : p.owner y ≠ none → p.tag y = none
  Apath : ∀ j, p.owner y = some j →
    Route H.G.src H.G.dst (H.root (p.row y)) (l.a (p.row y) j) (p.left y)
  Bpath : ∀ j, p.owner y = some j →
    Route H.G.src H.G.dst (H.root (p.row y)) (l.b (p.row y) j) (p.right y)
  onPath : ∀ j, p.owner y = some j → ∀ θ, 0 < θ → θ ≤ 1 →
    H.G.part ((p.left y).image und) (z θ) = H.G.part ((p.left y).image und) (H.root (p.row y))

structure Routes (p : H.Plan l k L S v I U) (c : E → ℝ) (θ : ℝ) where
  stop : U → ℝ → V
  offer : U → Set (ℝ → V)
  cost : U → ℝ
  failed : U → Prop
  nn : ∀ x t, p.owner x = none → p.token x = some t → (v.v t).full → 0 ≤ (v.v t).v
  price : ∀ x t, p.owner x = none → p.token x = some t →
    cost x ≤ if (v.v t).full then (1+θ)*p.span x + (v.v t).v else B'*p.span x
  base : ∀ y, p.d.terminal y → 0 < p.d.mass y → funds c (p.bill c y) (fun t N =>
    (∀ u : D × Bool, p.owner y = some u.1 → H.holder N u = H.G.part N (stop y t)) ∧
    ∀ f ∈ (if p.owner y = none then {stop y} else offer y : Set (ℝ → V)),
      H.G.part N (f t) = H.G.part N (stop y t))
  piece : ∀ x, p.owner x = none → 0 < p.d.mass x → funds c (cost x) (fun t N =>
    H.holder N (p.loc x) = H.G.part N (stop x t) ∧
    ∀ f ∈ offer x, H.G.part N (f t) = H.G.part N (stop x t))
  takes : ∀ y x, 0 < p.d.take y x → stop x ∈ offer y ∧
    (p.owner y = none → p.span x < p.span y)
  wins : ∀ x t y, p.owner x = none → 0 < p.d.mass x → 0 < p.d.mass y → p.token x = some t →
    (x = y ∧ p.d.terminal y ∨ 0 < p.d.take y x ∧ p.owner y ≠ none) →
    (v.v t).full → ¬failed x → p.age y < p.span x → p.Descent c y (stop x)
end

namespace Fibres
variable [Fintype T] {p : H.Plan l k L S v I U} (f : p.Fibres G) (z : p.Routes c θ)
omit [Fintype T] in
section

lemma span_atom (i u) (hu : u ∈ f.labels i) :
    p.span (f.atom i u) = H.rayTime k L (p.row (f.leader i)) u := by
  obtain ⟨hm,_,hl⟩ := f.atom_spec i _ hu
  rw [span,hl,f.row hm]

lemma position (i u) (hu : u ∈ f.labels i) :
    (f.atom i u = f.leader i ∧ p.d.terminal (f.leader i) ∨
      0 < p.d.take (f.leader i) (f.atom i u) ∧ p.owner (f.leader i) ≠ none) ∨
    ∃ t ∈ f.labels i, H.rayTime k L (p.row (f.leader i)) u <
      H.rayTime k L (p.row (f.leader i)) t ∧ z.stop (f.atom i u) ∈ z.offer (f.atom i t) := by
  obtain ⟨hm,_,_⟩ := f.atom_spec i _ hu
  rcases eq_or_ne (f.atom i u) (f.leader i) with h|h
  · exact Or.inl (Or.inl ⟨h,f.stop i⟩)
  obtain ⟨y,hy,hp⟩ := (f.step hm h).2.2
  by_cases ho : p.owner y = none
  · have hr : y ∈ f.rays i := mem_filter.mpr ⟨hy,ho⟩
    refine Or.inr ⟨p.loc y,mem_image_of_mem _ hr,?_,?_⟩
    · rw [← f.span_atom _ _ hu,← f.row hy]
      exact (z.takes _ _ hp).2 ho
    rw [f.atom_eq hr];exact (z.takes _ _ hp).1
  have he := f.unique hy (p.own y ho)
  rw [he] at hp ho
  exact Or.inl (Or.inr ⟨hp,ho⟩)

def attachment (i : G) : f.family.Attachment k L c i (f.tags.bill c i)
    (fun u => z.cost (f.atom i u)) where
  anchor := z.stop (f.leader i)
  terminal := if p.owner (f.leader i) = none then {z.stop (f.leader i)} else z.offer (f.leader i)
  stop u := z.stop (f.atom i u)
  offer u := z.offer (f.atom i u)
  base := z.base _ (f.stop i) ((f.pos i).trans_le (f.each (f.mem i)))
  piece u hu := by
    obtain ⟨hm,hn,he⟩ := f.atom_spec i u hu
    have hh := z.piece _ hn ((f.pos i).trans_le (f.each hm))
    rw [he] at hh
    exact hh
  matched u hu := by
    rcases f.position z _ _ hu with (⟨he,_⟩|⟨hp,ho⟩)|h
    · left
      have hh := (f.atom_spec i u hu).2.1
      rw [he] at hh ⊢
      rw [ite_eq_left hh]
      exact Set.mem_singleton _
    · left;rw [ite_eq_right ho];exact (z.takes _ _ hp).1
    exact Or.inr h


def failed (i : G) := (f.labels i).filter (fun u => z.failed (f.atom i u))

lemma descend (i u) (hu : u ∈ f.labels i) (hl : (f.attachment z i).leader u)
    (hf : f.allocation.full i u) (hs : u ∉ f.failed z i)
    (ht : f.family.height L i < H.rayTime k L (f.family.row i) u) :
    p.Descent c (f.leader i) (z.stop (f.atom i u)) := by
  obtain ⟨hm,hn,he⟩ := f.atom_spec i _ hu
  obtain ⟨t,ht',hw⟩ := hf
  exact z.wins _ _ _ hn ((f.pos _).trans_le (f.each hm)) ((f.pos _).trans_le (f.each (f.mem i))) ht'
    ((f.position z _ _ hu).resolve_right hl.2) hw
    (fun h => hs (mem_filter.mpr ⟨hu,h⟩))
    (by rw [f.span_atom _ _ hu];exact ht)

def pieces : f.family.Pieces l k L c S v θ where
  z := f.tags
  f := f.allocation
  walk i u := z.cost (f.atom i u)
  failed := f.failed z
  kept i u hu := by
    obtain ⟨_,hn,he⟩ := f.atom_spec i u hu
    exact he ▸ p.kept _ hn
  nn i u hu := by
    obtain ⟨_,hn,_⟩ := f.atom_spec i u hu
    obtain ⟨t,ht,_⟩ := f.time i u hu
    simp only [Family.Allocation.surplus,Family.Allocation.value,allocation,ht,Option.elim_some]
    split;apply z.nn _ _ hn ht;assumption;exact le_rfl
  price i u hu := by
    obtain ⟨_,hn,_⟩ := f.atom_spec i u hu
    obtain ⟨t,ht,_⟩ := f.time i u hu
    have hh := z.price _ _ hn ht
    rw [f.span_atom i u hu] at hh
    simp only [Family.Allocation.long,Family.Allocation.short,
      Family.Allocation.surplus,Family.Allocation.value,Family.Allocation.full,
      allocation,ht,Option.elim_some,family]
    split at hh <;> rename_i hh' <;> simpa [hh'] using hh
  attached := f.attachment z
  passage i u hu hl hf hs ht :=
    let h := f.descend z i u hu hl hf hs ht
    let hs' := f.atom_spec i u hu
    { stop := z.stop (f.atom i u)
      pre := by
        have hx := z.piece _ hs'.2.1 ((f.pos i).trans_le (f.each hs'.1))
        rw [hs'.2.2] at hx
        exact funds.modify hx le_rfl fun _ _ h' => h'.1
      rest := h.rest
      original := h.original
      Apath := h.Apath
      Bpath := h.Bpath
      onPath := h.onPath }

theorem failure_total :
    (f.pieces z).failures = ∑ x with p.owner x = none ∧ z.failed x, p.d.mass x * p.span x := by
  have hh := f.at_rays (fun x => if z.failed x then p.span x else 0)
  rw [← filter_filter,sum_filter]
  simp only [mul_ite,mul_zero] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i _ => congrArg (f.mass i * ·) ?_
  change ∑ u ∈ f.labels i with u ∈ f.failed z i, H.rayTime k L (p.row (f.leader i)) u = _
  rw [sum_filter]
  refine sum_congr rfl fun u hu => ?_
  simp [failed,hu,f.span_atom i u hu]

end
end Fibres
end ForestBCR.Pruning.Run.Plan
end
