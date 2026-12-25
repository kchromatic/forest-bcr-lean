import ForestBCR.PolyLedgerRates

/-! # Exact atom indices and their encoded masses -/
namespace ForestBCR.Poly.Ledger.Lists
open Finset Network Pruning Run Sheet.Children
open scoped Classical
noncomputable section
variable {n m d : ℕ} {I J T C : Type} [LinearOrder (Fin d)]
  [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype T] [Fintype C]
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {l : Window.Lists H.G H.root H.x}
  {y : Family.Supplements H} {L : List (Phase (Fin n) (Fin m))}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {v : Ray.Tokens J T}
  {s : H.Sheet k L C} {w : s.Rays v} {b : Sheet.Children w I} {M : b.Marks}
  {a : s.Owners l y} {x θ : ℝ} {D : Data} {c : Fin m → ℚ}
variable (h : Lists b a x D) (z : EndsAt M (realWeights c) x θ)
abbrev Atoms (n d m : ℕ) (T : Type) := Atom (Fin n) (Fin d) (Fin m) T

def name : Atoms n d m T → ℕ
  | .inl o => if po : 0 < Owners.mass l y o then site D (h.own ⟨o,po⟩) else 0
  | .inr (t,b) => dest D (h.tag t) b

local notation "μ" => Sheet.Children.grams b a x
local notation "R" => Couple.row (matrix D)

omit [Fintype I] in
theorem mass (u : Atoms n d m T) (hu : 0 < μ u) :
    (((R) (h.name u)).2.1.1:ℝ) = μ u := by
  rcases u with o|⟨t,_|_⟩
  · have ho : 0 < Owners.mass l y o := hu
    rw [name,dite_eq_left ho,owner_row]
    exact (h.owners ⟨o,ho⟩).1
  · rw [name,ray_row]
    exact h.paid_eq t
  rw [name,ray_row]
  change (((terminal D.2 (h.tag t).val).2.1.1 - paid D (h.tag t).val : ℚ):ℝ) = _
  rw [Rat.cast_sub,h.paid_eq,(h.rays t).1]
  rfl

omit [Fintype I] in
theorem unique (u u' : Atoms n d m T) (hu : 0 < μ u) (hv : 0 < μ u')
    (he : h.name u = h.name u') : u = u' := by
  rcases u with o|⟨t,b⟩ <;> rcases u' with o'|⟨t',b'⟩
  · rw [name,name,dite_eq_left (show 0 < Owners.mass l y o from hu),
      dite_eq_left (show 0 < Owners.mass l y o' from hv)] at he
    exact congrArg Sum.inl (congrArg Subtype.val (h.own.injective (site_inj D _ _ he)))
  · rw [name,name,dite_eq_left (show 0 < Owners.mass l y o from hu)] at he
    exact (disjoint D _ _ _ he).elim
  · rw [name,name,dite_eq_left (show 0 < Owners.mass l y o' from hv)] at he
    exact (disjoint D _ _ _ he.symm).elim
  rw [name,name] at he
  obtain ⟨hh,rfl⟩ := dest_inj D _ _ _ _ he
  rw [h.tag.injective hh]

omit [Fintype I] in
theorem index (i : ℕ) : i ∈ Couple.nodes (matrix D) ↔
    ∃ u : Atoms n d m T, 0 < μ u ∧ h.name u = i := by
  rw [Couple.nodes,List.mem_filter,List.mem_range,decide_eq_true_eq,← Rat.cast_pos (K:=ℝ)]
  constructor
  · rintro ⟨hi,hp⟩
    rcases Ledger.index D hi with ⟨j,b,rfl⟩|⟨j,rfl⟩
    · obtain ⟨t,rfl⟩ := h.tag.surjective j
      refine ⟨.inr (t,b),?_,rfl⟩
      rw [ray_row] at hp
      cases b
      · exact hp.trans_eq (h.paid_eq t)
      change 0 < (((terminal D.2 (h.tag t).val).2.1.1 - paid D (h.tag t).val : ℚ):ℝ) at hp
      rw [Rat.cast_sub,h.paid_eq,(h.rays t).1] at hp
      exact hp
    obtain ⟨o,rfl⟩ := h.own.surjective j
    exact ⟨.inl o.val,o.property,by rw [name,dite_eq_left o.property]⟩
  rintro ⟨u,hu,rfl⟩
  refine ⟨?_,hu.trans_eq (h.mass _ hu).symm⟩
  rcases u with o|⟨t,b⟩
  · rw [name,dite_eq_left (show 0 < Owners.mass l y o from hu)]
    exact site_lt _ _
  exact dest_lt _ _ _

omit [Fintype I] in
theorem terminal_eq (u : Atoms n d m T) (hu : 0 < μ u) :
    (((R) (h.name u)).1.1 ↔ free u) := by
  rcases u with o|⟨t,b⟩
  · rw [name,dite_eq_left (show 0 < Owners.mass l y o from hu),owner_row]
    exact iff_of_true rfl trivial
  rw [name,ray_row];rfl

omit [Fintype I] in
theorem label_eq (u : Atoms n d m T) (hu : 0 < μ u) :
    ((R) (h.name u)).1.2 = (b.key (forget u)).elim 0 (fun i => h.id i + 1) := by
  rcases u with o|⟨t,b⟩
  · rw [name,dite_eq_left (show 0 < Owners.mass l y o from hu),owner_row]
    exact h.olab _
  rw [name,ray_row];exact h.rlab _

end
end ForestBCR.Poly.Ledger.Lists
