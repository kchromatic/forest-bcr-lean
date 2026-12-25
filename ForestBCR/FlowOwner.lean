import ForestBCR.FlowOwnerMeta

/-!
# Binary owner lists and sheet interface

The hypotheses in Indexed are all established for the original instance
and the actual growth history by indexed. This interface permits use in
the general sheet construction without unfolding a particular run or
linear order.
-/
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Sheet.Children Flow Window
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) {C : Type} [Fintype C]
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
local notation "a₀" => request G c p
local notation "e₀" => number G c p

section Abstract
variable [LinearOrder (Fin d)] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
    {l : Lists H.G H.root H.x} {y : Family.Supplements H} {q : H.Sheet k L C}

structure Indexed (z : q.Owners l y) : Prop where
  keys : ∀ x, x ∈ tags a₀ ↔ ∃ o, 0 < Owners.mass l y o ∧ named G c p o = x
  mass : ∀ o, (weight a₀ (named G c p o) : ℝ) = Owners.mass l y o
  cap : ∀ i s, edges m s = q.phase i → ∀ e,
    (capacity a₀ s (stamp (q.label i)) (q.row i).val (e₀ e).val : ℝ) = q.cap i e
  reserved : ∀ i s, edges m s = q.phase i → ∀ e,
    (occupied a₀ s (stamp (q.label i)) (q.row i).val (e₀ e).val : ℝ) = ∑ j, (z i).traffic j e
  ready : ∀ i s, edges m s = q.phase i → ∀ e o, 0 < Owners.mass l y o →
    (present a₀ s (stamp (q.label i)) (q.row i).val (named G c p o) (e₀ e).val ↔
      (z i).accepts o e)
  room : ∀ i s, edges m s = q.phase i → ∀ e o,
    (OwnerIndex.room a₀ s (stamp (q.label i)) (q.row i).val (named G c p o) (e₀ e).val : ℝ) =
      (z i).room e o

theorem Indexed.index {z : q.Owners l y} (b : Indexed G c p z) :
    ∃ f : {o // 0 < Owners.mass l y o} ≃ Fin (tags a₀).length,
      ∀ o, (tags a₀).get (f o) = named G c p o.val := by
  let T := {o // 0 < Owners.mass l y o}
  have hh (o : T) : named G c p o.val ∈ tags a₀ := (b.keys _).mpr ⟨o,o.property,rfl⟩
  let f (o : T) := (⟨(tags a₀).idxOf (named G c p o.val),List.idxOf_lt_length_of_mem (hh o)⟩ :
    Fin (tags a₀).length)
  have he (o : T) : (tags a₀).get (f o) = named G c p o.val := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hh o))
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,he⟩
  · intro o p' h
    exact Subtype.ext (named_injective G c p (by rw [← he o,← he p',h]))
  intro j
  obtain ⟨o,ho,h⟩ := (b.keys _).mp (List.get_mem (tags a₀) j)
  exact ⟨⟨o,ho⟩,(List.nodup_iff_injective_get.mp (tags_nodup a₀)) ((he _).trans h)⟩

end Abstract

theorem indexed (hp : G.Valid id p.real) (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history a₀ = schedule L) (q : SheetAt G c p hp hist k C) :
    let _ := priorityOrder a₀ d
    Indexed G c p (arrange G c p hp hist k hlog q) := by
  let _ := priorityOrder a₀ d
  intro _
  refine ⟨owners G c p hp hist,owner_weight G c p hp hist,?_,?_,?_,?_⟩
  · exact cap_eq G c p hp hist k q
  · exact reserved_eq G c p hp hist hlog k q
  · intro i s he e o ho
    exact ready_eq G c p hp hist hlog k q i s he e o
      (ho.trans_eq (mass_eq G c p hp hist o).symm)
  exact offer_eq G c p hp hist hlog k q

def binary := tags ∘ unpack

theorem binary_bits :
    ∃ (C d k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      ∀ a, let bound := C * ((binaryRequest a).length + 1) ^ d
           tm.ComputesInTimeAndSpace (binaryRequest a) (listEnc (binary a)) bound bound :=
  computableInPolyTime_exists_timeAndSpace (tags_time.comp unpack_time)

end ForestBCR.Poly.OwnerIndex
