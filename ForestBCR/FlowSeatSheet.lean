import ForestBCR.FlowSeatTotal

/-! # Instantiating owner loads on any encoded sheet -/
noncomputable section
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params Routing
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    {C : Type} [Fintype C] (k : Finset (Fin m) → Finset (Fin n) → Fin d)
    (q : SheetAt G c p hp hist k C) (i : C) (s : Mask) (he : let _ := priorityOrder (request G c p) d; edges m s = q.phase i)
    (e : Fin m ⊕ Fin m) (o : PairTag n d m)

local notation "ord" => priorityOrder (request G c p) d
local notation "H₀" => @mkRun _ _ _ _ _ _ _ _ ord _ _ _ _ _ hist hp
local notation "a₀" => request G c p
local notation "e₀" => number G c p
local notation "z₀" => arrange G c p hp hist k hlog q i

include he

private theorem eq_value {A : Type}
    (f : ∀ (P : Finset (Fin m)) (_ : ∃ t ∈ L, t.prior = P), A) :
    let _ := ord
    f (edges m s) (he.symm ▸ q.mem i) = f (q.phase i) (q.mem i) := by
  let _ := ord
  intro _
  let g (z : {P : Finset (Fin m) // ∃ t ∈ L, t.prior = P}) := f z.1 z.2
  have hh : (⟨edges m s,he.symm ▸ q.mem i⟩ : {P : Finset (Fin m) // ∃ t ∈ L, t.prior = P}) =
      ⟨q.phase i,q.mem i⟩ := Subtype.ext he
  exact congrArg g hh

theorem cap_eq :
    let _ := ord
    (capacity a₀ s (stamp (q.label i)) (q.row i).val (e₀ e).val : ℝ) = q.cap i e := by
  let _ := ord
  intro _
  have hx := capacity_eq G c p hp hist s (q.row i) (q.label i) e
  rw [he] at hx
  exact hx

theorem reserved_eq :
    let _ := ord
    (occupied a₀ s (stamp (q.label i)) (q.row i).val (e₀ e).val : ℝ) =
      ∑ j, (z₀).traffic j e := by
  let _ := ord
  intro _
  have hx := occupied_eq G c p hp hist hlog s (he.symm ▸ q.mem i) (q.row i) (q.label i) e
  exact hx.trans (eq_value G c p hp hist k q i s he
    (fun P h => ∑ j, (seats G c p hp hist (q.row i) (q.label i) hlog P h).traffic j e))

theorem offer_eq :
    let _ := ord
    (room a₀ s (stamp (q.label i)) (q.row i).val (named G c p o) (e₀ e).val : ℝ) =
      (z₀).room e o := by
  let _ := ord
  intro _
  have hx := room_eq G c p hp hist hlog s (he.symm ▸ q.mem i) (q.row i) (q.label i) e o
  exact hx.trans (eq_value G c p hp hist k q i s he
    (fun P h => (seats G c p hp hist (q.row i) (q.label i) hlog P h).room e o))

theorem ready_eq (ho : 0 < bill G c p o) :
    let _ := ord
    present a₀ s (stamp (q.label i)) (q.row i).val (named G c p o) (e₀ e).val = true ↔
      (z₀).accepts o e := by
  let _ := ord
  intro _
  have hx := present_eq G c p hp hist hlog s (he.symm ▸ q.mem i) (q.row i) (q.label i) e o ho.ne'
  exact hx.trans (Iff.of_eq (eq_value G c p hp hist k q i s he
    (fun P h => (seats G c p hp hist (q.row i) (q.label i) hlog P h).accepts o e)))

end ForestBCR.Poly.OwnerIndex
