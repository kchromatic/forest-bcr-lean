import ForestBCR.PolyCatalog

/-! # Interface to the two directed packing procedures -/
namespace ForestBCR.Poly.Paired
open Turing.MultiTapeTM Network Finset Pruning Run Selection Window
open scoped Classical

abbrev Weighted := Node × ℚ
abbrev Paths := List Weighted
abbrev weightedEnc := encProd nodeEnc encRat
abbrev pathsEnc := encList weightedEnc
abbrev pairPathsEnc := encProd pathsEnc pathsEnc

def pathAt (l : Paths) (j : Fin l.length) := l.getD j.val (blank,0)

variable {n m d : ℕ}

def ListWitness (l : Paths) (u : Fin n → Fin d → AP (Fin m) → ℝ) :=
  (∀ j, 0 ≤ (pathAt l j).2) ∧
  ∃ f : Fin l.length → Fin n × AP (Fin m),
    (∀ j, 0 < (pathAt l j).2 →
      (pathAt l j).1.1.1 < d ∧ (pathAt l j).1.1.2 = (f j).1.val ∧
        edges m (pathAt l j).1.2 = directedPath (f j)) ∧
    ∀ (i : Fin d) (y : Fin n × AP (Fin m)),
      ∑ j : Fin l.length with (pathAt l j).1.1.1 = i.val ∧ f j = y,
        ((pathAt l j).2 : ℝ) = u y.1 i y.2

def PathWitness {G : Network (Fin n) (Fin m) (Fin d)} {p : RatPoint m d n}
    (_hp : G.Valid id p.real) (c : Fin m → ℚ)
    (L : List (Phase (Fin n) (Fin m))) (z : Paths × Paths) : Prop :=
  let _ := priorityOrder (request G c p) d
  ∃ u : Lists G id p.real, (∀ a ∈ L, u.outside a.prior) ∧
    ListWitness z.1 u.u ∧ ListWitness z.2 u.w

end ForestBCR.Poly.Paired
