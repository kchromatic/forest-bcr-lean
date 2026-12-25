import ForestBCR.ChartMesh
import ForestBCR.ScanMasks

/-! # Exact path encodings for the two stopping rules -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning
open Scan (Anchor anchorEnc)
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
abbrev Piece := ℚ × Anchor
abbrev pieceEnc := encProd encRat anchorEnc
abbrev PathData := List Piece
abbrev pathEnc := encList pieceEnc

def home (i : ℕ) : Anchor := (i,i,0)
def readAt (i : ℕ) (l : PathData) (t : ℕ) := (home i :: l.map Prod.snd).getD t (0,0,0)

variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {L : List (Phase (Fin n) (Fin m))}
  {c : Fin m → ℝ} {i r : Fin n}

structure At (w : Anchor) (y : Sample G L r) : Prop where
  left : w.1 = y.a.val
  right : w.2.1 = y.b.val
  coord : (w.2.2 : ℝ) = y.t
  geodesic : Node.OnPath r y.a y.b y.t y.pt

structure Matches (l : PathData) (f : Trace G c L r i) : Prop where
  cells : l.length = f.n
  payment : ∀ t < f.n, ((l.getD t (0,(0,0,0))).1 : ℝ) = f.length t
  samples : ∀ t ≤ f.n, At (readAt i.val l t) (f.p t)

end ForestBCR.Poly.Chart
