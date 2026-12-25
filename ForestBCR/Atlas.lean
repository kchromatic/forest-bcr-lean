import ForestBCR.ChartBatch
import ForestBCR.LocationWindows

/-! # Machine representation of elementary location intervals -/
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

abbrev Row := (Mask × ℕ × Tip) × ℚ × ℚ
abbrev rowEnc := encProd (encProd maskEnc (encProd encUnary tipEnc)) (encProd encRat encRat)
abbrev rowsEnc := encList rowEnc

variable {n m d : ℕ} {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {B : Finset ℝ} {C : Type} [Fintype C] {s : H.Sheet k L C}

structure Represents (g : s.Mosaic B) (w : List Row) (f : C → Row) : Prop where
  nodup : w.Nodup
  inj : Function.Injective f
  mem : ∀ i, i ∈ w ↔ ∃ j, f j = i
  phase : ∀ i, (f i).1.1 = mask (s.phase i)
  row : ∀ i, (f i).1.2.1 = (s.row i).val
  label : ∀ i, (f i).1.2.2 = stamp (s.label i)
  left : ∀ i, ((f i).2.1:ℝ) = g.left i
  right : ∀ i, ((f i).2.2:ℝ) = g.right i

