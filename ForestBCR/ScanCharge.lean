import ForestBCR.ScanCompile

/-!
Cumulative discounted charge of a geometric prefix. This is the sum
of discounted pieces before applying the extra multiplier in the scan
potential. It is computed directly, including on an empty prefix.
-/
namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime Restoration

def charge (b : Bool) (p : Profile) (s : Mask) : ℚ :=
  let a := compile b p
  ((List.range a.1.2.length).map (piece a s)).sum

theorem charge_time {I : Type} {input : I ↪ List Bool} {b : I → Bool}
    {p : I → Profile} {s : I → Mask} (hb : ComputableInPolyTime b input encBool)
    (hp : ComputableInPolyTime p input profileEnc) (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun z => charge (b z) (p z) (s z)) input encRat := by
  let q := fst input encUnary
  have a := compile_time hb hp
  exact rat_sum.comp (listTabulate (length_list' a.fst'.snd')
    (piece_time (a.comp q) (hs.comp q) (snd _ _)))

abbrev chargeEnc := encProd encBool (encProd profileEnc maskEnc)

theorem charge_machine :
    ComputableInPolyTime (fun z => charge z.1 z.2.1 z.2.2) chargeEnc encRat :=
  charge_time (fst _ _) (snd _ _).fst' (snd _ _).snd'

theorem charge_bits :
    ∃ (C d k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      ∀ z, let bound := C * ((chargeEnc z).length + 1) ^ d
           tm.ComputesInTimeAndSpace (chargeEnc z) (encRat (charge z.1 z.2.1 z.2.2)) bound bound :=
  computableInPolyTime_exists_timeAndSpace charge_machine

variable {J : Type} [LinearOrder J] [Fintype J] {f : Prefix J} {p : Profile}
    {n : ℕ} {r : J ≃ Fin n} {s : Mask} {I : Finset J}

theorem charge_eq (h : DescribesProfile r p f) (b : Bool) (hs : pending r s I) :
    (charge b p s : ℝ) = f.discounted (rule b n) I := by
  have hd := compile_correct h b
  rw [h.rows] at hd
  simp only [charge,hd.cells,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,
    Prefix.discounted,Shortcut.Data.W,← Fin.sum_univ_eq_sum_range, Nat.zero_le,ite_true]
  exact Finset.sum_congr rfl fun i _ => hd.piece_eq hs i.isLt

end ForestBCR.Poly.Scan
