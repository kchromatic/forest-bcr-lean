import ForestBCR.ScanProof

/-!
# The machine returns exactly the action sequence in the proof

Extra fuel is harmless because a completed cursor is a fixed point.
All label inspections use the given order and erase the chosen label,
even when the cursor rejects a jump.
-/

noncomputable section
namespace ForestBCR.Poly.Scan
open Finset Shortcut
open scoped Classical
variable {J : Type} [LinearOrder J] [Fintype J] {d : Shortcut.Data J}
    {a : Input} {s : Mask} {V : Finset J} {x t n : ℕ} {r : J ≃ Fin n}

def encode (r : J ≃ Fin n) : Action J → Test
  | .keep x => (x,0,false)
  | .jump j x => (x,(r j).val+1,true)
  | .reject j x => (x,(r j).val+1,false)

omit [Fintype J] in
lemma stable (d : Shortcut.Data J) (V : Finset J) (w r : ℕ) {x}
    (h : d.n - x + V.card ≤ r) : d.scan (w+r) x V = d.scan r x V := by
  induction r generalizing x V with
  | zero =>
    have hx : ¬ x < d.n := by omega
    cases w <;> simp [Data.scan,hx]
  | succ r ih =>
    rw [← Nat.add_assoc,Data.scan,Data.scan]
    split
    next hx =>
      split
      next hv =>
        obtain ⟨hj,hc⟩ := mem_filter.mp (min'_mem _ hv)
        have hl := (d.later _ _ hc).1
        have hcard := card_erase_lt_of_mem hj
        dsimp only
        split <;> exact congrArg (_ :: ·) (ih _ (by omega))
      · exact congrArg (_ :: ·) (ih _ (by omega))
    · rfl

namespace Describes
variable (ha : Describes r a d) (hs : pending r s V)
include ha hs

theorem iterate (m : ℕ) (x : ℕ) (l : List Test) :
    ((step a)^[m] ((x,s),l)).2.reverse = l.reverse ++ (d.scan m x V).map (encode r) := by
  induction m generalizing x s V l with
  | zero => simp [Data.scan]
  | succ m ih =>
    rw [Function.iterate_succ_apply,Data.scan]
    simp only [step,ha.cells,decide_eq_true_eq]
    by_cases hx : x < d.n
    case neg =>
      rw [ite_eq_right hx,ite_eq_right hx,ih hs]
      cases m <;> simp [Data.scan,hx]
    rw [ite_eq_left hx,ite_eq_left hx]
    simp only [ha.nonempty hs hx]
    by_cases hv : (d.choices x V).Nonempty
    case neg =>
      rw [ite_eq_right hv,dite_eq_right hv,ih hs]
      simp [encode]
    rw [ite_eq_left hv,dite_eq_left hv,ha.first hs hx hv]
    let i := (d.choices x V).min' hv
    have hm : i ∈ d.choices x V := min'_mem _ hv
    obtain ⟨hi,he⟩ := mem_filter.mp hm
    by_cases h : accept a s x (r i).val = true
    · have h' := (ha.accept_iff hs hi he).mp h
      rw [ite_eq_left h',h,ha.land_eq he]
      rw [ite_eq_left (rfl : true = true),ih (hs.erase hi)]
      simp only [List.reverse_cons,List.append_assoc,
        List.singleton_append,List.map_cons,encode,i]
    · have h' := mt (ha.accept_iff hs hi he).mpr h
      rw [ite_eq_right h',Bool.eq_false_iff.mpr h]
      rw [ite_eq_right (by decide : ¬ false = true),ih (hs.erase hi)]
      simp only [List.reverse_cons,
        List.append_assoc,List.singleton_append,List.map_cons,encode,i]

theorem exact_run : run a s = (d.run V).map (encode r) := by
  rw [run,ha.iterate hs,List.reverse_nil,List.nil_append,ha.cells,ha.rows,Data.run]
  have hv : V.card ≤ n := (card_le_univ V).trans_eq
    ((Fintype.card_congr r).trans (Fintype.card_fin n))
  rw [show d.n + n = (n - V.card) + (d.n + V.card) by omega]
  rw [stable d V _ _ (by omega)]

end Describes
end ForestBCR.Poly.Scan
end
