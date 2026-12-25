import ForestBCR.PolyCoupleSupport

/-! # The polynomial-time sparse coupling theorem -/
namespace ForestBCR.Poly.Couple
open Finset Ray Turing.MultiTapeTM
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] {d : Matching I U} {t : Matrix} {x y : U}

theorem cascade_size (l : Groups) (E : List Edge) :
    (cascade l E).length ≤ l.length + E.length := by
  induction E generalizing l with
  | nil => simp [cascade]
  | cons e E ih =>
    refine (ih (transfer l e)).trans ?_
    have := transfer_length l e
    simp only [List.length_cons];omega

theorem split_length (t : Matrix) :
    (split t).length ≤ (terminals t).length + (pairs t).length := by
  refine (cascade_size _ _).trans ?_
  simp

theorem ordered (t : Matrix) : (pairs t).Pairwise (descending t) := by
  let : Std.Total (descending t) := ⟨fun i j => le_total _ _⟩
  let : IsTrans _ (descending t) := ⟨fun _ _ _ hij hjk => le_trans hjk hij⟩
  exact List.pairwise_insertionSort _ _

theorem split_correct (h : Describes d t) : h.coding.Realizes (split t) := by
  obtain ⟨T,ht,ht'⟩ := inverse_list
    (fun x y (hx : d.terminal x ∧ 0 < d.mass x) hy => h.unique _ _ hx.2 hy.2) h.terminal_iff
  obtain ⟨P,hp,hp'⟩ := inverse_list h.pair_unique h.pairs_iff
  have hn : (nodes t).Nodup := List.nodup_range.filter _
  have hn' : P.Nodup := List.Nodup.of_map h.pair (by
    rw [hp]
    exact (List.perm_insertionSort _ _).nodup_iff.mpr ((hn.product hn).filter _))
  have ho : P.Pairwise (fun i j => height d j.2 ≤ height d i.2) := by
    have hh := ordered t
    rw [← hp,List.pairwise_map] at hh
    refine hh.imp_of_mem ?_
    intro z z' hz hz' he
    obtain ⟨ha,hb⟩ := (endpoints ((hp' _).mp hz)).2
    obtain ⟨ha',hb'⟩ := (endpoints ((hp' _).mp hz')).2
    rw [← h.age _ ha hb,← h.age _ ha' hb']
    exact Rat.cast_le.mpr he
  have hb : (terminals t).map (initial t) = T.map h.coding.beginGroup := by
    rw [← ht,List.map_map]
    exact List.map_congr_left fun x hx => by
      simp only [Function.comp_apply,initial,Coding.beginGroup,Describes.coding,
        ite_eq_left ((ht' _).mp hx).2]
  have he : (pairs t).map (instruction t) = P.map h.coding.step := by
    rw [← hp,List.map_map]
    exact List.map_congr_left fun z hz => by
      have hh := (hp' _).mp hz
      simp only [Function.comp_apply,instruction,Describes.pair,Coding.step,Coding.rule,
        Describes.coding,ite_eq_left hh,ite_eq_left (endpoints hh).2.1]
  rw [split,hb,he]
  exact h.coding.complete T P ht' (List.Nodup.of_map h.name (by rw [ht];exact hn.filter _))
    hp' hn' ho

/-- All tapes use the Boolean alphabet. The bound includes denominator
selection, support extraction, sorting, splitting, and output of all
members and masses. Group masses are divided by the common scale. -/
theorem split_machine :
    ComputableInPolyTime (fun t => (split t,scale t)) matrixEnc (encProd groupsEnc encNat) ∧
    ∀ {I U : Type} [Fintype U] {d : Matching I U} {t : Matrix} (h : Describes d t),
      h.coding.Realizes (split t) ∧ (split t).length ≤ (terminals t).length + (pairs t).length :=
  ⟨split_time.prod (scale_time ComputableInPolyTime.id'),fun h => ⟨split_correct h,split_length _⟩⟩

end
end ForestBCR.Poly.Couple
