import ForestBCR.ScanRegion

/-! # The compiled scan follows exactly the geometric prefix -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Finset Restoration
open scoped Classical
variable {J : Type} [LinearOrder J] {f : Prefix J} {p : Profile}
    {v : Frame} {t n : ℕ} {r : J ≃ Fin n} {u : ℝ} {w : Contact u}

namespace DescribesProfile
variable (h : DescribesProfile r p f) (b : Bool)

include h

lemma get_row (i : J) :
    row (compile b p) (r i).val = makeRow b p.2.2.length p.1.length (frame p (r i).val) := by
  have hi := (r i).isLt.trans_eq h.rows.symm
  simp only [row,compile,frame,List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by rw [List.length_map];exact hi :
      (r i).val < (p.2.2.map (makeRow b p.2.2.length p.1.length)).length),List.getElem_map]

lemma member (i : J) (ht : t ≤ f.n) :
    hit b p.2.2.length (frame p (r i).val) t = true ↔
      (rule b p.2.2.length).member (f.c i t) (f.dur i) := by
  rw [hit_eq (h.contact i t ht),h.duration]

lemma last_eq (i : J) :
    last b p.2.2.length p.1.length (frame p (r i).val) = f.last (rule b p.2.2.length) i := by
  rw [last,h.cells,max_index,Prefix.last]
  congr 2
  ext t
  rw [mem_filter,mem_filter]
  exact and_congr_right (fun ht => h.member b i (Nat.le_of_lt_succ (mem_range.mp ht)))

lemma score (i : J) (ht : t < f.n) :
    (jumpScore b (frame p (r i).val) t : ℝ) =
      (f.data (rule b p.2.2.length)).score (.jump i t) := by
  rw [jumpScore_eq (h.contact i t ht.le) b p.2.2.length]
  rw [h.duration]
  rfl

end DescribesProfile

theorem compile_correct (h : DescribesProfile r p f) (b : Bool) :
    Describes r (compile b p) (f.data (rule b p.2.2.length)) := by
  refine ⟨h.mono,by simp [compile,h.rows],by simp [compile,Prefix.data,h.cells],
    (constants_eq b _).1,(constants_eq b _).2,?_,?_,?_,?_,?_⟩
  · intro j hj
    change j < f.n at hj
    simp only [compile,h.cells,log_eq _ hj]
    rw [raw,Rat.cast_sub,Rat.cast_sub,h.length j hj,h.height _ hj.le,h.height _ hj]
    rfl
  · intro i j hj
    change j < f.n at hj
    rw [h.get_row]
    change ((List.range p.1.length).map _).getD j false = true ↔ _
    rw [h.cells,log_eq _ hj,Bool.and_eq_true,h.member b i hj.le,h.member b i hj]
    rfl
  · intro i j hj
    change j < f.n at hj
    rw [h.get_row]
    change ((List.range p.1.length).map _).getD j false = true ↔ _
    have hl := h.last_eq b i
    rw [h.cells] at hl
    rw [h.cells,log_eq _ hj,Bool.and_eq_true,decide_eq_true_eq,h.member b i hj.le,hl]
    rfl
  · intro i j _
    rw [h.get_row]
    exact h.last_eq b i
  · intro i j he
    have hj : j < f.n := he.2.trans_le (f.last_contact _ _ he.2).1
    rw [h.get_row]
    simp only [makeRow,h.cells,log_eq _ hj]
    exact h.score b i hj

theorem compile_run [Fintype J] (h : DescribesProfile r p f) (b : Bool)
    {s : Mask} {V : Finset J} (hs : pending r s V) :
    run (compile b p) s = ((f.data (rule b p.2.2.length)).run V).map (encode r) :=
  (compile_correct h b).exact_run hs

end ForestBCR.Poly.Scan
end
