import ForestBCR.PolyLedger

/-! # Exact table and directory addresses for paid, free, and owner atoms -/
namespace ForestBCR.Poly.Ledger

def dest (w : Data) (i : Fin w.2.length) (b : Bool) :=
  if b then w.2.length + i.val else i.val

def site (w : Data) (i : Fin w.1.length) := w.2.length + (w.2.length + i.val)

theorem rows_len (w : Data) (b : Bool) : (rows w b).length = w.2.length := by simp [rows]

theorem matrix_len (w : Data) :
    (matrix w).length = w.2.length + (w.2.length + w.1.length) := by
  simp only [matrix,List.length_append,rows_len,List.length_map]

theorem dest_lt (w : Data) (i : Fin w.2.length) (b : Bool) : dest w i b < (matrix w).length := by
  rw [matrix_len,dest];split <;> omega

theorem site_lt (w : Data) (i : Fin w.1.length) : site w i < (matrix w).length := by
  rw [matrix_len,site];omega

theorem index (w : Data) {j : ℕ} (hj : j < (matrix w).length) :
    (∃ i b, dest w i b = j) ∨ ∃ i, site w i = j := by
  rw [matrix_len] at hj
  by_cases h : j < w.2.length
  · exact Or.inl ⟨⟨j,h⟩,false,rfl⟩
  by_cases h' : j < w.2.length + w.2.length
  · exact Or.inl ⟨⟨j - w.2.length,by omega⟩,true,by simp [dest];omega⟩
  exact Or.inr ⟨⟨j - w.2.length - w.2.length,by omega⟩,by simp only [site];omega⟩

theorem dest_inj (w : Data) (i j : Fin w.2.length) (b c : Bool) :
    dest w i b = dest w j c → i = j ∧ b = c := by
  cases b <;> cases c <;> simp [dest,Fin.val_inj] <;> omega

theorem site_inj (w : Data) (i j : Fin w.1.length) : site w i = site w j → i = j := by
  simp [site,Fin.val_inj]

theorem disjoint (w : Data) (i : Fin w.1.length) (j : Fin w.2.length) (b : Bool) :
    site w i ≠ dest w j b := by
  simp only [site,dest];split <;> omega

theorem ray_row (w : Data) (i : Fin w.2.length) (b : Bool) :
    Couple.row (matrix w) (dest w i b) = ray w b i.val := by
  cases b
  · rw [Couple.row,matrix,dest,ite_eq_right Bool.false_ne_true,List.getD_append _ _ _ _ (by rw [rows_len];exact i.isLt)]
    rw [rows,List.map_range_eq_ofFn,List.getD_ofFn]
  rw [Couple.row,matrix,dest,ite_eq_left rfl,List.getD_append_right _ _ _ _ (by rw [rows_len];omega),
    rows_len,Nat.add_sub_cancel_left,List.getD_append _ _ _ _ (by rw [rows_len];exact i.isLt)]
  rw [rows,List.map_range_eq_ofFn,List.getD_ofFn]

theorem owner_row (w : Data) (i : Fin w.1.length) :
    Couple.row (matrix w) (site w i) = owner (terminal w.1 i.val) := by
  rw [Couple.row,matrix,site,List.getD_append_right _ _ _ _ (by rw [rows_len];omega),rows_len,
    Nat.add_sub_cancel_left,List.getD_append_right _ _ _ _ (by rw [rows_len];omega),rows_len,
    Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ (by rw [List.length_map];exact i.isLt),
    List.getElem_map,terminal,List.getD_eq_getElem _ _ i.isLt]

theorem ray_info (w : Data) (i : Fin w.2.length) (b : Bool) :
    Bundle.entry (directory w) (dest w i b) = (terminal w.2 i.val).1.1 := by
  have he (v : Bank) (j : Fin v.length) :
      (v.map fun y => y.1.1).getD j.val ((0,0,false),false,[],[]) = (terminal v j.val).1.1 :=
    List.getD_map _ ((((0,0,false),false,[],[]),0),(0,0),[]) (fun y : Source => y.1.1)
  simp only [Bundle.entry,directory,dest]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,List.getD_append _ _ _ _ (by rw [List.length_map];exact i.isLt)]
    exact he _ _
  rw [ite_eq_left rfl,List.getD_append_right _ _ _ _ (by rw [List.length_map];omega),List.length_map,
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ (by rw [List.length_map];exact i.isLt)]
  exact he _ _

theorem owner_info (w : Data) (i : Fin w.1.length) :
    Bundle.entry (directory w) (site w i) = (terminal w.1 i.val).1.1 := by
  simp only [Bundle.entry,directory,site]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map];omega),List.length_map,
    Nat.add_sub_cancel_left,List.getD_append_right _ _ _ _ (by rw [List.length_map];omega),
    List.length_map,Nat.add_sub_cancel_left]
  exact List.getD_map _ ((((0,0,false),false,[],[]),0),(0,0),[]) (fun y : Source => y.1.1)

end ForestBCR.Poly.Ledger
