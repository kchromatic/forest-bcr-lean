import ForestBCR.Passage

/-! # Concatenation preserves first passages and the joint loss bound -/
noncomputable section
namespace ForestBCR.Segments.Crossing
open Network Finset Subdivision
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c : E → ℝ}
    {L : List (Phase V E)} {r i : V} {s t u v a b l h w w' m m' : ℝ} {e : E ⊕ E}
    {y x z : Sample G L r} {Q : Finset (E ⊕ E)}
    (p : Crossing G c L r i Q y x w m) (q : Crossing G c L r i Q x z w' m')

def join (hc : ∀ e, 0 ≤ c e) : Crossing G c L r i Q y z (w+w') (m+m') where
  cuts := insert (x.pt.along i) (p.cuts ∪ q.cuts)
  pick a := if a < x.pt.along i then p.pick a else q.pick a
  time a u := if a < x.pt.along i then p.time a u else w+q.time a u
  walk := link.trans hc p.walk q.walk
  lip := by linarith only [p.lip,q.lip]
  forward := by
    intro a u e hu he
    rcases hu.side with ⟨hl,hh⟩|⟨hl,hh⟩
    · rw [ite_eq_left hl] at he;exact p.forward a u e hh he
    rw [ite_eq_right hl.not_gt] at he;exact q.forward a u e hh he
  pre := by
    intro a u e hu he
    rcases hu.side with ⟨hl,hh⟩|⟨hl,hh⟩
    · rw [ite_eq_left hl] at he ⊢
      exact p.pre a u e hh he
    rw [ite_eq_right hl.not_gt] at he ⊢
    obtain ⟨hf,hh⟩ := q.pre a u e hh he
    exact ⟨link.trans hc p.walk hf,by linarith only [p.lip,hh]⟩
  post := by
    intro a u e hu he
    rcases hu.side with ⟨hl,hh⟩|⟨hl,hh⟩
    · rw [ite_eq_left hl] at he ⊢
      obtain ⟨hf,hh⟩ := p.post a u e hh he
      rw [show w+w'-p.time a u = w-p.time a u+w' by ring]
      exact ⟨link.trans hc hf q.walk,by linarith only [q.lip,hh]⟩
    rw [ite_eq_right hl.not_gt] at he ⊢
    rw [add_sub_add_left_eq_sub]
    exact q.post a u e hh he
  between := by
    intro a b u v e e' hu hv he he' hab huv
    rcases hu.side with ⟨hl,hh⟩|⟨hl,hh⟩ <;> rcases hv.side with ⟨hk,hg⟩|⟨hk,hg⟩
    · rw [ite_eq_left hl] at he ⊢
      rw [ite_eq_left hk] at he' ⊢
      exact p.between a b u v e e' hh hg he he' hab huv
    · rw [ite_eq_left hl] at he ⊢
      rw [ite_eq_right hk.not_gt] at he' ⊢
      rw [show w+q.time b v-p.time a u = w-p.time a u+q.time b v by ring]
      exact link.trans hc (p.post a u e hh he).1 (q.pre b v e' hg he').1
    · exact (lt_irrefl _ (hk.trans (hl.trans_le hab))).elim
    rw [ite_eq_right hl.not_gt] at he ⊢
    rw [ite_eq_right hk.not_gt] at he' ⊢
    rw [add_sub_add_left_eq_sub]
    exact q.between a b u v e e' hh hg he he' hab huv
  loss := by
    intro I A l h a hd ha
    rw [← sum_filter_add_sum_filter_not A (fun j => a j < x.pt.along i)]
    apply add_le_add
    · apply p.loss _ _ _ a hd
      intro j hj
      obtain ⟨hj,hl⟩ := mem_filter.mp hj
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha j hj
      rw [ite_eq_left hl] at h₆
      exact ⟨h₁,le_of_not_gt fun h => h₅ _ (h₃.trans hl) h (mem_insert_self ..),h₃,h₄,
        h₅.sub (subset_union_left.trans (subset_insert ..)),h₆⟩
    · apply q.loss _ _ _ a hd
      intro j hj
      obtain ⟨hj,hl⟩ := mem_filter.mp hj
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha j hj
      rw [ite_eq_right hl] at h₆
      exact ⟨le_of_not_gt fun h => h₅ _ h ((not_lt.mp hl).trans_lt h₄) (mem_insert_self ..),
        h₂,h₃,h₄,h₅.sub (subset_union_right.trans (subset_insert ..)),h₆⟩
end ForestBCR.Segments.Crossing
