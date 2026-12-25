import ForestBCR.ChartCell
import ForestBCR.PolySort

/-! # Visiting the positive mesh points in order -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Subdivision Selection.Levels
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def back (l : Costs) (t : ℚ) := (l.filter fun v => decide (v < t)).foldl max 0
def ticks (l : Costs) := increasing (positiveLevels l)
noncomputable def thru (l : Costs) (b : ℝ) :=
  (ticks l).filter fun r : ℚ => decide ((r:ℝ) ≤ b)

theorem back_time {I : Type} {input : I ↪ List Bool} {l : I → Costs} {t : I → ℚ}
    (hl : ComputableInPolyTime l input costsEnc) (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => back (l z) (t z)) input encRat := by
  let p := fst input encRat
  have f := filterWith (rat_lt' (snd input encRat) (ht.comp p)) id' hl
  exact rat_listMaxD.comp ((const 0).prod f)

theorem ticks_time : ComputableInPolyTime ticks costsEnc costsEnc :=
  increasing_time.comp levels_time

variable {l : Costs} {z : Partition}

theorem back_eq (h : subsetR l = z.cuts) (t : ℚ) : (back l t : ℝ) = z.lo t := by
  have he (b : ℝ) : (back l t : ℝ) ≤ b ↔ z.lo t ≤ b := by
    rw [back,fold_max_le,Rat.cast_zero,Partition.lo,← h]
    constructor
    · rintro ⟨hl,hu⟩
      apply highest_le hl
      intro v hv
      obtain ⟨hv,ht⟩ := mem_filter.mp hv
      obtain ⟨u,hu',rfl⟩ := (mem_subsetR ..).mp hv
      exact hu _ (List.mem_filter.mpr ⟨hu',decide_eq_true (Rat.cast_lt.mp ht)⟩)
    · intro he
      refine ⟨(highest_nn _).trans he,?_⟩
      intro u hu
      obtain ⟨hl,ht⟩ := List.mem_filter.mp hu
      have hm : (u:ℝ) ∈ (subsetR l).filter (· < (t:ℝ)) := mem_filter.mpr
        ⟨(mem_subsetR l _).mpr ⟨u,hl,rfl⟩,Rat.cast_lt.mpr (of_decide_eq_true ht)⟩
      exact le_trans (le_max' _ _ (mem_insert_of_mem hm)) he
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem mem_ticks (t : ℚ) : t ∈ ticks l ↔ t ∈ l ∧ 0 < t := by
  simp [ticks,positiveLevels]

theorem thru_zero (l : Costs) : thru l 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨ht,hh⟩ := List.mem_filter.mp ht
  exact (Rat.cast_pos.mpr ((mem_ticks _).mp ht).2).not_ge (of_decide_eq_true hh)

theorem thru_one (h : subsetR l = z.cuts) : thru l 1 = ticks l := by
  apply List.filter_eq_self.mpr
  intro t ht
  apply decide_eq_true
  exact (z.valid _ (h ▸ (mem_subsetR ..).mpr ⟨_,((mem_ticks _).mp ht).1,rfl⟩)).2

theorem upto {l : Costs} {v : ℚ} (hs : l.Pairwise (· < ·)) (hv : v ∈ l) :
    (l.filter (fun t => decide (t ≤ v))) = (l.filter (fun t => decide (t < v))) ++ [v] := by
  induction l with
  | nil => simp at hv
  | cons u l ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hv with rfl|hm
    · have h₁ : l.filter (fun t => decide (t ≤ v)) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
          obtain ⟨hm,h⟩ := List.mem_filter.mp ht
          exact (ha _ hm).not_ge (of_decide_eq_true h)
      have h₂ : l.filter (fun t => decide (t < v)) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
          obtain ⟨hm,h⟩ := List.mem_filter.mp ht
          exact (ha _ hm).not_ge (of_decide_eq_true h).le
      simp [h₁,h₂]
    have h := ha _ hm
    simp [h,h.le,ih hb hm]

theorem extend (h : subsetR l = z.cuts) {t : ℝ} (ht : t ∈ z.ticks) :
    ∃ v : ℚ, (v:ℝ) = t ∧ thru l t = thru l (z.lo t) ++ [v] := by
  obtain ⟨hm,hp⟩ := mem_filter.mp ht
  rw [← h] at hm
  obtain ⟨v,hv,rfl⟩ := (mem_subsetR ..).mp hm
  have hu := upto (increasing_strict (positiveLevels l)) ((mem_ticks v).mpr ⟨hv,Rat.cast_pos.mp hp⟩)
  obtain ⟨_,hl,hg⟩ := z.left ht
  refine ⟨v,rfl,?_⟩
  simp only [thru,Rat.cast_le]
  rw [show (ticks l).filter (fun t => decide (t ≤ v)) = _ from hu]
  congr 1
  apply List.filter_congr
  intro u hu
  simp only [decide_eq_decide]
  rw [← Rat.cast_lt (K:=ℝ)]
  refine ⟨fun hlt => le_of_not_gt fun hh => hg _ hh hlt ?_,fun hh => hh.trans_lt hl⟩
  rw [← h]
  exact (mem_subsetR ..).mpr ⟨_,((mem_ticks _).mp hu).1,rfl⟩

end ForestBCR.Poly.Chart
