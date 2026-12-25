import ForestBCR.PolyLevels
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-! # Enumerating distinct rational breakpoints in strict increasing order -/

namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def increasing (l : Costs) : Costs := l.dedup.insertionSort (· ≤ ·)

theorem increasing_time : ComputableInPolyTime increasing costsEnc costsEnc := by
  let p := fst (encProd costsEnc encRat) encRat
  exact insertionSortWithInput (r:=fun _ => (· ≤ ·)) dedup_time (rat_le' p.snd' (snd _ _))

@[simp] theorem mem_increasing {q : ℚ} {l : Costs} : q ∈ increasing l ↔ q ∈ l := by
  rw [increasing,List.mem_insertionSort,List.mem_dedup]

theorem increasing_strict (l : Costs) : (increasing l).Pairwise (· < ·) := by
  have hn : (increasing l).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  have ho : (increasing l).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  exact (ho.and hn).imp fun h => lt_of_le_of_ne h.1 h.2

end ForestBCR.Poly
