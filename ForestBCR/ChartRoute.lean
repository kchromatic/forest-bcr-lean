import ForestBCR.ChartEdge
import ForestBCR.ChartRegular
import ForestBCR.ScanMargin

/-! # The stopping theorem on a list of arcs -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Restoration
open Scan (Anchor anchorEnc)
open scoped Classical
noncomputable section
open Subdivision (Partition Good bill rate point_link point_height point_coord affine_mix
  mix_in fee_factor lip start start_mem)
open Flow (number number_l number_r)
variable {n m k : ℕ} {J : Type} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
  (p : RatPoint m k n) {L : List (Phase (Fin n) (Fin m))}
  {x : Fin m → ℝ} {i r : Fin n} {P : Finset (Fin m)}
  {hist : G.History x P (realWeights c) L} {M : ℝ} {hm : 0 ≤ M}
  {d : Trace.Earlier G L r i J M} {q : Rule}
  {a : Trace.Test hist hm d q} {Q : Finset (Fin m ⊕ Fin m)}
  {e : Fin m ⊕ Fin m} {z : Partition} {g : PathData → ℚ}

open Subdivision (charge)
variable {v : Fin n} {B : Finset (Fin m ⊕ Fin m)} {l : List ℕ} {N : ℕ}

theorem along_route (he : Evaluates a g)
    (h : ArcOrder.Sequence (Flow.number G c p) G.src G.dst r v B l) (hQ : B ⊆ Q)
    (hg : ∀ e, ∀ t ∈ (partition G c p r N e).ticks, Good a e (partition G c p r N e) t) :
    Along a Q g (Sample.vertex hist r v) (Sample.vertex hist r r)
      (∑ e ∈ B, charge a e (partition G c p r N e))
      (uncropped (request G c p) r.val N l) := by
  induction h with
  | stop => rw [sum_empty]; exact stay ..
  | @cons e P s tail _ hf ih =>
    have hn : e ∉ P := fun h => hf e h rfl
    let : DecidableEq (Fin m ⊕ Fin m) := Classical.typeDecidableEq _
    erw [sum_insert hn]
    exact (through_edge G c p (hQ (mem_insert_self ..)) he (hg e)).append
      (ih ((subset_insert ..).trans hQ))

theorem stop (he : Evaluates a g)
    (ht : Checked a g (uncropped (request G c p) r.val N l))
    (h : ArcOrder.Sequence (Flow.number G c p) G.src G.dst r i Q l)
    (hg : ∀ e, ∀ t ∈ (partition G c p r N e).ticks, Good a e (partition G c p r N e) t) :
    ∃ f, a.Ready Q f (∑ e ∈ Q, charge a e (partition G c p r N e)) ∧
      (a.Reached f ∨ f.last = Sample.vertex hist r r) ∧
      Matches (pass i.val g [] (uncropped (request G c p) r.val N l)) f := by
  have hf : a.Ready Q (Trace.beginAt hist r i) 0 :=
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,by
      simp only [Trace.Test.score,Trace.along_start,Trace.paid_start,mul_zero,add_zero];exact a.pos.le,
      (min_le_left ..).trans (Trace.paid_start ..).le⟩
  have hu := (along_route G c p he h Subset.rfl hg).2 [] [] _ _ hf rfl (beginning ..) (by simpa using ht)
  simp only [zero_add,List.append_nil,List.nil_append,pass_nil] at hu
  obtain ⟨f,hf,⟨hs,hm⟩|⟨hs,hm,hu⟩⟩ := hu
  · exact ⟨_,hf,.inl hs,hm⟩
  exact ⟨_,hf,.inr hs,hu.symm ▸ hm⟩

end
end ForestBCR.Poly.Chart
