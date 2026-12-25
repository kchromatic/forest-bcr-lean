import ForestBCR.BitRankCount

/-! # Exact binary evaluation of the gain for any purchase mask -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset
open scoped Classical

def realized (a : Request) (b : Mask) : ℚ :=
  2 * integralSum (clock a) (fun s => BitRank.count a s s -
    BitRank.count a s (merge a.1.2.length b s)) - score a.1.2 b

theorem realized_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Mask}
    (ha : ComputableInPolyTime a input requestEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => realized (a z) (b z)) input encRat := by
  let p := fst input maskEnc
  let s := snd input maskEnc
  have x := ha.comp p
  have m := merge_time (length_list' x.fst'.snd') (hb.comp p) s
  have f := rat_sub' (BitRank.count_time x s s) (BitRank.count_time x s m)
  have g := integralSum_time (f:=fun z s => BitRank.count (a z) s s -
    BitRank.count (a z) s (merge (a z).1.2.length (b z) s)) (clock_time.comp ha) f
  exact rat_sub' (rat_mul' (const 2) g) (score_time.comp (ha.fst'.snd'.prod hb))

namespace BitRank
theorem blocks_eq {V E D : Type} [Fintype V] [Fintype E]
    (G : Network V E D) (x : E → ℝ) (P : Finset E) :
    G.blocks P (G.growing x P) = G.growing x P := by
  ext U
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨W,hw,hi⟩ := mem_biUnion.mp hi
    rw [(mem_part_iff_eq (mem_filter.mp hw).1 i).mp hi]
    exact hw
  intro hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  exact block_mem hu (G.self_part P i)

theorem integrated {V E D : Type} [Fintype V] [Fintype E]
    {G : Network V E D} {x c : E → ℝ} {P : Finset E} {L : List (Phase V E)}
    (hh : G.History x P c L) (S : Finset E) :
    integrate L (fun R => ((G.growing x R).card : ℝ) -
      (G.blocks (S ∪ R) (G.growing x R)).card) = G.savedRank S L := by
  induction hh with
  | done => simp [integrate,savedRank]
  | next _ _ _ _ ih =>
    simp only [integrate,savedRank,List.map_cons,List.sum_cons,chargeBlocks,mul_sub] at ih ⊢
    rw [ih]
end BitRank


attribute [local instance 5000] BitRank.klassRank

theorem realized_eq {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}
    (hh : G.History p.real.total ∅ (realWeights c) L)
    (hw : observe (clock (request G c p)) = phases L) (b : Mask) :
    (realized (request G c p) b : ℝ) =
      2 * G.savedRank (edges m b) L - price (realWeights c) (edges m b) := by
  have he : (request G c p).1.2 = List.ofFn c := rfl
  rw [realized,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,he,score_price,← BitRank.integrated hh,
    List.length_ofFn]
  refine congrArg (fun y : ℝ => 2 * y - _) (integralSum_correct hw ?_)
  intro p' _
  rw [Rat.cast_sub,BitRank.count_eq,BitRank.count_eq,edges_merge,edges_mask,BitRank.blocks_eq]

end ForestBCR.Poly
