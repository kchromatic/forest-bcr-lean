import ForestBCR.PolyTimed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Computing the actual growing components and the two-ended edge rates -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def boundary (A : Mask) (p : ℕ × ℕ) : Bool :=
  A.getD p.1 false != A.getD p.2 false

def boundaryMask (A : Mask) (L : Links) := L.map (boundary A)

def activated (z : Data) (x : Costs) (A : Mask) : Bool :=
  z.2.any (boundary A) || decide (7 / 5 < score x (boundaryMask A z.1.2))

abbrev Args := (Data × Costs) × Mask
abbrev argsEnc := encProd (encProd dataEnc costsEnc) maskEnc

def rateAt (p : Args) (v w : ℕ) : Bool :=
  let z := p.1.1
  let A := flood z.1.1 z.1.2 p.2 v
  activated z p.1.2 A && !(A.getD w false)

def rate (p : Args) (i : ℕ) : ℕ :=
  let e := p.1.1.1.2.getD i (0,0)
  (if rateAt p e.1 e.2 then 1 else 0) + (if rateAt p e.2 e.1 then 1 else 0)

theorem boundary_time :
    ComputableInPolyTime (fun x : Mask × (ℕ × ℕ) => boundary x.1 x.2)
      (encProd maskEnc linkEnc) encBool := by
  let a := fst maskEnc linkEnc
  let b := snd maskEnc linkEnc
  exact (listGetDWithInput a b.fst' false).bne (listGetDWithInput a b.snd' false)

theorem activated_time :
    ComputableInPolyTime (fun x : Args => activated x.1.1 x.1.2 x.2) argsEnc encBool := by
  let p := fst (encProd dataEnc costsEnc) maskEnc
  let A := snd (encProd dataEnc costsEnc) maskEnc
  have h := anyWith boundary_time A p.fst'.snd'
  have r := fst argsEnc linkEnc
  have v := mapWithInput (f := fun (z : Args) e => boundary z.2 e)
    p.fst'.fst'.snd' (boundary_time.comp (r.snd'.prod (snd _ _)))
  exact bool_or.comp (h.prod (rat_lt' (const (7/5)) (score_time.comp (p.snd'.prod v))))

theorem rateAt_time {I : Type} {input : I ↪ List Bool} {arg : I → Args} {u v : I → ℕ}
    (p : ComputableInPolyTime arg input argsEnc)
    (hu : ComputableInPolyTime u input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun i => rateAt (arg i) (u i) (v i)) input encBool := by
  have h := flood_time p.fst'.fst'.fst'.fst' p.fst'.fst'.fst'.snd' p.snd' hu
  have a := activated_time.comp (p.fst'.prod h)
  exact bool_and.comp (a.prod (bool_not.comp (listGetDWithInput h hv false)))

theorem rate_time :
    ComputableInPolyTime (fun z : Args × ℕ => rate z.1 z.2)
      (encProd argsEnc encUnary) encNat := by
  let p := fst argsEnc encUnary
  have e := listGetDWithInput p.fst'.fst'.fst'.snd' (snd _ _) (0,0)
  have a := rateAt_time p e.fst' e.snd'
  have b := rateAt_time p e.snd' e.fst'
  exact binary_add' (a.ite (const 1) (const 0)) (b.ite (const 1) (const 0))

section Correct
open Network Finset
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (s : Mask)
    (x : Fin m → ℚ) (u v : Fin n)

def realWeights (x : Fin m → ℚ) (e : Fin m) : ℝ := x e

theorem boundary_correct (A : Mask) :
    boundary A (u.val,v.val) = true ↔ splits (edges n A) u v := by
  simp only [boundary,edges,splits,mem_filter,mem_univ,true_and]
  cases A.getD u.val false <;> cases A.getD v.val false <;> decide

theorem load_correct (A : Mask) :
    (score (List.ofFn x) (boundaryMask A (links G)) : ℝ) =
      G.load (realWeights x) (edges n A) := by
  rw [score,List.length_ofFn,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,Network.load]
  refine sum_congr rfl ?_
  intro e _
  rw [boundaryMask,links,List.map_ofFn,List.getD_ofFn,List.getD_ofFn,Function.comp_apply,
    apply_ite Rat.cast,Rat.cast_zero]
  dsimp only [realWeights,crosses]
  exact if_congr (boundary_correct _ _ _) rfl rfl

theorem activated_correct (A : Mask) :
    activated (encode G) (List.ofFn x) A = true ↔
      G.separates (edges n A) ∨ (7:ℝ) / 5 < G.load (realWeights x) (edges n A) := by
  rw [activated,encode,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  apply or_congr
  · constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨i,(boundary_correct _ _ _).mp h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(boundary_correct _ _ _).mpr h⟩
  · rw [← load_correct, ← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl

theorem rateAt_correct :
    rateAt ((encode G,List.ofFn x),s) u.val v.val = true ↔
      G.part (edges m s) u ∈ G.growing (realWeights x) (edges m s) ∧ v ∉ G.part (edges m s) u := by
  have he : edges n (flood n (links G) s u.val) = G.part (edges m s) u :=
    reached_eq G s u
  have ht := activated_correct G x (flood n (links G) s u.val)
  rw [he] at ht
  simp only [rateAt, Bool.and_eq_true]
  change activated (encode G) (List.ofFn x) (flood n (links G) s u.val) = true ∧
    (!(flood n (links G) s u.val).getD v.val false) = true ↔ _
  rw [ht]
  simp only [growing,mem_filter,G.mem_parts,true_and,Network.mem_part, Bool.not_eq_true',
    ← Bool.not_eq_true, flood_correct]

theorem rate_indicator (P : Finset (Fin m)) (A : Finset (Finset (Fin n))) (ha : A ⊆ G.parts P)
    (u v : Fin n) :
    (∑ U ∈ A, if u ∈ U ∧ v ∉ U then (1:ℝ) else 0) =
      if G.part P u ∈ A ∧ v ∉ G.part P u then 1 else 0 := by
  calc
    _ = ∑ U ∈ A, if G.part P u = U then (if v ∉ U then (1:ℝ) else 0) else 0 := by
      refine sum_congr rfl ?_
      intro U hU
      simp only [mem_part_iff_eq (ha hU) u,ite_and]
    _ = _ := by
      rw [sum_ite_eq,ite_and]

theorem rate_correct (e : Fin m) :
    (rate ((encode G,List.ofFn x),s) e.val : ℝ) =
      G.rate (G.growing (realWeights x) (edges m s)) e := by
  let A := G.growing (realWeights x) (edges m s)
  let P := edges m s
  have ha : A ⊆ G.parts P := filter_subset _ _
  have aux : G.rate A e =
      (∑ U ∈ A, if G.left e ∈ U ∧ G.right e ∉ U then (1:ℝ) else 0) +
      (∑ U ∈ A, if G.right e ∈ U ∧ G.left e ∉ U then (1:ℝ) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro U _
    by_cases h : G.left e ∈ U <;> by_cases k : G.right e ∈ U <;>
      simp [crosses,splits,h,k]
  rw [rate_indicator G P A ha, rate_indicator G P A ha] at aux
  rw [aux]
  have eg : (encode G).1.2.getD e.val (0,0) = ((G.left e).val,(G.right e).val) :=
    List.getD_ofFn _ _ _
  simp only [rate,eg,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact congrArg₂ (· + ·) (if_congr (rateAt_correct G s x _ _) rfl rfl)
    (if_congr (rateAt_correct G s x _ _) rfl rfl)

theorem rate_bound (p : Args) (i : ℕ) : rate p i ≤ 2 := by
  unfold rate; dsimp only; split <;> split <;> decide

end Correct
end ForestBCR.Poly
