import ForestBCR.PolyClock
import ForestBCR.PolyPriority
import ForestBCR.Gain

/-!
# Root credit on the deterministic history

In a phase the only possibly lost parts are the two parts containing the
endpoints, and the part containing the proposed root. Membership in these
three parts is tested by reachability. No operation ranges over all vertex
subsets.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning.Run

def component (a : Request) (s : Mask) (v : ℕ) :=
  flood a.1.1.1.1 a.1.1.1.2 s v

def separatesAt (a : Request) (s : Mask) (v : ℕ) :=
  a.1.1.2.any (boundary (component a s v))

def priorAt (a : Request) (s : Mask) (i v : ℕ) : ℚ :=
  if (List.range a.1.1.2.length).any (fun j =>
    earlier a j i && boundary (component a s v) (endpoint a j)) then 1 else 0

def earn (a : Request) (s : Mask) (i v : ℕ) : ℚ :=
  let u := endpoint a i
  let far := !(same a s v u.1) && !(same a s v u.2)
  if met a i s then 0 else
    1 + (if far && separatesAt a s v then 1 else 0) -
      (priorAt a s i u.1 + priorAt a s i u.2 + if far then priorAt a s i v else 0)

def rootValue (a : Request) (i v : ℕ) : ℚ :=
  2 * integralSum (clock a) (fun s => earn a s i v)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {i v : I → ℕ}

theorem component_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => component (a z) (s z) (v z)) input maskEnc :=
  flood_time ha.fst'.fst'.fst'.fst' ha.fst'.fst'.fst'.snd' hs hv

theorem separatesAt_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => separatesAt (a z) (s z) (v z)) input encBool :=
  anyWith boundary_time (component_time ha hs hv) ha.fst'.fst'.snd'

theorem priorAt_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => priorAt (a z) (s z) (i z) (v z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have b := boundary_time.comp (((component_time ha hs hv).comp p).prod (endpoint_time (ha.comp p) j))
  have chk := bool_and.comp ((earlier_time (ha.comp p) j (hi.comp p)).prod b)
  exact (anyWith chk id' (range.comp (length_list' ha.fst'.fst'.snd'))).ite (const 1) (const 0)

theorem earn_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => earn (a z) (s z) (i z) (v z)) input encRat := by
  have e := endpoint_time ha hi
  have far := bool_and.comp ((bool_not.comp (same_time ha hs hv e.fst')).prod
    (bool_not.comp (same_time ha hs hv e.snd')))
  have extra := bool_and.comp (far.prod (separatesAt_time ha hs hv))
  have plus := rat_add' (const 1) (extra.ite (const 1) (const 0))
  have both := rat_add' (priorAt_time ha hs hi e.fst') (priorAt_time ha hs hi e.snd')
  have less := rat_add' both (far.ite (priorAt_time ha hs hi hv) (const 0))
  exact (met_time ha hi hs).ite (const 0) (rat_sub' plus less)

theorem rootValue_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => rootValue (a z) (i z) (v z)) input encRat := by
  let p := fst input maskEnc
  have he := earn_time (ha.comp p) (snd input maskEnc) (hi.comp p) (hv.comp p)
  exact rat_mul' (const 2) (integralSum_time (f := fun z s => earn (a z) s (i z) (v z))
    (clock_time.comp ha) he)

end Time

section Parts
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [LinearOrder D] {G : Network V E D}
    {S : Finset E} {i : D}

theorem lost_three (hi : i ∈ G.separated S) (v : V) :
    let A := G.part S (G.first i)
    let B := G.part S (G.second i)
    let W := G.part S v
    let loss (U) : ℝ := if G.secondary U i then 1 else 0
    G.lostPhase S i v = loss A + loss B + if W ≠ A ∧ W ≠ B then loss W else 0 := by
  let A := G.part S (G.first i)
  let B := G.part S (G.second i)
  let W := G.part S v
  let R : Finset (Finset V) := {W,A,B}
  let loss (U) : ℝ := if G.secondary U i then 1 else 0
  have hne : A ≠ B := (mem_filter.mp hi).2
  have hp (U) (hu : U ∈ R) : U ∈ G.parts S := by
    simp only [R,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> exact G.mem_parts _ _
  have hl (U) (hu : U ∈ R) : G.lost v U i = loss U := by
    have hm := mem_part_iff_eq (hp _ hu)
    have ho : G.opposite v U i := by
      simp only [opposite,splits,hm]
      change ¬ (A = U ↔ W = U) ∨ ¬ (B = U ↔ W = U)
      simp only [R,mem_insert,mem_singleton] at hu
      by_contra! h
      have hh := h.1.trans h.2.symm
      rcases hu with hw|ha|hb
      · exact hne ((h.1.mpr hw.symm).trans (h.2.mpr hw.symm).symm)
      · exact hne (ha.symm.trans (hh.mp ha.symm).symm)
      · exact hne ((hh.mpr hb.symm).trans hb)
    simp [lost,loss,ho]
  have h₁ : ∑ U ∈ G.act S ∩ R, G.lost v U i = G.lostPhase S i v := by
    refine sum_subset inter_subset_left ?_
    intro U hu hn
    have h : U ∉ R := fun hh => hn (mem_inter.mpr ⟨hu,hh⟩)
    simp only [R,mem_insert,mem_singleton,not_or] at h
    have hm := mem_part_iff_eq (mem_filter.mp hu).1
    have ho : ¬ G.opposite v U i := by
      simp only [opposite,splits,hm]
      exact fun he => he.elim (fun h' => h' (iff_of_false (Ne.symm h.2.1) (Ne.symm h.1)))
        (fun h' => h' (iff_of_false (Ne.symm h.2.2) (Ne.symm h.1)))
    simp [lost,ho]
  have h₂ : ∑ U ∈ G.act S ∩ R, loss U = ∑ U ∈ R, loss U := by
    refine sum_subset inter_subset_right ?_
    intro U hu hn
    have hs : ¬ G.secondary U i := by
      rintro ⟨j,_,hj⟩
      exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hp _ hu,j,hj⟩,hu⟩)
    exact ite_eq_right hs
  rw [← h₁,sum_congr rfl (fun U hu => hl _ (mem_inter.mp hu).2),h₂]
  change ∑ U ∈ R, loss U = loss A + loss B + if W ≠ A ∧ W ≠ B then loss W else 0
  by_cases h : W ∈ ({A,B} : Finset (Finset V))
  · have hh := h
    simp only [mem_insert,mem_singleton] at hh
    have hw : ¬(W ≠ A ∧ W ≠ B) := by tauto
    rw [show R = {A,B} from insert_eq_of_mem h,sum_pair hne,ite_eq_right hw,add_zero]
  · have hh := h
    simp only [mem_insert,mem_singleton,not_or] at hh
    rw [show R = insert W {A,B} from rfl,sum_insert h,sum_pair hne,ite_eq_left hh,add_comm]

end Parts

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) (s : Mask) (i : Fin d) (v : Fin n)

theorem separatesAt_eq :
    separatesAt (request G c p) s v.val = true ↔ G.part (edges m s) v ∈ G.act (edges m s) := by
  simp only [separatesAt,component,request,config,encode,List.any_eq_true,act,mem_filter,
    G.mem_parts,true_and]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨j,by rw [← reached_eq G s v];exact (boundary_correct _ _ _).mp h⟩
  · rintro ⟨j,h⟩
    rw [← reached_eq G s v] at h
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,(boundary_correct _ _ _).mpr h⟩

theorem priorAt_eq :
    let _ := priorityOrder (request G c p) d
    (priorAt (request G c p) s i.val v.val : ℝ) =
      if G.secondary (G.part (edges m s) v) i then 1 else 0 := by
  let _ := priorityOrder (request G c p) d
  intro _
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have hb (j : Fin d) : boundary (component (request G c p) s v.val)
      (endpoint (request G c p) j.val) = true ↔
      splits (G.part (edges m s) v) (G.first j) (G.second j) := by
    rw [endpoint_eq,boundary_correct,← reached_eq G s v]
    rfl
  rw [priorAt,len,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  refine if_congr ?_ rfl rfl
  rw [List.any_eq_true,secondary]
  simp only [List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,h1,h2⟩
    exact ⟨⟨j,hj⟩,(earlier_eq _ i ⟨j,hj⟩).mp h1,(hb ⟨j,hj⟩).mp h2⟩
  · rintro ⟨j,h1,h2⟩
    exact ⟨_,j.isLt,(earlier_eq _ i j).mpr h1,(hb j).mpr h2⟩

theorem earn_eq :
    let _ := priorityOrder (request G c p) d
    (earn (request G c p) s i.val v.val : ℝ) = earned G (edges m s) i v := by
  let _ := priorityOrder (request G c p) d
  intro _
  simp only [earn,endpoint_eq,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    same_eq,met_eq,separatesAt_eq,earned,delay,third,missed]
  by_cases hi : i ∈ G.separated (edges m s)
  · rw [lost_three hi v]
    simp only [hi,not_true_eq_false,ite_false,true_and,ite_true,Rat.cast_sub,Rat.cast_add,
      Rat.cast_one,apply_ite Rat.cast,Rat.cast_zero,priorAt_eq G c p]
    simp only [ne_eq,and_comm]
  · simp [hi]

theorem rootValue_eq {L : List (Phase (Fin n) (Fin m))}
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    (rootValue (request G c p) i.val v.val : ℝ) = rootCredit G L i v := by
  let _ := priorityOrder (request G c p) d
  intro _
  rw [rootValue,rootCredit,Rat.cast_mul,Rat.cast_ofNat]
  refine congrArg (2 * ·) (integralSum_correct hw ?_)
  intro P _
  rw [earn_eq,edges_mask]

end Correct
end ForestBCR.Poly
