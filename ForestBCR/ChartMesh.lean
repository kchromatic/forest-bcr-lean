import ForestBCR.ChartTests
import ForestBCR.FlowRegister

/-! # The polynomial-time common mesh, including both orientations -/
namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Segments Pruning
open Aff Subdivision
open Deletion (labels labels_time)
open scoped Classical

def ends (a : Request) (i : ℕ) := (a.1.1.1.2 ++ a.1.1.1.2).getD i (0,0)
def param (a : Request) (i : ℕ) (s : ℚ) := if decide (i < a.1.2.length) then s else 1-s

def raw (a : Request) (x y r N : ℕ) : Costs :=
  (labels a.1.1.2.length).flatMap fun b =>
    limits a x y r (address a b) N (rayAge a r b)

def unit (l : Costs) : Costs := 0 :: 1 :: l.filter fun z => decide (0 ≤ z) && decide (z ≤ 1)

def marks (a : Request) (i r N : ℕ) :=
  (unit (raw a (ends a i).1 (ends a i).2 r N)).map (param a i)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {x y r i N : I → ℕ} {s : I → ℚ}

theorem ends_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => ends (a z) (i z)) input linkEnc := by
  have t := ha.fst'.fst'.fst'.snd'
  exact listGetDWithInput (listAppend' t t) hi (0,0)

theorem param_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun z => param (a z) (i z) (s z)) input encRat :=
  (unary_lt' hi (length_list' ha.fst'.snd')).ite hs (rat_sub' (const 1) hs)

theorem raw_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hr : ComputableInPolyTime r input encUnary) (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun z => raw (a z) (x z) (y z) (r z) (N z)) input costsEnc := by
  let p := fst input tipEnc
  let q := snd input tipEnc
  have t := limits_time (ha.comp p) (hx.comp p) (hy.comp p) (hr.comp p)
    (address_time (ha.comp p) q) (hN.comp p) (rayAge_time (ha.comp p) (hr.comp p) q)
  exact flatMapWithInput (f:=fun z b => limits (a z) (x z) (y z) (r z)
    (address (a z) b) (N z) (rayAge (a z) (r z) b))
    (labels_time.comp (length_list' ha.fst'.fst'.snd')) t

theorem unit_time : ComputableInPolyTime unit costsEnc costsEnc := by
  let t := snd costsEnc encRat
  have h := bool_and.comp ((rat_le' (const 0) t).prod (rat_le' t (const 1)))
  exact (const 0).cons' ((const 1).cons' (filterWith h id' id'))

theorem marks_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary)
    (hr : ComputableInPolyTime r input encUnary) (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun z => marks (a z) (i z) (r z) (N z)) input costsEnc := by
  have e := ends_time ha hi
  let p := fst input encRat
  exact mapWithInput (f:=fun z => param (a z) (i z))
    (unit_time.comp (raw_time ha e.fst' e.snd' hr hN))
    (param_time (ha.comp p) (hi.comp p) (snd _ _))
end Time

section Correct
noncomputable section
open Flow (number number_l number_r)
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}

def subsetR (l : Costs) : Finset ℝ := l.toFinset.image (fun z : ℚ => (z:ℝ))

theorem mem_subsetR (l : Costs) (t : ℝ) :
    t ∈ subsetR l ↔ ∃ z ∈ l, (z:ℝ) = t := by simp [subsetR]

theorem endpoints (l : Costs) : 0 ∈ subsetR (unit l) ∧ 1 ∈ subsetR (unit l) :=
  ⟨(mem_subsetR ..).mpr ⟨0,by simp [unit],by norm_num⟩,
    (mem_subsetR ..).mpr ⟨1,by simp [unit],by norm_num⟩⟩

theorem subsetR_valid (l : Costs) (t : ℝ) (ht : t ∈ subsetR (unit l)) : Blend t := by
  obtain ⟨z,hz,rfl⟩ := (mem_subsetR ..).mp ht
  simp only [unit,List.mem_cons,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hz
  rcases hz with rfl|rfl|⟨_,h,h'⟩
  · norm_num [Blend]
  · norm_num [Blend]
  exact ⟨Rat.cast_nonneg.mpr h,by exact_mod_cast h'⟩

theorem clear_of_gap {b : Costs} {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (h : Gap (subsetR (unit b)) s t) : Clear b s t := by
  rintro z hz ⟨hl,hr⟩
  have hl' : 0 ≤ z := Rat.cast_nonneg.mp (hs.trans hl.le)
  have hr' : z ≤ 1 := by exact_mod_cast hr.le.trans ht
  exact h _ hl hr ((mem_subsetR ..).mpr ⟨z,by simp [unit,hz,hl',hr'],rfl⟩)


theorem ends_eq (e : Fin m ⊕ Fin m) :
    ends (request G c p) (number G c p e).val =
      ((G.left (und e)).val,(G.right (und e)).val) := by
  change (links G ++ links G).getD (number G c p e).val (0,0) = _
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp [links])]
    exact List.getD_ofFn _ i _
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp [links]),links,List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn]
    rfl

theorem param_eq (e : Fin m ⊕ Fin m) (t : ℚ) :
    (param (request G c p) (number G c p e).val t : ℝ) = start e t := by
  cases e with
  | inl i => rw [number_l];simp [param,request,config,start]
  | inr i => rw [number_r];simp [param,request,config,start]

def cutsOf (e : Fin m ⊕ Fin m) (r : Fin n) (N : ℕ) :=
  subsetR (unit (raw (request G c p) (G.left (und e)).val (G.right (und e)).val r.val N))

def partition (r : Fin n) (N : ℕ) (e : Fin m ⊕ Fin m) : Partition :=
  let S := cutsOf G c p e r N
  have h : 0 ∈ S ∧ 1 ∈ S := endpoints _
  ⟨S.image (start e),by
    cases e with
    | inl i => exact ⟨mem_image_of_mem _ h.1,mem_image_of_mem _ h.2⟩
    | inr i => exact ⟨mem_image.mpr ⟨1,h.2,sub_self _⟩,mem_image.mpr ⟨0,h.1,sub_zero _⟩⟩,
    fun t ht => by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact start_mem e (subsetR_valid _ _ hu)⟩

theorem marks_eq (r : Fin n) (N : ℕ) (e : Fin m ⊕ Fin m) :
    subsetR (marks (request G c p) (number G c p e).val r.val N) =
      (partition G c p r N e).cuts := by
  rw [marks,ends_eq]
  ext t
  simp only [mem_subsetR,List.mem_map,partition,cutsOf,mem_image]
  constructor
  · rintro ⟨z,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hw,rfl⟩,(param_eq G c p e w).symm⟩
  rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨_,⟨_,hw,rfl⟩,param_eq G c p e w⟩

end
end Correct
end ForestBCR.Poly.Chart
