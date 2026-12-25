import ForestBCR.PolyRate

/-!
# Binary event algorithm

With residual costs stored as integers in common units 1/D, the next event
occurs an integral number of units of 1/(2D) later. Every residual entry
can grow by at most one bit in this change of scale. The choices use the
first minimizing edge of positive rate. A missing event leaves the state
unchanged.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Weights := List ℕ
abbrev weightsEnc := encList encNat
abbrev Race := Args × Weights
abbrev raceEnc := encProd argsEnc weightsEnc

def width (p : Args) := p.1.1.1.2.length

def ticks (p : Race) (i : ℕ) :=
  if decide (rate p.1 i = 2) then p.2.getD i 0 else 2 * p.2.getD i 0

def best (p : Race) (i : ℕ) : Bool :=
  decide (0 < rate p.1 i) && (List.range (width p.1)).all fun j =>
    decide (rate p.1 j = 0) || decide (ticks p i ≤ ticks p j)

def winner (p : Race) : ℕ :=
  ((List.range (width p.1)).find? (best p)).getD (width p.1)

def residual (p : Race) (i : ℕ) : Weights :=
  (List.range p.2.length).map fun j => 2 * p.2.getD j 0 - ticks p i * rate p.1 j

theorem width_time : ComputableInPolyTime width argsEnc encUnary :=
  length_list' (fst (encProd dataEnc costsEnc) maskEnc).fst'.fst'.snd'

theorem ticks_time :
    ComputableInPolyTime (fun z : Race × ℕ => ticks z.1 z.2)
      (encProd raceEnc encUnary) encNat := by
  let p := fst raceEnc encUnary
  let i := snd raceEnc encUnary
  have a := rate_time.comp (p.fst'.prod i)
  have w := listGetDWithInput p.snd' i 0
  exact (a.decide_eq' (const 2)).ite w (binary_mul.comp ((const 2).prod w))

theorem best_time :
    ComputableInPolyTime (fun z : Race × ℕ => best z.1 z.2)
      (encProd raceEnc encUnary) encBool := by
  let p := fst raceEnc encUnary
  let i := snd raceEnc encUnary
  let a := fst (encProd raceEnc encUnary) encUnary
  let j := snd (encProd raceEnc encUnary) encUnary
  have r := rate_time.comp (p.fst'.prod i)
  have q := rate_time.comp (a.fst'.fst'.prod j)
  have t := ticks_time.comp a
  have u := ticks_time.comp (a.fst'.prod j)
  have comp := bool_or.comp ((q.decide_eq' (const 0)).prod (binary_le.comp (t.prod u)))
  have b := allWith comp id' (range.comp (width_time.comp p.fst'))
  exact bool_and.comp ((binary_lt' (const 0) r).prod b)

theorem winner_time : ComputableInPolyTime winner raceEnc encUnary := by
  have hw := width_time.comp (fst argsEnc weightsEnc)
  exact optionGetDWithInput (findWithInput (test := best) (range.comp hw) best_time) hw

theorem residual_time :
    ComputableInPolyTime (fun z : Race × ℕ => residual z.1 z.2)
      (encProd raceEnc encUnary) weightsEnc := by
  let a := fst (encProd raceEnc encUnary) encUnary
  let j := snd (encProd raceEnc encUnary) encUnary
  have r := rate_time.comp (a.fst'.fst'.prod j)
  have w := listGetDWithInput a.fst'.snd' j 0
  have t := ticks_time.comp a
  exact listTabulate (length_list' (fst raceEnc encUnary).snd')
    (binary_sub' (binary_mul.comp ((const 2).prod w)) (binary_mul.comp (t.prod r)))

theorem winner_exists (p : Race) (hh : ∃ i < width p.1, 0 < rate p.1 i) :
    winner p < width p.1 ∧ 0 < rate p.1 (winner p) ∧
      ∀ j < width p.1, 0 < rate p.1 j → ticks p (winner p) ≤ ticks p j := by
  obtain ⟨i,hi,hr⟩ := hh
  have hw : ((List.range (width p.1)).find? (best p)).isSome = true := by
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image
      ((Finset.range (width p.1)).filter fun k => 0 < rate p.1 k) (ticks p)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hr⟩⟩
    obtain ⟨hj,hpos⟩ := Finset.mem_filter.mp hj
    refine List.find?_isSome.mpr ⟨j,List.mem_range.mpr (Finset.mem_range.mp hj),?_⟩
    simp only [best,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range,Bool.or_eq_true]
    exact ⟨hpos, fun k hk => or_iff_not_imp_left.mpr fun hn => hmin _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,Nat.pos_of_ne_zero hn⟩)⟩
  unfold winner
  cases h : (List.range (width p.1)).find? (best p) with
  | none => simp [h] at hw
  | some i =>
    have hbest := List.find?_some h
    simp only [best,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range,Bool.or_eq_true] at hbest
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),hbest.1,
      fun j hj hpos => (hbest.2 _ hj).resolve_left hpos.ne'⟩

theorem winner_missing (p : Race) (hh : ∀ i < width p.1, rate p.1 i = 0) :
    winner p = width p.1 := by
  have h : (List.range (width p.1)).find? (best p) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    simp [best,hh i (List.mem_range.mp hi)]
  simp [winner,h]

theorem residual_length (p : Race) (i : ℕ) :
    (weightsEnc (residual p i)).length ≤ (weightsEnc p.2).length + 2 * p.2.length := by
  have vec (w : Weights) :
      (w.map fun a => (encNat a).length).sum = ∑ j : Fin w.length, (w.get j).size := by
    conv => lhs; rw [← List.ofFn_get w, List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,encNat_apply,Nat.size_eq_bits_len]
  unfold weightsEnc
  rw [Cslib.Encoding.length_encList, Cslib.Encoding.length_encList, vec p.2, residual,
    List.map_range_eq_ofFn,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,encNat_apply,← Nat.size_eq_bits_len]
  have h :
      ∑ j : Fin p.2.length, (2 * p.2.getD j.val 0 - ticks p i * rate p.1 j.val).size
      ≤ (∑ j : Fin p.2.length, (p.2.get j).size) + p.2.length := by
    calc
      _ ≤ ∑ j : Fin p.2.length, ((p.2.get j).size + 1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [List.getD_eq_getElem _ _ j.isLt]
        apply (Nat.size_le_size (Nat.sub_le _ _)).trans
        apply Nat.size_le.mpr
        rw [pow_succ',List.get_eq_getElem]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide)
      _ = _ := by simp [Finset.sum_add_distrib]
  simp only [Nat.size_eq_bits_len] at h ⊢
  omega

abbrev Source := Data × Costs
abbrev State := Mask × Weights × List Slot
abbrev sourceEnc := encProd dataEnc costsEnc
abbrev stateEnc := encProd maskEnc (encProd weightsEnc (encList slotEnc))
abbrev driverEnc := encProd sourceEnc stateEnc

def step (x : Source) (s : State) : State :=
  let m := x.1.1.2.length
  let p := ((x,s.1),s.2.1)
  let a := winner p
  if decide (s.1.length = m) && decide (s.2.1.length = m) && decide (a < m) then
    (merge m s.1 (seed m a), residual p a, (s.1, seed m a) :: s.2.2)
  else s

/-- At most one pass per edge. The no-event case just returns the current state. -/
def drive (x : Source) (s : State) := (step x)^[x.1.1.2.length] s

theorem step_time :
    ComputableInPolyTime (fun z : Source × State => step z.1 z.2)
      driverEnc stateEnc := by
  let x := fst sourceEnc stateEnc
  let s := snd sourceEnc stateEnc
  have m := length_list' x.fst'.fst'.snd'
  have p := (x.prod s.fst').prod s.snd'.fst'
  have a := winner_time.comp p
  have b := bool_and.comp (((length_list' s.fst').decide_eq' m).prod
    ((length_list' s.snd'.fst').decide_eq' m))
  have g := bool_and.comp (b.prod (unary_lt' a m))
  have e := seed_time.comp (m.prod a)
  have w := residual_time.comp (p.prod a)
  have L := (s.fst'.prod e).cons' s.snd'.snd'
  exact g.ite ((merge_time m s.fst' e).prod (w.prod L)) s

theorem step_bound (x : Source) (s : State) :
    (stateEnc (step x s)).length ≤ (stateEnc s).length + (22 * x.1.1.2.length + 3) := by
  unfold step
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have r := residual_length ((x,s.1),s.2.1) (winner ((x,s.1),s.2.1))
    have l (m i : ℕ) : (seed m i).length = m := by simp [seed]
    have e (m : ℕ) (u v : Mask) : (merge m u v).length = m := by simp [merge]
    unfold stateEnc slotEnc
    simp only [length_encProd,encList_cons,List.length_append,length_delimit,mask_length,l,e]
    dsimp only at r
    omega
  · exact Nat.le_add_right _ _

theorem drive_time : ComputableInPolyTime (fun z : Source × State => drive z.1 z.2)
    driverEnc stateEnc := by
  let x := fst sourceEnc stateEnc
  have m := length_list' x.fst'.fst'.snd'
  exact iterateWith_of_bounded_growth (step := step) x m (snd _ _) step_time
    (((PolyBounded.const 22).mul m.polyBounded).add (PolyBounded.const 3))
    (fun z s => step_bound z.1 s)

end ForestBCR.Poly
