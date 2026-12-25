import ForestBCR.Accounting
import ForestBCR.PolyTrials

/-!
# Reading exact rational phase durations

Using the prefix of length i, independently for each i, avoids storing
large rationals in the loop. Each numerator is read from the integer race
at the beginning of its phase. The common unit halves at every step,
including a zero-duration event. These data are available to purchase
builders without access to any real variables.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Readings := List (Mask × ℚ)
abbrev readingsEnc := encList (encProd maskEnc encRat)

def atStep (z : Source) (s : State) (i : ℕ) := (step z)^[i] s

def snapshot (z : Source) (s : State) (u : ℚ) (i : ℕ) : Mask × ℚ :=
  let b := atStep z s i
  let p := ((z,b.1),b.2.1)
  (b.1, u / ((2 ^ (i + 1) : ℕ) : ℚ) * ticks p (winner p))

def watch (z : Source) (s : State) (u : ℚ) (k : ℕ) : Readings :=
  (List.range k).map (snapshot z s u)

def clock (a : Request) : Readings :=
  let z := (a.1.1, project a.1.2.length a.2.1)
  let s := (merge a.1.1.1.2.length [] [],liftCosts a.1.2,[])
  watch z s (1 / (denom a.1.2 : ℚ)) (history a).length

theorem atStep_time {I : Type} {input : I ↪ List Bool}
    {z : I → Source} {s : I → State} {i : I → ℕ}
    (hz : ComputableInPolyTime z input sourceEnc)
    (hs : ComputableInPolyTime s input stateEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun j => atStep (z j) (s j) (i j)) input stateEnc := by
  have m := length_list' hz.fst'.fst'.snd'
  exact iterateWith_of_bounded_growth (step := step) hz hi hs step_time
    (((PolyBounded.const 22).mul m.polyBounded).add (PolyBounded.const 3))
    (fun j b => step_bound (z j) b)

theorem snapshot_time {I : Type} {input : I ↪ List Bool}
    {z : I → Source} {s : I → State} {u : I → ℚ} {i : I → ℕ}
    (hz : ComputableInPolyTime z input sourceEnc)
    (hs : ComputableInPolyTime s input stateEnc)
    (hu : ComputableInPolyTime u input encRat)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun j => snapshot (z j) (s j) (u j) (i j)) input
      (encProd maskEnc encRat) := by
  have b := atStep_time hz hs hi
  have p := (hz.prod b.fst').prod b.snd'.fst'
  have t := ticks_time.comp (p.prod (winner_time.comp p))
  have D := binary_two_pow.comp (unary_add' hi (const 1))
  exact b.fst'.prod (rat_mul' (rat_div' hu (rat_natCast.comp D)) (rat_natCast.comp t))

theorem clock_time : ComputableInPolyTime clock requestEnc readingsEnc := by
  let a := id' (encIn := requestEnc)
  have x := project_time.comp ((length_list' a.fst'.snd').prod a.snd'.fst')
  have z := a.fst'.fst'.prod x
  have b := merge_time (length_list' a.fst'.fst'.fst'.snd') (const []) (const [])
  have s := b.prod ((liftCosts_time.comp a.fst'.snd').prod
    (const [] (encOut := encList slotEnc)))
  have u := rat_div' (const 1) (rat_natCast.comp (denom_time.comp a.fst'.snd'))
  let p := fst requestEnc encUnary
  exact listTabulate (length_list' history_time) (snapshot_time (z.comp p) (s.comp p)
    (u.comp p) (snd requestEnc encUnary))

theorem watch_cons (z : Source) (b : State) (u : ℚ) (k : ℕ) :
    watch z b u (k + 1) = snapshot z b u 0 :: watch z (step z b) (u/2) k := by
  rw [watch,watch,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,snapshot,atStep,Function.iterate_succ_apply]
  rw [pow_succ' (2:ℕ) (i+1),Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]

section Correct
open Network Finset
open scoped Classical
noncomputable local instance (priority := 5000) klassClock {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (x : Fin m → ℚ)
  (S : Finset (Fin m)) (w : Fin m → ℕ)

def observe (l : Readings) : List (Mask × ℝ) := l.map fun p => (p.1,(p.2 : ℝ))
def phases (H : List (Phase (Fin n) (Fin m))) : List (Mask × ℝ) :=
  H.map fun h => (mask h.prior,h.duration)

theorem iterate_readings (k : ℕ) (u : ℚ) (hu : 0 ≤ u) (L : List Slot)
    (cap : m ≤ k + S.card)
    (active : ∀ T : Finset (Fin m), S ⊆ T →
      ∀ U ∈ G.growing (realWeights x) T, ∃ e, G.crosses U e) :
    ∃ H, G.History (realWeights x) S (scaled w u) H ∧
      (((step (config G x))^[k] (raw S w L)).2.2).reverse = L.reverse ++ schedule H ∧
      observe (watch (config G x) (raw S w L) u H.length) = phases H := by
  induction k generalizing S w u L with
  | zero =>
    have h : G.growing (realWeights x) S = ∅ := by
      by_contra hn
      obtain ⟨U,hu'⟩ := Finset.ne_empty_iff_nonempty.mp hn
      obtain ⟨e,he⟩ := active S Subset.rfl _ hu'
      have hne : e ∉ S := fun hmem => he (closed_of_part (mem_filter.mp hu').1 e hmem)
      have hd := card_le_univ (insert e S)
      rw [card_insert_of_notMem hne,Fintype.card_fin] at hd
      omega
    exact ⟨[],.done (fun e => mul_nonneg (Rat.cast_nonneg.mpr hu) (Nat.cast_nonneg _)) h,by simp [raw,schedule,observe,phases,watch]⟩
  | succ k ih =>
    by_cases h : G.growing (realWeights x) S = ∅
    · have hfix := Function.iterate_fixed (step_fixed G x S w h L) (k+1)
      exact ⟨[],.done (fun e => mul_nonneg (Rat.cast_nonneg.mpr hu) (Nat.cast_nonneg _)) h,by rw [hfix]; simp [raw,schedule,observe,phases,watch]⟩
    · have hh := race_exists G x S w (active S Subset.rfl) h
      obtain ⟨hlt,hpos,_⟩ := winner_exists _ hh
      rw [width_eq] at hlt
      let e : Fin m := ⟨winner (race G x S w),hlt⟩
      have he : winner (race G x S w) = e.val := rfl
      have hp : 0 < G.rate (G.growing (realWeights x) S) e := by
        rw [← rate_eq G x S w]
        exact Nat.cast_pos.mpr hpos
      have hne : e ∉ S := fun hmem => hp.ne' (rate_zero (filter_subset _ _) hmem)
      have hcap : m ≤ k + (insert e S).card := by rw [card_insert_of_notMem hne]; omega
      obtain ⟨H,hhist,hlog,hw⟩ := ih (insert e S) (rest G x S w e) (u / 2)
        (by positivity) ((mask S,mask {e})::L) hcap
        (fun T hs => active T ((subset_insert _ _).trans hs))
      have heq := debit_eq G x S w e he hh u
      push_cast at hhist
      rw [← heq] at hhist
      have hz : rest G x S w e e = 0 := by
        have h₀ := output_zeros _ hh
        rw [he,show (race G x S w).2.getD e.val 0 = w e from List.getD_ofFn _ _ _] at h₀
        exact h₀
      refine ⟨_, .next (by positivity) hp ?_ hhist, ?_, ?_⟩
      · rw [heq,scaled,hz]; simp
      · rw [Function.iterate_succ_apply, step_moves G x S w e he, hlog]
        simp [schedule]
      · rw [List.length_cons,watch_cons,step_moves G x S w e he]
        simp only [observe,List.map_cons,phases] at hw ⊢
        rw [hw]
        have hcast : ((u / (((2:ℕ) ^ (0 + 1) : ℕ) : ℚ) *
            ticks (race G x S w) (winner (race G x S w)) : ℚ) : ℝ) =
            (u : ℝ) / 2 * ticks (race G x S w) e.val := by
          rw [he]; norm_num
        exact congrArg (fun t => (mask S,t) :: phases H) hcast

theorem clock_correct (c : Fin m → ℚ) (p : RatPoint m d n)
    (hp : G.Valid id p.real) (hc : ∀ i, 0 ≤ c i) :
    ∃ H, G.History p.real.total ∅ (realWeights c) H ∧
      history (request G c p) = schedule H ∧ observe (clock (request G c p)) = phases H := by
  let D := denom (List.ofFn c)
  let w := integral D ∘ c
  have hu : (0:ℚ) ≤ 1 / D := by positivity
  have hb : scaled w ((↑(1 / D : ℚ)) : ℝ) = realWeights c := by
    funext j
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact integral_eq (List.mem_ofFn.mpr ⟨j,rfl⟩) (hc j)
  have active : ∀ T : Finset (Fin m), ∅ ⊆ T →
      ∀ U ∈ G.growing (realWeights p.total) T, ∃ e, G.crosses U e := by
    intro T _ U hU
    rw [total_eq] at hU
    have hl := growth_load (hp.project T) hU
    by_contra! h
    have hz : G.load p.real.total U = 0 := by
      simp only [Network.load,h,ite_false,sum_const_zero]
    linarith
  obtain ⟨H,hh,hlog,hw⟩ := iterate_readings G p.total ∅ w m _ hu [] (Nat.le_add_right _ _) active
  rw [total_eq,hb] at hh
  have hm : (encode G).1.2.length = m := by simp [encode,links]
  have hlog' : history (request G c p) = schedule H := by
    simp only [history,request,config,List.length_ofFn,project_eq,generate,drive,hm,
      normalize,edges_nil,liftCosts,List.map_ofFn]
    simpa only [raw,config,List.reverse_nil,List.nil_append,w,D] using hlog
  refine ⟨H,hh,hlog',?_⟩
  rw [clock,hlog']
  have hl : (schedule H).length = H.length := by simp [schedule]
  simp only [request,config,List.length_ofFn,project_eq,hm,normalize,edges_nil,liftCosts,
    List.map_ofFn,hl]
  exact hw

theorem unique_history {c x : Fin m → ℝ} {S : Finset (Fin m)}
    {H L : List (Phase (Fin n) (Fin m))} (h : G.History x S c H)
    (h' : G.History x S c L) (he : schedule H = schedule L) : H = L := by
  induction h generalizing L with
  | done =>
    cases h' with
    | done => rfl
    | next => simp [schedule] at he
  | @next P c t e H _ hp hz _ ih =>
    cases h' with
    | done => simp [schedule] at he
    | @next _ _ t' f L _ _ hz' tail =>
      simp only [schedule,List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      have hef := congrArg (edges m) he.1.2
      simp only [edges_mask,singleton_inj] at hef
      subst f
      have htt : t = t' := by
        apply mul_right_cancel₀ hp.ne'
        exact (sub_eq_zero.mp hz).symm.trans (sub_eq_zero.mp hz')
      subst t'
      exact congrArg (List.cons _) (ih tail he.2)

theorem clock_of_schedule (c : Fin m → ℚ) (p : RatPoint m d n)
    (hp : G.Valid id p.real) (hc : ∀ i, 0 ≤ c i) {H : List (Phase (Fin n) (Fin m))}
    (hh : G.History p.real.total ∅ (realWeights c) H)
    (hlog : history (request G c p) = schedule H) :
    observe (clock (request G c p)) = phases H := by
  obtain ⟨L,hl,hlog',ht⟩ := clock_correct G c p hp hc
  rw [← unique_history G hl hh (hlog'.symm.trans hlog)]
  exact ht

end Correct

def integralSum (l : Readings) (f : Mask → ℚ) : ℚ := (l.map fun p => p.2 * f p.1).sum

theorem integralSum_time {I : Type} {input : I ↪ List Bool} {l : I → Readings} {f : I → Mask → ℚ}
    (hl : ComputableInPolyTime l input readingsEnc)
    (hf : ComputableInPolyTime (fun z : I × Mask => f z.1 z.2)
      (encProd input maskEnc) encRat) :
    ComputableInPolyTime (fun j => integralSum (l j) (f j)) input encRat := by
  let p := fst input (encProd maskEnc encRat)
  let r := snd input (encProd maskEnc encRat)
  have h := hf.comp (p.prod r.fst')
  exact rat_sum.comp (mapWithInput (f := fun i (z : Mask × ℚ) => z.2 * f i z.1)
    hl (rat_mul' r.snd' h))

theorem integralSum_correct {n m : ℕ} {l : Readings} {L : List (Network.Phase (Fin n) (Fin m))}
    {f : Mask → ℚ} {g : Finset (Fin m) → ℝ} (hl : observe l = phases L)
    (h : ∀ p ∈ L, (f (mask p.prior) : ℝ) = g p.prior) :
    (integralSum l f : ℝ) = Network.integrate L g := by
  induction L generalizing l with
  | nil =>
    cases l with
    | nil => simp [integralSum,Network.integrate]
    | cons => simp [observe,phases] at hl
  | cons p L ih =>
    cases l with
    | nil => simp [observe,phases] at hl
    | cons a l =>
      simp only [observe,phases,List.map_cons,List.cons.injEq,Prod.mk.injEq] at hl
      have hv := ih hl.2 (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp only [integralSum,Network.integrate,List.map_cons,List.sum_cons,Rat.cast_add,
        Rat.cast_mul,hl.1.1,hl.1.2,h p (List.mem_cons_self ..)]
      exact congrArg (_ + ·) hv

end ForestBCR.Poly
