import ForestBCR.PolyEvents

/-! # Correctness of the binary growth loop -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

theorem ticks_eq (p : Race) (i : ℕ) (h : 0 < rate p.1 i) :
    ticks p i * rate p.1 i = 2 * p.2.getD i 0 := by
  have hb := rate_bound p.1 i
  rcases (show rate p.1 i = 1 ∨ rate p.1 i = 2 by omega) with he|he <;>
    simp [ticks,he,Nat.mul_comm]

theorem ticks_le (p : Race) (h : ∃ i < width p.1, 0 < rate p.1 i)
    (j : ℕ) (hj : j < width p.1) :
    ticks p (winner p) * rate p.1 j ≤ 2 * p.2.getD j 0 := by
  by_cases hr : 0 < rate p.1 j
  · rw [← ticks_eq p j hr]
    exact Nat.mul_le_mul_right _ ((winner_exists p h).2.2 _ hj hr)
  · simp [Nat.eq_zero_of_not_pos hr]

theorem output_zeros (p : Race) (h : ∃ i < width p.1, 0 < rate p.1 i) :
    2 * p.2.getD (winner p) 0 - ticks p (winner p) * rate p.1 (winner p) = 0 := by
  rw [ticks_eq p _ (winner_exists p h).2.1, Nat.sub_self]

section Correct
open Network Finset
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (x : Fin m → ℚ)
  (S : Finset (Fin m)) (w : Fin m → ℕ)

def config : Source := (encode G,List.ofFn x)
def raw (L : List Slot) : State := (mask S,List.ofFn w,L)
def race : Race := ((config G x,mask S),List.ofFn w)
def scaled (w : Fin m → ℕ) (u : ℝ) (i : Fin m) : ℝ := u * w i

theorem width_eq : width (race G x S w).1 = m := by simp [width,race,config,encode,links]

theorem rate_eq (e : Fin m) :
    (rate (race G x S w).1 e.val : ℝ) = G.rate (G.growing (realWeights x) S) e := by
  simpa only [edges_mask,race,config] using rate_correct G (mask S) x e

theorem merge_mask (T : Finset (Fin m)) :
    merge m (mask S) (mask T) = mask (S ∪ T) := by
  rw [merge,List.map_range_eq_ofFn]
  unfold mask
  congr 1
  funext i
  simp only [List.getD_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp

theorem seed_mask (e : Fin m) : seed m e.val = mask {e} := by
  rw [seed,List.map_range_eq_ofFn]
  unfold mask
  congr 1
  funext i
  simp [Fin.ext_iff]

def rest (e : Fin m) (j : Fin m) : ℕ :=
  2 * w j - ticks (race G x S w) e.val * rate (race G x S w).1 j.val

theorem residual_ofFn (e : Fin m) : residual (race G x S w) e.val = List.ofFn (rest G x S w e) := by
  simp only [residual,race,List.length_ofFn,List.map_range_eq_ofFn,List.getD_ofFn]
  rfl

noncomputable local instance (priority := 5000) klassHistory {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem step_moves (e : Fin m) (he : winner (race G x S w) = e.val) (L : List Slot) :
    step (config G x) (raw S w L) =
    raw (insert e S) (rest G x S w e) ((mask S,mask {e})::L) := by
  have len : (config G x).1.1.2.length = m := width_eq G x S w
  have mlen : (mask S).length = m := by simp [mask]
  have hi : merge m (mask S) (mask {e}) = mask (insert e S) := by
    rw [merge_mask]
    congr 1
    ext j
    simp only [mem_union,mem_singleton,mem_insert,or_comm]
  have eq : ((config G x,mask S),List.ofFn w) = race G x S w := rfl
  simp only [step,raw,eq,len,he,mlen,List.length_ofFn,decide_true,decide_eq_true e.isLt,
    Bool.and_self, ite_true,residual_ofFn,seed_mask,hi]

theorem step_fixed (h : G.growing (realWeights x) S = ∅) (L : List Slot) :
    step (config G x) (raw S w L) = raw S w L := by
  have he : winner (race G x S w) = m := by
    apply Eq.trans (winner_missing (race G x S w) ?_) (width_eq G x S w)
    intro i hi
    rw [width_eq] at hi
    have hh := rate_eq G x S w ⟨i,hi⟩
    rw [h] at hh
    simpa [Network.rate] using hh
  have len : (config G x).1.1.2.length = m := width_eq G x S w
  have eq : ((config G x,mask S),List.ofFn w) = race G x S w := rfl
  simp [step,raw,eq,len,he]

theorem debit_eq (e : Fin m) (he : winner (race G x S w) = e.val)
    (h : ∃ i < width (race G x S w).1, 0 < rate (race G x S w).1 i) (u : ℝ) :
    debit (scaled w u) (G.rate (G.growing (realWeights x) S))
      (u / 2 * ticks (race G x S w) e.val) =
    scaled (rest G x S w e) (u / 2) := by
  funext j
  have hle := ticks_le (race G x S w) h j.val (by rw [width_eq]; exact j.isLt)
  have heq : (race G x S w).2.getD j.val 0 = w j := List.getD_ofFn _ _ _
  rw [he,heq] at hle
  rw [debit,scaled,scaled,rest,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,← rate_eq G x S w]
  push_cast
  ring

theorem race_exists (h : ∀ U ∈ G.growing (realWeights x) S, ∃ e, G.crosses U e)
    (hne : G.growing (realWeights x) S ≠ ∅) :
    ∃ i < width (race G x S w).1, 0 < rate (race G x S w).1 i := by
  obtain ⟨U,hu⟩ := Finset.ne_empty_iff_nonempty.mp hne
  obtain ⟨e,he⟩ := h U hu
  refine ⟨e.val,by rw [width_eq]; exact e.isLt,?_⟩
  have hp := Network.rate_pos hu he
  rw [← rate_eq G x S w e] at hp
  exact_mod_cast hp

/-- Existence of an outgoing edge suffices for simulation, so the same
driver also handles ordinary growth by supplying zero loads in the guard. -/
theorem iterate_history (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (L : List Slot)
    (cap : m ≤ k + S.card)
    (active : ∀ T : Finset (Fin m), S ⊆ T →
      ∀ U ∈ G.growing (realWeights x) T, ∃ e, G.crosses U e) :
    ∃ H, G.History (realWeights x) S (scaled w u) H ∧
      (((step (config G x))^[k] (raw S w L)).2.2).reverse = L.reverse ++ schedule H := by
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
    exact ⟨[],.done (fun e => mul_nonneg hu (Nat.cast_nonneg _)) h,by simp [raw,schedule]⟩
  | succ k ih =>
    by_cases h : G.growing (realWeights x) S = ∅
    · have hfix := Function.iterate_fixed (step_fixed G x S w h L) (k+1)
      exact ⟨[],.done (fun e => mul_nonneg hu (Nat.cast_nonneg _)) h,by rw [hfix]; simp [raw,schedule]⟩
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
      obtain ⟨H,hhist,hlog⟩ := ih (insert e S) (rest G x S w e) (u / 2)
        (by positivity) ((mask S,mask {e})::L) hcap
        (fun T hs => active T ((subset_insert _ _).trans hs))
      have heq := debit_eq G x S w e he hh u
      rw [← heq] at hhist
      have hz : rest G x S w e e = 0 := by
        have h₀ := output_zeros _ hh
        rw [he,show (race G x S w).2.getD e.val 0 = w e from List.getD_ofFn _ _ _] at h₀
        exact h₀
      refine ⟨_, .next (by positivity) hp ?_ hhist, ?_⟩
      · rw [heq,scaled,hz]; simp
      · rw [Function.iterate_succ_apply, step_moves G x S w e he, hlog]
        simp [schedule]

theorem drive_history (u : ℝ) (hu : 0 ≤ u)
    (hx : G.covers S (realWeights x)) :
    ∃ H, G.History (realWeights x) S (scaled w u) H ∧
      (drive (config G x) (raw S w [])).2.2.reverse = schedule H := by
  have active : ∀ T : Finset (Fin m), S ⊆ T →
      ∀ U ∈ G.growing (realWeights x) T, ∃ e, G.crosses U e := by
    intro T hs U hU
    have hload := growth_load (hx.mono hs) hU
    by_contra! h
    have hz : G.load (realWeights x) U = 0 := by
      simp only [Network.load,h,ite_false,sum_const_zero]
    linarith
  have len : (config G x).1.1.2.length = m := width_eq G x S w
  simpa only [drive,len,List.reverse_nil,List.nil_append] using
    iterate_history G x S w m u hu [] (Nat.le_add_right _ _) active

end Correct
end ForestBCR.Poly
