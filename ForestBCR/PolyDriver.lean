import ForestBCR.PolyHistory
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# Rational inputs and the uniform merger-history generator

Clear denominators once. Bounded-growth iteration in PolyEvents handles the
dynamic denominator. The returned history includes the data needed by the
completion machine. The active sets and durations have existential witnesses
consistent with the computed mergers.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def denom (c : Costs) := (c.map Rat.den).prod
def integral (D : ℕ) (q : ℚ) : ℕ := q.num.natAbs * (D / q.den)
def liftCosts (c : Costs) := c.map (integral (denom c))
def generate (z : Data) (x c : Costs) (s : Mask) : List Slot :=
  (drive (z,x) (merge z.1.2.length s [],liftCosts c,[])).2.2.reverse

theorem denom_time : ComputableInPolyTime denom costsEnc encNat :=
  binary_prod.comp (map rat_den)

theorem liftCosts_time : ComputableInPolyTime liftCosts costsEnc weightsEnc := by
  let c := fst costsEnc encRat
  let q := snd costsEnc encRat
  have a := intBin_natAbs.comp (rat_num.comp q)
  have b := binary_div' (denom_time.comp c) (rat_den.comp q)
  exact mapWithInput id' (binary_mul.comp (a.prod b))

theorem generate_time {I : Type} {input : I ↪ List Bool} {z : I → Data}
    {x c : I → Costs} {s : I → Mask}
    (hz : ComputableInPolyTime z input dataEnc)
    (hx : ComputableInPolyTime x input costsEnc)
    (hc : ComputableInPolyTime c input costsEnc)
    (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun i => generate (z i) (x i) (c i) (s i)) input
      (encList slotEnc) := by
  have a := merge_time (length_list' hz.fst'.snd') hs (const [])
  have b := liftCosts_time.comp hc
  have h := drive_time.comp ((hz.prod hx).prod (a.prod (b.prod (const []))))
  exact (listReverse slotEnc).comp h.snd'.snd'

theorem denom_pos (c : Costs) : 0 < denom c := by
  unfold denom
  induction c with
  | nil => simp
  | cons q _ ih => exact Nat.mul_pos q.den_pos ih

theorem integral_eq {c : Costs} {q : ℚ} (hq : q ∈ c) (hp : 0 ≤ q) :
    (1:ℝ) / denom c * integral (denom c) q = (q : ℝ) := by
  have hd : q.den ∣ denom c :=
    List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have hD : (denom c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos c).ne'
  have ha : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp)]
  have hu : ((denom c / q.den : ℕ) : ℝ) * (q.den : ℝ) = (denom c : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hv : (q : ℝ) * q.den = q.num := by
    exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ℚ) ≠ 0)).mp
      (Rat.num_div_den q).symm
  rw [integral,Nat.cast_mul,ha,← hv,div_mul_eq_mul_div,one_mul,div_eq_iff hD]
  rw [mul_assoc, mul_comm (q.den : ℝ),hu]

section Correct
open Network Finset
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (x c : Fin m → ℚ) (s : Mask)

theorem normalize (k : ℕ) : merge k s [] = mask (edges k s) := by
  rw [merge,List.map_range_eq_ofFn,mask]
  congr 1
  funext i
  simp [edges]

theorem generate_history (hc : ∀ i, 0 ≤ c i)
    (active : ∀ T : Finset (Fin m), edges m s ⊆ T →
      ∀ U ∈ G.growing (realWeights x) T, ∃ e, G.crosses U e) :
    ∃ H, G.History (realWeights x) (edges m s) (realWeights c) H ∧
      generate (encode G) (List.ofFn x) (List.ofFn c) s = schedule H := by
  let D := denom (List.ofFn c)
  let w := integral D ∘ c
  have hu : (0:ℝ) ≤ 1 / D := by positivity
  have hb : scaled w (1 / D) = realWeights c := by
    funext j
    exact integral_eq (List.mem_ofFn.mpr ⟨j,rfl⟩) (hc j)
  have hen : (encode G).1.2.length = m := by simp [encode,links]
  have h := iterate_history G x (edges m s) w m _ hu [] (Nat.le_add_right _ _) active
  rw [hb] at h
  simp only [generate,drive,hen,normalize,liftCosts,List.map_ofFn]
  simpa only [raw,config,List.reverse_nil,List.nil_append,w,D] using h

theorem generate_correct (hc : ∀ i, 0 ≤ c i) (hx : G.covers (edges m s) (realWeights x)) :
    ∃ H, G.History (realWeights x) (edges m s) (realWeights c) H ∧
      generate (encode G) (List.ofFn x) (List.ofFn c) s = schedule H := by
  apply generate_history G x c s hc
  intro T hs U hU
  have hload := growth_load (hx.mono hs) hU
  by_contra! h
  have hz : G.load (realWeights x) U = 0 := by
    simp only [Network.load,h,ite_false,sum_const_zero]
  linarith

end Correct
end ForestBCR.Poly
