import ForestBCR.PolyGroupTerms

/-!
# Exact duration of the surviving rays

A single integration of the rational clock computes the duration for
a row and endpoint occurrence. Summing with the original service weights
gives the duration statistic on any two deletion masks, including those
produced by the distance-only implementation.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning
open Deletion (labels labels_time flagged flagged_time survivors)

def activeRay (a : Request) (r : ℕ) (u : Tip) (b : Mask) :=
  primary a b u &&
    (!(same a b (address a u) r) && decide (service a u.1 r ≤ 7/5 * previous a u.1 r))

def rayAge (a : Request) (r : ℕ) (u : Tip) : ℚ :=
  integralSum (clock a) fun b => if activeRay a r u b then 1 else 0

def rayWeight (a : Request) (s : Slot) (r : ℕ) (u : Tip) : ℚ :=
  if flagged s u then 0 else service a u.1 r * rayAge a r u

def rayVolume (a : Request) (s : Slot) : ℚ :=
  ((List.range a.1.1.1.1).map fun r =>
    ((labels a.1.1.2.length).map (rayWeight a s r)).sum).sum

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {r : I → ℕ} {u : I → Tip} {b : I → Mask}

theorem activeRay_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc)
    (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => activeRay (a z) (r z) (u z) (b z)) input encBool := by
  have v := bool_not.comp (same_time ha hb (address_time ha hu) hr)
  have f := rat_le' (service_time ha hu.fst' hr) (rat_mul' (const (7/5)) (previous_time ha hu.fst' hr))
  exact bool_and.comp ((primary_time ha hb hu).prod (bool_and.comp (v.prod f)))

theorem rayAge_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => rayAge (a z) (r z) (u z)) input encRat := by
  let p := fst input maskEnc
  have f := activeRay_time (ha.comp p) (hr.comp p) (hu.comp p) (snd _ _)
  exact integralSum_time (f:=fun z b => if activeRay (a z) (r z) (u z) b then 1 else 0)
    (clock_time.comp ha) (f.ite (const 1) (const 0))

theorem rayWeight_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => rayWeight (a z) (s z) (r z) (u z)) input encRat :=
  (flagged_time hs hu).ite (const 0) (rat_mul' (service_time ha hu.fst' hr) (rayAge_time ha hr hu))

theorem rayVolume_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun z => rayVolume (a z) (s z)) input encRat := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  have f := rayWeight_time (ha.comp q.fst') (hs.comp q.fst') q.snd' (snd _ _)
  have ids := labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd')
  have v := mapWithInput (f:=fun z : I × ℕ => rayWeight (a z.1) (s z.1) z.2) ids f
  exact rat_sum.comp (listTabulate ha.fst'.fst'.fst'.fst' (rat_sum.comp v))

end Time

section Correct
attribute [local instance 5000] LinearOrder.toDecidableEq
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  {L : List (Phase (Fin n) (Fin m))} (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)

include hg hx hr in
theorem activeRay_eq {t : ℕ} (r : Fin n) (u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Primary t (k (H.edges t)) →
      (activeRay (request G c p) r.val (stamp u) (mask (H.edges t)) = true ↔
        u ∈ H.rays k r (H.edges t)) := by
  let _ := priorityOrder (request G c p) d
  intro _ hk
  have hp := primary_eq G c p hg (edges_mask _).symm u hk
  have he : same (request G c p) (mask (H.edges t)) (H.loc u).val r.val = true ↔
      H.root r ∈ H.holder (H.edges t) u := by
    rw [same_eq,edges_mask,Run.holder,hr,id_eq,hg,mem_part_iff_eq (G.mem_parts _ _),eq_comm]
  simp only [activeRay,Bool.and_eq_true,hp,Bool.not_eq_true',← Bool.not_eq_true,
    address_eq G c p hg,he,decide_eq_true_eq,Run.rays,mem_filter,largeRecord,
    not_lt,show (stamp u).1 = u.1.val from rfl]
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,
    previous_eq,service_eq,hx]
  rfl

include hg hx hr hw

theorem rayAge_eq (r : Fin n) (u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (rayAge (request G c p) r.val (stamp u) : ℝ) = H.rayTime k L r u := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  apply integralSum_correct hw
  intro P hP
  obtain ⟨j,hj⟩ := hs.covers _ hP
  rw [← hj,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  exact if_congr (activeRay_eq G c p hg hx hr r u (hk j)) rfl rfl

theorem rayVolume_eq (s : Slot) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (rayVolume (request G c p) s : ℝ) = H.rayTotal k L (survivors d s) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [rayVolume,len,show (request G c p).1.1.1.1 = n from rfl,
    List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,Run.rayTotal]
  refine sum_congr rfl fun r _ => ?_
  rw [Deletion.labels_sum,show survivors d s = univ.filter (· ∈ survivors d s) by ext; simp,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [rayWeight,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_mul,
    rayAge_eq G c p hg hx hr hw r u hs hk,service_eq,survivors,mem_compl,Deletion.mem_deleted,
    ite_not,show (stamp u).1 = u.1.val from rfl,Run.mass,hx]
  rfl

end Correct
end ForestBCR.Poly
