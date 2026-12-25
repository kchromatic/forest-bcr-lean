import ForestBCR.FlowOrient

/-! # Scaling the capacities and owner increments to a common denominator -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def arcList (a : Request) (r : ℕ) :=
  let v := a.2.1.getD r ([],[])
  v.1 ++ v.2

def requests (a : Request) (r : ℕ) :=
  (List.range a.1.1.2.length).map fun i =>
    service a i r - min (service a i r) (previous a i r)

def unit (a : Request) (r : ℕ) := denom (arcList a r ++ requests a r)

def amounts (a : Request) (r : ℕ) : Pair :=
  ((arcList a r).map (integral (unit a r)),(requests a r).map (integral (unit a r)))

def args (a : Request) (rev : Bool) (r : ℕ) : Args :=
  ((a.1.1.1.1,r),oriented a,sites a rev r)

def entry (a : Request) (rev : Bool) (r k : ℕ) :=
  row (args a rev r) (amounts a r) k

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {r k : X → ℕ}
    {w : X → Costs} {u : X → ℕ}

theorem arcList_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun x => arcList (a x) (r x)) input costsEnc := by
  have v := listGetDWithInput ha.snd'.fst' hr ([],[])
  exact listAppend' v.fst' v.snd'

theorem requests_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun x => requests (a x) (r x)) input costsEnc := by
  let z := fst input encUnary
  let i := snd input encUnary
  have s := service_time (ha.comp z) i (hr.comp z)
  have p := previous_time (ha.comp z) i (hr.comp z)
  exact listTabulate (length_list' ha.fst'.fst'.snd') (rat_sub' s (rat_min.comp (s.prod p)))

theorem unit_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun x => unit (a x) (r x)) input encNat :=
  denom_time.comp (listAppend' (arcList_time ha hr) (requests_time ha hr))

theorem multiply_time (hw : ComputableInPolyTime w input costsEnc)
    (hu : ComputableInPolyTime u input encNat) :
    ComputableInPolyTime (fun x => (w x).map (integral (u x))) input weightsEnc := by
  let q := snd input encRat
  have a := intBin_natAbs.comp (rat_num.comp q)
  have b := binary_div' (hu.comp (fst _ _)) (rat_den.comp q)
  exact mapWithInput (f:=fun x => integral (u x)) hw (binary_mul.comp (a.prod b))

theorem entry_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hr : ComputableInPolyTime r input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => entry (a x) rev (r x) (k x)) input recordEnc := by
  have u := unit_time ha hr
  have w := multiply_time (arcList_time ha hr) u
  have d := multiply_time (requests_time ha hr) u
  exact row_time ((ha.fst'.fst'.fst'.fst'.prod hr).prod
    ((oriented_time ha).prod (sites_time ha rev hr))) (w.prod d) hk

end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (r : Fin n)

noncomputable def scale (a : Request) (r : Fin n) : ℝ := 1 / unit a r.val

theorem scale_pos (a : Request) (r : Fin n) : 0 < scale a r := by
  unfold scale unit
  exact one_div_pos.mpr (Nat.cast_pos.mpr (denom_pos _))

theorem scaled_arc (hp : G.Valid id p.real) :
    (fun e => scale (request G c p) r *
      now (number G c p) (amounts (request G c p) r.val) e) = arcs p.real r := by
  let a := request G c p
  have he : arcList a r.val = List.ofFn (p.fwd r) ++ List.ofFn (p.rev r) := by
    simp only [arcList,a,request,RatPoint.rows,List.getD_ofFn]
  funext e
  change scale a r * ((List.getD ((arcList a r.val).map (integral (unit a r.val)))
    (number G c p e).val 0:ℕ):ℝ) = _
  rw [he,List.map_append,List.map_ofFn,List.map_ofFn]
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp),List.getD_ofFn _ i]
    apply integral_eq (c:=arcList a r.val ++ requests a r.val) _ (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.fwd r i))
    rw [he];exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn _ i]
    apply integral_eq (c:=arcList a r.val ++ requests a r.val) _ (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.rev r i))
    rw [he];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem scaled_owner :
    let _ := priorityOrder (request G c p) d
    (fun j : Fin d => scale (request G c p) r * due (amounts (request G c p) r.val) j) =
      increment (share p.real r) := by
  let a := request G c p
  let _ := priorityOrder a d
  let f (i : Fin d) := service a i.val r.val - min (service a i.val r.val) (previous a i.val r.val)
  have he : requests a r.val = List.ofFn f := by
    have hlen : a.1.1.2.length = d := by simp [a,request,config,encode]
    rw [requests,hlen,List.map_range_eq_ofFn]
  funext i
  have hv : (f i:ℝ) = increment (share p.real r) i := by
    unfold f
    simp only [Rat.cast_sub,Rat.cast_min,previous_eq,service_eq,a,increment,base,share,RatPoint.real]
  change scale a r * ((List.getD ((requests a r.val).map (integral (unit a r.val))) i.val 0:ℕ):ℝ) = _
  rw [he,List.map_ofFn,List.getD_ofFn,← hv]
  exact integral_eq (c:=arcList a r.val ++ requests a r.val)
    (List.mem_append_right _ (he.symm ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)) (sub_nonneg.mpr (min_le_left ..))

end Correct
end ForestBCR.Flow
