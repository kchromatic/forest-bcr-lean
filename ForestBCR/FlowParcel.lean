import ForestBCR.FlowWitness
import ForestBCR.Register

/-! # The single-label directed path lists used in the restoration scans -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def denomination (a : Request) (r : ℕ) (u : Tip) := denom (service a u.1 r :: arcList a r)

def stock (a : Request) (r : ℕ) (u : Tip) : Pair :=
  let v := denomination a r u
  ((arcList a r).map (integral v),[integral v (service a u.1 r)])

def raw (a : Request) (r : ℕ) (u : Tip) (k : ℕ) :=
  row ((a.1.1.1.1,r),oriented a,[address a u]) (stock a r u) k

abbrev Parcel := Mask × ℚ
abbrev parcelEnc := encProd maskEnc encRat

def parcel (a : Request) (r : ℕ) (u : Tip) (k : ℕ) : Parcel :=
  let z := raw a r u k
  (z.1.2,(z.2:ℚ)/denomination a r u)

def parcels (a : Request) (r : ℕ) (u : Tip) :=
  (List.range ((oriented a).length + 1)).map (parcel a r u)

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {r k : X → ℕ} {u : X → Tip}

theorem parcel_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => parcel (a x) (r x) (u x) (k x)) input parcelEnc := by
  have v := service_time ha hu.fst' hr
  have ar := arcList_time ha hr
  have D := denom_time.comp (v.cons' ar)
  have f := (multiply_time ar D).prod (multiply_time (v.cons' (const [])) D)
  have t := ((ha.fst'.fst'.fst'.fst'.prod hr).prod
    ((oriented_time ha).prod ((address_time ha hu).cons' (const []))))
  have z := row_time t f hk
  exact z.fst'.snd'.prod (rat_div' (rat_natCast.comp z.snd') (rat_natCast.comp D))

theorem parcels_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun x => parcels (a x) (r x) (u x)) input (encList parcelEnc) := by
  let p := fst input encUnary
  exact listTabulate (g:=fun x => parcel (a x) (r x) (u x))
    (unary_add' (length_list' (oriented_time ha)) (const 1))
    (parcel_time (ha.comp p) (hr.comp p) (hu.comp p) (snd _ _))

end Time

noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (r : Fin n) (u : Fin d × Bool)

def denominator (a : Request) (r : Fin n) (u : Fin d × Bool) : ℝ :=
  1/denomination a r.val (stamp u)

theorem arcs_raw (hp : G.Valid id p.real) :
    (fun e => denominator (request G c p) r u *
      now (number G c p) (stock (request G c p) r.val (stamp u)) e) = arcs p.real r := by
  let a := request G c p
  let v := service a u.1.val r.val :: arcList a r.val
  have he : arcList a r.val = List.ofFn (p.fwd r) ++ List.ofFn (p.rev r) := by
    simp only [arcList,a,request,RatPoint.rows,List.getD_ofFn]
  funext e
  change 1/(denom v:ℝ) * ((List.getD ((arcList a r.val).map (integral (denom v)))
    (number G c p e).val 0:ℕ):ℝ) = _
  rw [he,List.map_append,List.map_ofFn,List.map_ofFn]
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp),List.getD_ofFn _ i]
    apply integral_eq (c:=v) _ (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.fwd r i))
    exact List.mem_cons_of_mem _ (he.symm ▸ List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn _ i]
    apply integral_eq (c:=v) _ (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.rev r i))
    exact List.mem_cons_of_mem _ (he.symm ▸ List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem due_raw (hp : G.Valid id p.real) :
    (fun j : Fin 1 => denominator (request G c p) r u *
      due (stock (request G c p) r.val (stamp u)) j) = fun _ => p.real.p u.1 r := by
  funext j
  rw [Subsingleton.elim j 0]
  have he := integral_eq (c:=service (request G c p) u.1.val r.val :: arcList (request G c p) r.val)
    List.mem_cons_self (by rw [service_eq];exact Rat.cast_nonneg (K:=ℝ) |>.mp (hp.p u.1 r))
  have h := service_eq G c p u.1 r
  conv_rhs at he => rw [h]
  exact he

def single (a : Request) (r : Fin n) (u : Fin d × Bool) (j : Fin (steps a 1)) :=
  raw a r.val (stamp u) j.val

def source (u : Fin d × Bool) : Fin n := if u.2 then G.second u.1 else G.first u.1

theorem single_valid (hp : G.Valid id p.real) :
    let a := request G c p
    Result (number G c p) G.src G.dst (fun _ : Fin 1 => source G u) r
      (now (number G c p) (stock a r.val (stamp u))) (due (stock a r.val (stamp u)))
      (single a r u) := by
  let a := request G c p
  have hs (i : Fin 1) : [address a (stamp u)].getD i.val 0 = (source G u).val := by
    rw [Subsingleton.elim i 0]
    change address a (stamp u) = _
    simp only [address,stamp,a,endpoint_eq,source]
    split <;> rfl
  have hu : 0 < denominator a r u := one_div_pos.mpr (Nat.cast_pos.mpr (denom_pos _))
  refine row_correct (number G c p) (oriented_eq G c p) (s:=fun _ => source G u)
    hs rfl ?_ rfl hu ?_
  · simp [stock,arcList,oriented,request,RatPoint.rows,config,encode,links]
  rw [arcs_raw G c p r u hp,due_raw G c p r u hp]
  intro U hr
  rw [Fintype.sum_unique,arcs_out]
  split
  next h =>
    apply hp.cut r u.1 U hr
    unfold source at h
    split at h
    · exact .inr h
    · exact .inl h
  rw [← arcs_out]
  exact sum_nonneg fun e _ => mul_nonneg (by unfold Pruning.leaves;split <;> simp) (hp.arc_nn _ _)

end
end ForestBCR.Flow
