import ForestBCR.FlowOwnerIndex

/-!
Verification of the sparse owner list. Both sides of a key use a
canonical directed mask. Every positive-weight key occurs exactly
once, even if a flow table contains a repeated path.
-/
noncomputable section
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params
open RayIndex (canonical canonical_eq picked_pack pack_picked pack)
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (r : Fin n) (i : Fin d) (t : OTag) (rev : Bool)
    (P : AP (Fin m))

def slot : OTag → ℕ
  | none => 0
  | some l => l.val + 1

theorem slot_lt (t : OTag) : slot t < g+1 := by
  cases t with
  | none => simp [slot]
  | some l => exact Nat.succ_lt_succ l.isLt

theorem slot_injective : Function.Injective slot := by
  rintro (_|i) (_|j) <;> simp [slot,Fin.val_inj]

theorem slot_surj {z : ℕ} (hz : z < g+1) : ∃ t, slot t = z := by
  cases z with
  | zero => exact ⟨none,rfl⟩
  | succ z => exact ⟨some ⟨z,Nat.lt_of_succ_lt_succ hz⟩,rfl⟩

abbrev PairTag (n d m : ℕ) := Owners (Fin n) (Fin d) (Fin m)

def named (o : PairTag n d m) : Key :=
  (o.1.val,o.2.1.val,slot o.2.2.1,pack (number G c p) o.2.2.2.1,pack (number G c p) o.2.2.2.2)

theorem named_injective : Function.Injective (named G c p) := by
  rintro ⟨r,i,t,P,Q⟩ ⟨r',i',t',P',Q'⟩ he
  simp only [named,Prod.mk.injEq,Fin.val_inj] at he
  obtain ⟨rfl,rfl,ht,hP,hQ⟩ := he
  have ht' := slot_injective ht
  have hP' := congrArg (picked (number G c p)) hP
  have hQ' := congrArg (picked (number G c p)) hQ
  rw [picked_pack,picked_pack] at hP' hQ'
  rw [ht',hP',hQ']

def path (t : OTag) (rev : Bool) (r : Fin n) (i : Fin d) (P : AP (Fin m)) :=
  match t with
  | none => weights G c p rev r i P
  | some l => Supplement.weights G c p l rev r i P

def external (t : OTag) (r : Fin n) (i : Fin d) :=
  let _ := priorityOrder (request G c p) d
  match t with
  | none => increment (share p.real r) i
  | some l => ForestBCR.Record.extra p.real r l i

def bill (o : PairTag n d m) :=
  path G c p o.2.2.1 false o.1 o.2.1 o.2.2.2.1 * path G c p o.2.2.1 true o.1 o.2.1 o.2.2.2.2 /
    external G c p o.2.2.1 o.1 o.2.1

theorem quota_eq :
    (quota (request G c p) (slot t) r.val i.val : ℝ) = external G c p t r i := by
  cases t with
  | none =>
    simp only [quota,slot,decide_eq_true_eq,ite_true,external,
      Rat.cast_sub,Rat.cast_min,previous_eq,service_eq,increment,base,share,RatPoint.real]
  | some l => exact Supplement.amount_eq G c p r i l

def recAt (t : OTag) (rev : Bool) (r : Fin n) (j : Fin (steps (request G c p) d)) :=
  item (request G c p) rev (slot t) r.val j.val

theorem path_eq : path G c p t rev r i P =
    assigned (number G c p) (1 / (coin (request G c p) (slot t) r.val:ℝ))
      (recAt G c p t rev r) i P := by
  cases t <;> rfl

theorem width_eq : Flow.width (request G c p) = steps (request G c p) d := by
  simp [Flow.width,steps,request,config,encode]

local instance (priority := 5000) klassArc {m : ℕ} : DecidableEq (Fin m ⊕ Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem side_eq :
    (side (request G c p) rev (slot t) r.val i.val (pack (number G c p) P) : ℝ) =
    path G c p t rev r i P := by
  rw [side,width_eq,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,path_eq,assigned,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [payment,Bool.and_eq_true,decide_eq_true_eq,canonical_eq,apply_ite Rat.cast,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_zero,recAt,output]
  split
  · next h => simp only [h,and_self,ite_true]; ring
  · next h => simp only [h,ite_false]

theorem weight_eq (o : PairTag n d m) : (weight (request G c p) (named G c p o) : ℝ) =
    bill G c p o := by
  simp only [weight,named,Rat.cast_mul,Rat.cast_div,side_eq,quota_eq,bill]

theorem candidate (h : path G c p t rev r i P ≠ 0) :
    pack (number G c p) P ∈ candidates (request G c p) rev (slot t) r.val := by
  rw [path_eq,assigned] at h
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [candidates,width_eq]
  exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,
    (canonical_eq (number G c p) _ _).mpr (mem_filter.mp hj).2.2⟩

theorem candidates_canonical {s} (h : s ∈ candidates (request G c p) rev (slot t) r.val) :
    s = pack (number G c p) (picked (number G c p) s) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  simp only [pack_picked,canonical,List.map_range_eq_ofFn,List.getD_ofFn]

theorem pool_mem (x : Key) (hx : x ∈ pool (request G c p)) :
    ∃ o : PairTag n d m, named G c p o = x := by
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have hn : (request G c p).1.1.1.1 = n := rfl
  simp only [pool,hn,hd,List.mem_flatMap,List.mem_range,cross,List.mem_map] at hx
  obtain ⟨r,hr,i,hi,z,hz,P,hP,Q,hQ,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := slot_surj hz
  let e := number G c p
  refine ⟨(⟨r,hr⟩,⟨i,hi⟩,t,picked e P,picked e Q),?_⟩
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext (candidates_canonical G c p ⟨r,hr⟩ t false hP).symm
      (candidates_canonical G c p ⟨r,hr⟩ t true hQ).symm)))

theorem in_pool (o : PairTag n d m) (h : 0 < bill G c p o) :
    named G c p o ∈ pool (request G c p) := by
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have hn : (request G c p).1.1.1.1 = n := rfl
  obtain ⟨r,i,t,P,Q⟩ := o
  have hP : path G c p t false r i P ≠ 0 := fun he => by simp [bill,he] at h
  have hQ : path G c p t true r i Q ≠ 0 := fun he => by simp [bill,he] at h
  simp only [pool,hn,hd,List.mem_flatMap,List.mem_range,cross,List.mem_map]
  exact ⟨r.val,r.isLt,i.val,i.isLt,slot t,slot_lt t,_,candidate G c p r i t false P hP,
    _,candidate G c p r i t true Q hQ,rfl⟩

theorem mem_tags (x : Key) :
    x ∈ tags (request G c p) ↔ ∃ o : PairTag n d m, 0 < bill G c p o ∧ named G c p o = x := by
  rw [tags,List.mem_filter,List.mem_dedup,decide_eq_true_eq,← Rat.cast_pos (K:=ℝ)]
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨o,rfl⟩ := pool_mem G c p x h
    exact ⟨o,(weight_eq G c p o) ▸ hx,rfl⟩
  rintro ⟨o,h,rfl⟩
  exact ⟨in_pool G c p o h,by rw [weight_eq];exact h⟩
end ForestBCR.Poly.OwnerIndex
