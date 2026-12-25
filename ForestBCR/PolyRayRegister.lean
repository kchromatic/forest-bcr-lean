import ForestBCR.PolyRayTime

/-!
# The finite register of positive-duration ray labels

The machine enumerates all row-label pairs and discards deleted or
zero-duration entries. A comparison of exact rational durations with
the enumeration index for ties implements a linear order on the
register. Thus the active earlier set of each scan is also available
as an explicit polynomial-time list.
-/
namespace ForestBCR.Poly.RayIndex
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning
open Deletion (labels labels_time flagged flagged_time survivors)

abbrev Key := ℕ × Tip
abbrev keyEnc := encProd encUnary tipEnc

def allKeys (a : Request) : List Key :=
  (List.range a.1.1.1.1).flatMap fun r => (labels a.1.1.2.length).map (r,·)

def kept (a : Request) (s : Slot) (j : Key) :=
  !(flagged s j.2) && decide (0 < rayAge a j.1 j.2)

def names (a : Request) (s : Slot) :=
  (allKeys a).filter (kept a s)

def before (a : Request) (i j : Key) :=
  let x := rayAge a i.1 i.2
  let y := rayAge a j.1 j.2
  decide (x < y) ||
    (decide (x = y) && decide ((allKeys a).idxOf i < (allKeys a).idxOf j))

def previous (a : Request) (s : Slot) (j : Key) :=
  (names a s).filter fun i => before a i j && decide (i.1 = j.1)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {i j : I → Key}

theorem allKeys_time (ha : ComputableInPolyTime a input requestEnc) :
    ComputableInPolyTime (fun z => allKeys (a z)) input (encList keyEnc) := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) tipEnc
  have l := labels_time.comp (length_list' (ha.comp p).fst'.fst'.snd')
  have f := mapWithInput (f:=fun z : I × ℕ => (z.2,·)) l (q.snd'.prod (snd _ _))
  exact flatMapWithInput (f:=fun z r => (labels (a z).1.1.2.length).map (r,·))
    (range.comp ha.fst'.fst'.fst'.fst') f

theorem kept_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun z => kept (a z) (s z) (j z)) input encBool :=
  bool_and.comp ((bool_not.comp (flagged_time hs hj.snd')).prod
    (rat_lt' (const 0) (rayAge_time ha hj.fst' hj.snd')))

theorem names_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun z => names (a z) (s z)) input (encList keyEnc) := by
  let p := fst input keyEnc
  exact filterWith (kept_time (ha.comp p) (hs.comp p) (snd _ _)) id' (allKeys_time ha)

theorem before_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input keyEnc) (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun z => before (a z) (i z) (j z)) input encBool := by
  have x := rayAge_time ha hi.fst' hi.snd'
  have y := rayAge_time ha hj.fst' hj.snd'
  have l := allKeys_time ha
  have z := unary_lt' (idxOfWithInput l hi) (idxOfWithInput l hj)
  exact bool_or.comp ((rat_lt' x y).prod (bool_and.comp ((x.decide_eq' y).prod z)))

theorem previous_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun z => previous (a z) (s z) (j z)) input (encList keyEnc) := by
  let p := fst input keyEnc
  let i := snd input keyEnc
  have f := before_time (ha.comp p) i (hj.comp p)
  exact filterWith (bool_and.comp (f.prod (i.fst'.decide_eq' (hj.comp p).fst'))) id' (names_time ha hs)

end Time

section Correct
open scoped Classical
noncomputable section

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  {L : List (Phase (Fin n) (Fin m))}

def key (j : Fin n × Fin d × Bool) : Key := (j.1.val,stamp j.2)

theorem key_injective : Function.Injective (key (n:=n) (d:=d)) := by
  rintro ⟨r,i,b⟩ ⟨s,j,c⟩ h
  simpa [key,stamp,Fin.val_inj] using h

theorem mem_allKeys (j : Key) :
    j ∈ allKeys (request G c p) ↔ ∃ z : Fin n × Fin d × Bool, key z = j := by
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [allKeys,len,show (request G c p).1.1.1.1 = n from rfl,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,rfl⟩ := (Deletion.mem_labels _).mp hu
    exact ⟨(⟨r,List.mem_range.mp hr⟩,z),rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,List.mem_range.mpr z.1.isLt,List.mem_map.mpr
    ⟨_,(Deletion.mem_labels _).mpr ⟨z.2,rfl⟩,rfl⟩⟩

variable [ord : LinearOrder (Fin d)] (k L) (s : Slot)
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))

abbrev Index (H : Run (Fin n) (Fin m) (Fin d) (Fin n))
    (k : Finset (Fin m) → Finset (Fin n) → Fin d) (L : List (Phase (Fin n) (Fin m))) (s : Slot) :=
  Run.Register.Index H k L (survivors d s)

def label (j : Index H k L s) := key j.val

include hord hg hx hr hw hs hk in
theorem age (z : Fin n × Fin d × Bool) :
    (rayAge (request G c p) z.1.val (stamp z.2) : ℝ) = H.rayTime k L z.1 z.2 := by
  subst ord
  exact rayAge_eq G c p hg hx hr hw z.1 z.2 hs hk

include hord hg hx hr hw hs hk in
theorem mem_names (j : Key) :
    j ∈ names (request G c p) s ↔ ∃ z : Index H k L s, label k L s z = j := by
  rw [names,List.mem_filter,mem_allKeys]
  have h (z : Fin n × Fin d × Bool) :
      kept (request G c p) s (key z) = true ↔
      z.2 ∈ survivors d s ∧ 0 < H.rayTime k L z.1 z.2 := by
    simp only [kept,key,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,
      ← Rat.cast_pos (K:=ℝ),age G c p k L hord hg hx hr hw hs hk,survivors,mem_compl,Deletion.mem_deleted]
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,(h _).mp hz⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨⟨z.val,rfl⟩,(h _).mpr z.property⟩

def pos (a : Request) (j : Key) := toLex (rayAge a j.1 j.2,(allKeys a).idxOf j)

@[instance_reducible]
def order (H : Run (Fin n) (Fin m) (Fin d) (Fin n)) :
    LinearOrder (Index H k L s) :=
  LinearOrder.lift' (fun j => pos (request G c p) (label k L s j)) (by
    intro i j h
    have hm := (mem_allKeys G c p (label k L s i)).mpr ⟨i.val,rfl⟩
    exact Subtype.ext (key_injective ((List.idxOf_inj hm).mp
      (congrArg (fun z => (ofLex z).2) h))))

theorem before_eq (i j : Index H k L s) :
    before (request G c p) (label k L s i) (label k L s j) = true ↔
      @LT.lt _ (order G c p k L s H).toLT i j := by
  let a := request G c p
  change _ ↔ pos a (label k L s i) < pos a (label k L s j)
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,pos,Prod.Lex.lt_iff,a]
  rfl

def register (hord : ord = priorityOrder (request G c p) d)
    (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
    (hw : observe (clock (request G c p)) = phases L)
    (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t))) :
    let _ := order G c p k L s H
    H.Register k L (survivors d s) (Index H k L s) :=
  let _ := order G c p k L s H
  { row := fun j => j.val.1
    label := fun j => j.val.2
    survives := fun j => j.property.1
    positive := fun j => j.property.2
    unique := fun _ _ h h' => Subtype.ext (Prod.ext h h')
    all := fun r u h h' => ⟨⟨(r,u),h,h'⟩,rfl,rfl⟩
    order := by
      intro i j h
      rw [← age G c p k L hord hg hx hr hw hs hk i.val,← age G c p k L hord hg hx hr hw hs hk j.val]
      apply Rat.cast_le.mpr
      let a := request G c p
      change pos a (label k L s i) < pos a (label k L s j) at h
      rcases (Prod.Lex.lt_iff.mp h) with h|h
      · exact le_of_lt h
      exact le_of_eq h.1 }

local instance (priority := 5000) klassRay {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

include hord hg hx hr hw hs hk in
theorem previous_eq (j : Index H k L s) (x : Key) :
    let _ := order G c p k L s H
    let b := register G c p k L s hord hg hx hr hw hs hk
    x ∈ previous (request G c p) s (label k L s j) ↔
      ∃ i ∈ (b.earlier j).active, label k L s i = x := by
  let _ := order G c p k L s H
  intro _ b
  rw [previous,List.mem_filter,mem_names G c p k L s hord hg hx hr hw hs hk]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    rw [Bool.and_eq_true,before_eq,decide_eq_true_eq] at h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h.1,Fin.ext h.2⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨_,h,h'⟩ := mem_filter.mp hi
  rw [Bool.and_eq_true,before_eq,decide_eq_true_eq]
  exact ⟨⟨i,rfl⟩,h,congrArg Fin.val h'⟩

end
end Correct
end ForestBCR.Poly.RayIndex
