import ForestBCR.FlowSeats

/-! # Machine tests and masses for the owner part of a port -/
namespace ForestBCR.Poly.OwnerIndex
open Flow Turing.MultiTapeTM ComputableInPolyTime

def inside (a : Request) (s : Mask) (u : Tip) (v : ℕ) := same a s v (address a u)

def faces (a : Request) (s : Mask) (u : Tip) (r v : ℕ) :=
  if inside a s u r then !(inside a s u v) else inside a s u v

def listId (a : Request) (s : Mask) (u : Tip) (r : ℕ) :=
  if inside a s u r then 0
  else if Supplement.isLarge a u.1 r then Supplement.residue a u.1 r + 1 else 0

def firstSide (a : Request) (s : Mask) (u : Tip) (r : ℕ) :=
  if inside a s u r then true else localSide a r u

def guest (a : Request) (s : Mask) (u : Tip) (r i : ℕ) :=
  if inside a s u r then !(met a i s)
  else Supplement.isLarge a u.1 r && decide (i = u.1)

def exits (a : Request) (s : Mask) (u : Tip) (r : ℕ) (w : Mask) (e : ℕ) :=
  let v := (oriented a).getD e (0,0)
  w.getD e false && (faces a s u r v.1 && !(faces a s u r v.2))

def selected (a : Request) (s : Mask) (u : Tip) (r : ℕ) (w : Mask) (e : ℕ) :=
  exits a s u r w e &&
    (List.range (oriented a).length).all fun j => !(exits a s u r w j) || decide (e ≤ j)

def present (a : Request) (s : Mask) (u : Tip) (r : ℕ) (x : Key) (e : ℕ) :=
  decide (x.1 = r) && (decide (x.2.2.1 = listId a s u r) &&
    (guest a s u r x.2.1 && selected a s u r (arcMask x (firstSide a s u r)) e))

def room (a : Request) (s : Mask) (u : Tip) (r : ℕ) (x : Key) (e : ℕ) :=
  if present a s u r x e then weight a x else 0

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {u : X → Tip}
    {s w : X → Mask} {x : X → Key} {r i e v : X → ℕ}

theorem inside_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun j => inside (a j) (s j) (u j) (v j)) input encBool :=
  same_time ha hs hv (address_time ha hu)

theorem faces_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun j => faces (a j) (s j) (u j) (r j) (v j)) input encBool := by
  have b := inside_time ha hs hu hv
  exact (inside_time ha hs hu hr).ite (bool_not.comp b) b

theorem listId_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun j => listId (a j) (s j) (u j) (r j)) input encNat := by
  have z := binary_add' (Supplement.residue_time ha hu.fst' hr) (const 1)
  have b := Supplement.isLarge_time ha hu.fst' hr
  exact (inside_time ha hs hu hr).ite (const 0) (b.ite z (const 0))

theorem firstSide_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun j => firstSide (a j) (s j) (u j) (r j)) input encBool :=
  (inside_time ha hs hu hr).ite (const true)
    ((touch_time ha hr hu.fst').decide_eq' hu.snd')

theorem guest_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun j => guest (a j) (s j) (u j) (r j) (i j)) input encBool :=
  (inside_time ha hs hu hr).ite (bool_not.comp (met_time ha hi hs))
    (bool_and.comp ((Supplement.isLarge_time ha hu.fst' hr).prod (hi.decide_eq' hu.fst')))

theorem exits_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hw : ComputableInPolyTime w input maskEnc)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => exits (a j) (s j) (u j) (r j) (w j) (e j)) input encBool := by
  have v := listGetDWithInput (oriented_time ha) he (0,0)
  have f := faces_time ha hs hu hr v.fst'
  have g := faces_time ha hs hu hr v.snd'
  exact bool_and.comp ((listGetDWithInput hw he false).prod
    (bool_and.comp (f.prod (bool_not.comp g))))

theorem selected_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hw : ComputableInPolyTime w input maskEnc)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => selected (a j) (s j) (u j) (r j) (w j) (e j)) input encBool := by
  let p := fst input encUnary
  let i := snd input encUnary
  have f := exits_time (ha.comp p) (hs.comp p) (hu.comp p) (hr.comp p) (hw.comp p) i
  have b := bool_or.comp ((bool_not.comp f).prod (unary_le' (he.comp p) i))
  have q := allWith b id' (range.comp (length_list' (oriented_time ha)))
  exact bool_and.comp ((exits_time ha hs hu hr hw he).prod q)

theorem present_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hx : ComputableInPolyTime x input keyEnc)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => present (a j) (s j) (u j) (r j) (x j) (e j)) input encBool := by
  have k := (unary_to_binary.comp hx.snd'.snd'.fst').decide_eq' (listId_time ha hs hu hr)
  have q := guest_time ha hs hu hr hx.snd'.fst'
  have p := selected_time ha hs hu hr (arcMask_time hx (firstSide_time ha hs hu hr)) he
  exact bool_and.comp ((hx.fst'.decide_eq' hr).prod
    (bool_and.comp (k.prod (bool_and.comp (q.prod p)))))

theorem room_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (hx : ComputableInPolyTime x input keyEnc)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => room (a j) (s j) (u j) (r j) (x j) (e j)) input encRat :=
  (present_time ha hs hu hr hx he).ite (weight_time ha hx) (const 0)

end Time
end ForestBCR.Poly.OwnerIndex
