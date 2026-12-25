import ForestBCR.PolyRayOrder
import ForestBCR.RaySplit

/-!
# Sparse coupling of matched intervals

Only one existing group can be cut when a transfer is made. All
other groups are copied or enlarged intact. Thus the number of
groups is at most the initial number plus the number of transfers.
This avoids expanding a product distribution. Masses are integers
in a common unit, coded in binary. The two integers on an instruction
denote its parent and child. Its list gives all competing children.
-/
namespace ForestBCR.Poly.Couple
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Nodes := List ℕ
abbrev nodesEnc := encList encUnary
abbrev Group := Nodes × ℕ
abbrev groupEnc := encProd nodesEnc encNat
abbrev Groups := List Group
abbrev groupsEnc := encList groupEnc
abbrev Rule := (ℕ × ℕ) × Nodes
abbrev ruleEnc := encProd linkEnc nodesEnc
abbrev Edge := Rule × ℕ
abbrev edgeEnc := encProd ruleEnc encNat
abbrev planEnc := encList edgeEnc
abbrev stateEnc := encProd encNat groupsEnc

def allowed (e : Rule) (s : Nodes) :=
  s.any (fun x => decide (e.1.1 = x)) &&
    !(s.any fun x => e.2.any fun y => decide (x = y))

def debit (e : Rule) (g : Group) : ℕ := if allowed e g.1 then g.2 else 0

def fragments (e : Rule) (v : ℕ) (g : Group) : Groups :=
  if allowed e g.1 && decide (0 < v) then
    if decide (g.2 ≤ v) then [(e.1.2 :: g.1,g.2)]
    else [(e.1.2 :: g.1,v),(g.1,g.2-v)]
  else [g]

def allocate (e : Rule) (s : ℕ × Groups) (g : Group) : ℕ × Groups :=
  (s.1 - debit e g, s.2 ++ fragments e s.1 g)

def transfer (l : Groups) (e : Edge) : Groups :=
  (l.foldl (allocate e.1) (e.2,[])).2

def cascade (l : Groups) (es : List Edge) := es.foldl transfer l

section Time
variable {I : Type} {input : I ↪ List Bool} {e : I → Rule} {s : I → Nodes}
    {g : I → Group} {v : I → ℕ} {l : I → Groups} {es : I → List Edge}

theorem allowed_time (he : ComputableInPolyTime e input ruleEnc)
    (hs : ComputableInPolyTime s input nodesEnc) :
    ComputableInPolyTime (fun z => allowed (e z) (s z)) input encBool := by
  let p := fst input encUnary
  let x := snd input encUnary
  have f := anyWith ((fst encUnary encUnary).decide_eq' (snd _ _)) he.fst'.fst' hs
  have h := anyWith ((fst encUnary encUnary).decide_eq' (snd _ _)) x (he.snd'.comp p)
  exact bool_and.comp (f.prod (bool_not.comp (anyWith h id' hs)))

theorem debit_time (he : ComputableInPolyTime e input ruleEnc)
    (hg : ComputableInPolyTime g input groupEnc) :
    ComputableInPolyTime (fun z => debit (e z) (g z)) input encNat :=
  (allowed_time he hg.fst').ite hg.snd' (const 0)

theorem fragments_time (he : ComputableInPolyTime e input ruleEnc)
    (hv : ComputableInPolyTime v input encNat) (hg : ComputableInPolyTime g input groupEnc) :
    ComputableInPolyTime (fun z => fragments (e z) (v z) (g z)) input groupsEnc := by
  have h := bool_and.comp ((allowed_time he hg.fst').prod (binary_lt' (const 0) hv))
  have b := he.fst'.snd'.cons' hg.fst'
  have k := hg.fst'.prod (binary_sub' hg.snd' hv)
  exact h.ite ((binary_le' hg.snd' hv).ite ((b.prod hg.snd').cons' (const []))
    ((b.prod hv).cons' (k.cons' (const [])))) (hg.cons' (const []))

theorem allocate_time :
    ComputableInPolyTime (fun p : (Rule × (ℕ × Groups)) × Group => allocate p.1.1 p.1.2 p.2)
      (encProd (encProd ruleEnc stateEnc) groupEnc) stateEnc := by
  let p := fst (encProd ruleEnc stateEnc) groupEnc
  let t := snd (encProd ruleEnc stateEnc) groupEnc
  exact (binary_sub' p.snd'.fst' (debit_time p.fst' t)).prod
    (listAppend' p.snd'.snd' (fragments_time p.fst' p.snd'.fst' t))

theorem fragments_size (e : Rule) (v : ℕ) (g : Group) :
    (groupsEnc (fragments e v g)).length ≤
      4*(groupEnc g).length + 8*(ruleEnc e).length + 12 := by
  have hv := Flow.bitmono (Nat.sub_le g.2 v)
  unfold fragments
  split
  · split
    · simp [groupsEnc,groupEnc,nodesEnc,ruleEnc,linkEnc,encList_cons,length_delimit]
      omega
    next h =>
      have := Flow.bitmono (le_of_not_ge (mt decide_eq_true h))
      simp only [encNat_apply] at hv this
      simp [groupsEnc,groupEnc,nodesEnc,ruleEnc,linkEnc,encList_cons,length_delimit]
      omega
  simp [groupsEnc,groupEnc,nodesEnc,ruleEnc,linkEnc,encList_cons,length_delimit]
  omega

theorem transfer_time {r : I → Edge} (hl : ComputableInPolyTime l input groupsEnc)
    (hr : ComputableInPolyTime r input edgeEnc) :
    ComputableInPolyTime (fun z => transfer (l z) (r z)) input groupsEnc := by
  have h := ((PolyBounded.const 4).mul hl.polyBounded_length).add
    (((PolyBounded.const 8).mul hr.fst'.polyBounded_length).add (PolyBounded.const 12))
  refine (foldlWith_of_bounded_growth (step:=allocate) hr.fst' hl
    (hr.snd'.prod (const [])) allocate_time h ?_).snd'
  intro z state g hg
  have h₁ := length_le_encList_of_mem groupEnc hg
  have h₂ := fragments_size (r z).1 state.1 g
  have h₃ := Flow.bitmono (Nat.sub_le state.1 (debit (r z).1 g))
  simp only [allocate,length_encProd,groupsEnc,encList_append,List.length_append] at *
  omega

end Time

@[simp] theorem transfer_nil (e : Rule) (v : ℕ) : transfer [] (e,v) = [] := rfl

theorem transfer_aux (l : Groups) (e : Rule) (v : ℕ) (a : Groups) :
    (l.foldl (allocate e) (v,a)).2 = a ++ transfer l (e,v) := by
  induction l generalizing a v with
  | nil => simp
  | cons g l ih =>
    simp only [transfer,List.foldl_cons,allocate]
    rw [ih,ih,List.append_assoc,List.nil_append]

theorem transfer_cons (g : Group) (l : Groups) (e : Rule) (v : ℕ) :
    transfer (g::l) (e,v) = fragments e v g ++ transfer l (e,v - debit e g) := by
  simp only [transfer,List.foldl_cons,allocate,List.nil_append]
  rw [transfer_aux]
  rfl

@[simp] theorem transfer_zero (l : Groups) (e : Rule) : transfer l (e,0) = l := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [transfer_cons,ih,fragments]

theorem transfer_length (l : Groups) (e : Edge) : (transfer l e).length ≤ l.length + 1 := by
  obtain ⟨e,v⟩ := e
  induction l generalizing v with
  | nil => simp
  | cons g l ih =>
    rw [transfer_cons,List.length_append,List.length_cons]
    have hn := ih (v - debit e g)
    unfold fragments
    split
    next h =>
      split
      · simp;omega
      next h' =>
        rw [debit,ite_eq_left (Bool.and_eq_true_iff.mp h).1,
          Nat.sub_eq_zero_of_le (le_of_not_ge (mt decide_eq_true h')),transfer_zero]
        simp;omega
    simp;omega

theorem transfer_size (l : Groups) (e : Edge) {b : ℕ} (h : ∀ g ∈ l, (groupEnc g).length ≤ b) :
    ∀ g ∈ transfer l e, (groupEnc g).length ≤ b + (edgeEnc e).length + 2 := by
  obtain ⟨e,v⟩ := e
  suffices ∀ v, ∀ g ∈ transfer l (e,v), (groupEnc g).length ≤ b + 2*(ruleEnc e).length + 2 by
    intro g hg
    have := this v g hg
    simp only [edgeEnc,length_encProd] at this ⊢
    omega
  induction l with
  | nil => simp
  | cons g l ih =>
    intro x u hu
    rw [transfer_cons,List.mem_append] at hu
    have hb := h g List.mem_cons_self
    rcases hu with hu|hu
    · unfold fragments at hu
      split at hu
      · split at hu
        · obtain rfl := List.mem_singleton.mp hu
          simp [groupEnc,nodesEnc,ruleEnc,linkEnc,encList_cons,length_delimit] at hb ⊢
          omega
        next h' =>
          have hv := Flow.bitmono (le_of_not_ge (mt decide_eq_true h'))
          have hw := Flow.bitmono (Nat.sub_le g.2 x)
          simp at hu
          rcases hu with rfl|rfl <;>
            simp [groupEnc,nodesEnc,ruleEnc,linkEnc,encList_cons,length_delimit] at hb hv hw ⊢ <;> omega
      obtain rfl := List.mem_singleton.mp hu
      omega
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _ _ hu


theorem cascade_time {I : Type} {input : I ↪ List Bool} {l : I → Groups} {es : I → List Edge}
    (hl : ComputableInPolyTime l input groupsEnc) (he : ComputableInPolyTime es input planEnc) :
    ComputableInPolyTime (fun z => cascade (l z) (es z)) input groupsEnc := by
  let inv (z : I) (s : List Edge) (u : Groups) :=
    u.length ≤ (l z).length + s.length ∧
    ∀ g ∈ u, (groupEnc g).length ≤ (groupsEnc (l z)).length + s.length*((planEnc (es z)).length + 2)
  have f := transfer_time (fst groupsEnc edgeEnc) (snd _ _)
  have n := (length_list' hl).polyBounded.add (length_list' he).polyBounded
  have b := hl.polyBounded_length.add ((length_list' he).polyBounded.mul
    (he.polyBounded_length.add (PolyBounded.const 2)))
  refine (foldl_spec (step:=transfer) (encA:=edgeEnc) he hl f inv ?_ ?_ (n.mul (((PolyBounded.const 2).mul b).add
    (PolyBounded.const 1))) ?_).1
  · intro z
    refine ⟨le_rfl,fun g hg => ?_⟩
    simpa using length_le_encList_of_mem groupEnc hg
  · intro z s u e hp hi
    have hv := transfer_length u e
    have hg := length_le_encList_of_mem edgeEnc (hp.subset (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨ha,hb⟩ := hi
    unfold inv
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_mul,one_mul]
    refine ⟨by omega,fun g h => ?_⟩
    have := transfer_size _ _ hb g h
    unfold planEnc at *
    omega
  · intro z s u hp hi
    obtain ⟨ha,hb⟩ := hi
    refine (length_encList_le groupEnc u hb).trans (Nat.mul_le_mul ?_ ?_)
    · exact ha.trans (Nat.add_le_add_left hp.length_le _)
    have h := Nat.mul_le_mul_right ((planEnc (es z)).length + 2) hp.length_le
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)) _

end ForestBCR.Poly.Couple
