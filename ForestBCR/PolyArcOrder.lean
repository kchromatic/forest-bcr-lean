import ForestBCR.FlowRegister

/-!
# Listing the arc indices of a masked route in traversal order

At each step the machine follows the first marked outgoing arc,
prepending its index to a reverse list. It freezes on reaching the
specified root. The number of iterations is the length of the arc list.
On arbitrary data all stored vertex and arc indices are bounded by the
declared dimensions. For a route there is exactly one marked outgoing
arc at every visited vertex before the root.
-/
namespace ForestBCR.Poly.ArcOrder
open Turing.MultiTapeTM ComputableInPolyTime Flow

abbrev Args := (ℕ × ℕ) × Links × Mask
abbrev argsEnc := encProd linkEnc (encProd linksEnc maskEnc)
abbrev State := ℕ × List ℕ
abbrev stateEnc := encProd encUnary (encList encUnary)

def fromHere (l : Links) (w : Mask) (v e : ℕ) :=
  decide ((l.getD e (0,0)).1 = v) && w.getD e false

def first (l : Links) (w : Mask) (v : ℕ) :=
  ((List.range l.length).find? (fromHere l w v)).getD 0

def step (z : Args) (u : State) : State :=
  let e := first z.2.1 z.2.2 u.1
  let v := (z.2.1.getD e (0,0)).2
  if decide (u.1 = z.1.2) then u else
  (min z.1.1 v,min z.2.1.length e :: u.2)

def run (n r : ℕ) (l : Links) (w : Mask) (v : ℕ) :=
  (((step ((n,r),l,w))^[l.length] (v,[])).2).reverse

def arcs (a : Request) (r : ℕ) (u : Tip) (w : Mask) :=
  run a.1.1.1.1 r (oriented a) w (address a u)

section Time
variable {X : Type} {input : X ↪ List Bool} {n r v : X → ℕ} {l : X → Links} {w : X → Mask}
    {a : X → Request} {u : X → Tip}

theorem first_time (hl : ComputableInPolyTime l input linksEnc)
    (hw : ComputableInPolyTime w input maskEnc) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun x => first (l x) (w x) (v x)) input encUnary := by
  let p := fst input encUnary
  let i := snd input encUnary
  have a := (listGetDWithInput (hl.comp p) i (0,0)).fst'.decide_eq' (hv.comp p)
  have b := listGetDWithInput (hw.comp p) i false
  exact optionGetDWithInput (findWithInput (test:=fun x => fromHere (l x) (w x) (v x))
    (range.comp (length_list' hl)) (bool_and.comp (a.prod b))) (const 0)

theorem step_time : ComputableInPolyTime (fun z : Args × State => step z.1 z.2)
    (encProd argsEnc stateEnc) stateEnc := by
  let z := fst argsEnc stateEnc
  let u := snd argsEnc stateEnc
  have e := first_time z.snd'.fst' z.snd'.snd' u.fst'
  have len := length_list' z.snd'.fst'
  have v := (listGetDWithInput z.snd'.fst' e (0,0)).snd'
  have eq (a b : ℕ) : min a b = if decide (a < b) then a else b := by split <;> simp_all; omega
  simp only [step,eq]
  exact (u.fst'.decide_eq' z.fst'.snd').ite u
    (((unary_lt' z.fst'.fst' v).ite z.fst'.fst' v).prod (((unary_lt' len e).ite len e).cons' u.snd'))

theorem step_bound (z : Args) (u : State) :
    (stateEnc (step z u)).length ≤ (stateEnc u).length + (2*z.1.1+2*z.2.1.length+1) := by
  unfold step
  dsimp only
  split
  · omega
  · simp only [stateEnc,length_encProd,encUnary_apply,List.length_replicate,encList_cons,
      List.length_append,length_delimit]
    omega

theorem run_time (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime r input encUnary)
    (hl : ComputableInPolyTime l input linksEnc) (hw : ComputableInPolyTime w input maskEnc)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun x => run (n x) (r x) (l x) (w x) (v x)) input (encList encUnary) := by
  have h := ((PolyBounded.const 2).mul hn.polyBounded).add
    ((PolyBounded.const 2).mul (length_list' hl).polyBounded)
  have t := iterateWith_of_bounded_growth (step:=step) ((hn.prod hr).prod (hl.prod hw))
    (length_list' hl) (hv.prod (const [])) step_time (h.add (PolyBounded.const 1))
    (fun _ _ => step_bound _ _)
  exact (listReverse _).comp t.snd'

theorem arcs_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hu : ComputableInPolyTime u input tipEnc)
    (hw : ComputableInPolyTime w input maskEnc) :
    ComputableInPolyTime (fun x => arcs (a x) (r x) (u x) (w x)) input (encList encUnary) :=
  run_time ha.fst'.fst'.fst'.fst' hr (oriented_time ha) hw (address_time ha hu)

end Time
end ForestBCR.Poly.ArcOrder
