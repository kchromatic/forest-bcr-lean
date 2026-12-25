import ForestBCR.FlowOwnerProof

/-!
# Interface between the binary owner list and a growth history

The machine has exactly the positive support of the paired owner measure.
The direction argument follows the convention of OPath, true for the
first path. Traversal order is certified for both paths of each owner.
-/
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def arcMask (x : Key) (b : Bool) : Mask := if b then x.2.2.2.1 else x.2.2.2.2

def origin (a : Request) (x : Key) (b : Bool) :=
  if decide (touch a x.1 x.2.1 = b) then (endpoint a x.2.1).2 else (endpoint a x.2.1).1

def travel (a : Request) (x : Key) (b : Bool) :=
  ArcOrder.run a.1.1.1.1 x.1 (oriented a) (arcMask x b) (origin a x b)

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {x : X → Key} {b : X → Bool}

theorem arcMask_time (hx : ComputableInPolyTime x input keyEnc)
    (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun z => arcMask (x z) (b z)) input maskEnc :=
  hb.ite hx.snd'.snd'.snd'.fst' hx.snd'.snd'.snd'.snd'

theorem origin_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input keyEnc) (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun z => origin (a z) (x z) (b z)) input encUnary := by
  have v := endpoint_time ha hx.snd'.fst'
  exact ((touch_time ha hx.fst' hx.snd'.fst').decide_eq' hb).ite v.snd' v.fst'

theorem travel_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input keyEnc) (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun z => travel (a z) (x z) (b z)) input (encList encUnary) :=
  ArcOrder.run_time ha.fst'.fst'.fst'.fst' hx.fst' (oriented_time ha)
    (arcMask_time hx hb) (origin_time ha hx hb)
end Time

noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (r : Fin n) (i : Fin d) (t : OTag) (b : Bool) (o : PairTag n d m)

local notation "ord" => priorityOrder (request G c p) d
local notation "H₀" => @mkRun _ _ _ _ _ _ _ _ ord _ _ _ _ _ hist hp

def main (hp : G.Valid id p.real) : let _ := ord; Lists G id p.real :=
  let _ := ord
  ⟨port G c p false,port G c p true, port_ends G c p,
    weights G c p false,weights G c p true, weights_valid G c p false hp,weights_valid G c p true hp⟩

def extra : let _ := ord; Family.Supplements H₀ :=
  fun r t => Supplement.pairs G c p t r hp

include hist in
theorem main_outside (hlog : history (request G c p) = schedule L) :
    let _ := ord
    ∀ t ∈ L, (main G c p hp).outside t.prior :=
  port_outside G c p hist hlog

local notation "l₀" => main G c p hp
local notation "y₀" => extra G c p hp hist

theorem supply_eq :
    let _ := ord
    (quota (request G c p) (slot t) r.val i.val : ℝ) = Family.supply H₀ r t i := by
  rw [quota_eq]
  cases t <;> rfl

theorem seatLoc_eq :
    let _ := ord
    seatLoc (H:=H₀) l₀ y₀ r t b = port G c p (!b) r := by
  cases t <;> cases b <;> rfl

theorem seatPath_eq :
    let _ := ord
    seatPath (H:=H₀) l₀ y₀ r t b = path G c p t (!b) r := by
  cases t <;> cases b <;> rfl

theorem mass_eq :
    let _ := ord
    bill G c p o = Owners.mass (H:=H₀) l₀ y₀ o := by
  rcases o with ⟨r,i,_|l,P,Q⟩ <;> rfl

theorem owner_weight :
    let _ := ord
    (weight (request G c p) (named G c p o) : ℝ) = Owners.mass (H:=H₀) l₀ y₀ o :=
  (weight_eq G c p _).trans (mass_eq G c p hp hist o)

theorem owners (x : Key) :
    let _ := ord
    x ∈ tags (request G c p) ↔
      ∃ o : PairTag n d m, 0 < Owners.mass (H:=H₀) l₀ y₀ o ∧ named G c p o = x := by
  simp only [mem_tags,mass_eq G c p hp hist]

theorem arcMask_eq : arcMask (named G c p o) b = RayIndex.pack (number G c p) (OPath o b) := by
  cases b <;> rfl

theorem origin_eq : origin (request G c p) (named G c p o) b =
    (port G c p (!b) o.1 o.2.1).val := by
  simp only [origin,named,endpoint_eq,port]
  cases b <;> rcases Bool.eq_false_or_eq_true (touch (request G c p) o.1.val o.2.1.val) with h|h <;> simp [h]

theorem valid (hp : G.Valid id p.real) (h : 0 < bill G c p o) :
    Routing.Route G.src G.dst o.1 (port G c p (!b) o.1 o.2.1) (OPath o b) := by
  have hs : path G c p o.2.2.1 (!b) o.1 o.2.1 (OPath o b) ≠ 0 := by
    cases b <;> intro he
    · change path G c p o.2.2.1 true o.1 o.2.1 o.2.2.2.2 = 0 at he
      simp [bill,he] at h
    · change path G c p o.2.2.1 false o.1 o.2.1 o.2.2.2.1 = 0 at he
      simp [bill,he] at h
  cases ht : o.2.2.1 with
  | none =>
    rw [ht] at hs
    exact (weights_valid G c p (!b) hp o.1).support _ _ hs
  | some l =>
    rw [ht] at hs
    exact (Supplement.weights_valid G c p l o.1 (!b) hp).support _ _ hs

theorem travel_eq (hp : G.Valid id p.real) (h : 0 < bill G c p o) :
    ArcOrder.Sequence (number G c p) G.src G.dst o.1 (port G c p (!b) o.1 o.2.1)
      (OPath o b) (travel (request G c p) (named G c p o) b) := by
  have he := valid G c p b o hp h
  have hv := ArcOrder.run_correct (idx:=number G c p) (w:=RayIndex.pack (number G c p) (OPath o b))
    (oriented_eq G c p) (by rw [RayIndex.picked_pack]; exact he :
      Routing.Route G.src G.dst o.1 (port G c p (!b) o.1 o.2.1)
        (picked (number G c p) (RayIndex.pack (number G c p) (OPath o b))))
  rw [RayIndex.picked_pack] at hv
  rw [travel,arcMask_eq,origin_eq]
  exact hv

end
end ForestBCR.Poly.OwnerIndex
