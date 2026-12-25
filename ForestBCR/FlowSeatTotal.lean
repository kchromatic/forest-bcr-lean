import ForestBCR.FlowSeatProof

/-!
Total owner load and directed capacity at each location. The sum
uses the actual sparse list and is valid for zero capacity as well.
-/
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params Routing
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def occupied (a : Request) (s : Mask) (u : Tip) (r e : ℕ) :=
  ((tags a).map fun x => room a s u r x e).sum

def capacity (a : Request) (s : Mask) (u : Tip) (r e : ℕ) :=
  let v := (oriented a).getD e (0,0)
  if faces a s u r v.1 && !(faces a s u r v.2) then (arcList a r).getD e 0 else 0

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {u : X → Tip}
    {s : X → Mask} {r e : X → ℕ}

theorem occupied_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => occupied (a j) (s j) (u j) (r j) (e j)) input encRat := by
  let p := fst input keyEnc
  have f := room_time (ha.comp p) (hs.comp p) (hu.comp p) (hr.comp p) (snd _ _) (he.comp p)
  exact rat_sum.comp (mapWithInput (f:=fun j x => room (a j) (s j) (u j) (r j) x (e j))
    (tags_time.comp ha) f)

theorem capacity_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hr : ComputableInPolyTime r input encUnary) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => capacity (a j) (s j) (u j) (r j) (e j)) input encRat := by
  have v := listGetDWithInput (oriented_time ha) he (0,0)
  have f := faces_time ha hs hu hr v.fst'
  have g := faces_time ha hs hu hr v.snd'
  exact (bool_and.comp (f.prod (bool_not.comp g))).ite
    (listGetDWithInput (arcList_time ha hr) he 0) (const 0)
end Time

noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    (s : Mask) (hP : ∃ t ∈ L, t.prior = edges m s)
    (r : Fin n) (u : Fin d × Bool) (e : Fin m ⊕ Fin m)
local notation "ord" => priorityOrder (request G c p) d
local notation "H₀" => @mkRun _ _ _ _ _ _ _ _ ord _ _ _ _ _ hist hp
local notation "l₀" => main G c p hp
local notation "y₀" => extra G c p hp hist
local notation "a₀" => request G c p
local notation "e₀" => number G c p
local notation "z₀" => seats G c p hp hist r u hlog (edges m s) hP

theorem sum_tags (f : Key → ℚ) (w : PairTag n d m → ℝ)
    (he : ∀ o, (f (named G c p o) : ℝ) = w o)
    (hz : ∀ o, bill G c p o ≤ 0 → w o = 0) :
    (((tags a₀).map f).sum : ℝ) = ∑ o, w o := by
  let T := univ.filter (fun o => 0 < bill G c p o)
  have ht : (tags a₀).toFinset = T.image (named G c p) := by
    ext x; simp only [List.mem_toFinset,mem_tags,mem_image,T,mem_filter,mem_univ,true_and]
  rw [← List.sum_toFinset _ (tags_nodup _),Rat.cast_sum,ht,
    sum_image (named_injective G c p).injOn]
  simp_rw [he]
  exact sum_subset (subset_univ T) fun o _ h => hz o
    (not_lt.mp fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩))

theorem occupied_eq :
    let _ := ord
    (occupied a₀ s (stamp u) r.val (e₀ e).val : ℝ) = ∑ j, (z₀).traffic j e := by
  let _ := ord
  intro _
  refine Eq.trans ?_ ((z₀).total_room e)
  apply sum_tags G c p _ _ (room_eq G c p hp hist hlog s hP r u e)
  intro o ho
  have he := le_antisymm ((mass_eq G c p hp hist o).symm.le.trans ho)
    (Owners.nn (H:=H₀) l₀ y₀ o)
  simp [Seats.room,he]

theorem arcList_eq :
    ((arcList a₀ r.val).getD (e₀ e).val 0 : ℝ) = arcs p.real r e := by
  have he : arcList a₀ r.val = List.ofFn (p.fwd r) ++ List.ofFn (p.rev r) := by
    simp only [arcList,request,RatPoint.rows,List.getD_ofFn]
  rw [he]
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp),List.getD_ofFn _ i]
    rfl
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn _ i]
    rfl

theorem capacity_eq :
    let _ := ord
    (capacity a₀ s (stamp u) r.val (e₀ e).val : ℝ) = (H₀).windowCapacity r (edges m s) u e := by
  intro _
  unfold Run.windowCapacity
  rw [show (H₀).G = G from rfl,show (H₀).x = p.real from rfl]
  simp only [capacity,oriented_eq,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    faces_eq G c p hp hist,apply_ite Rat.cast,arcList_eq,Rat.cast_zero,leaves]
  split_ifs <;> simp

variable {C : Type} [Fintype C] (k : Finset (Fin m) → Finset (Fin n) → Fin d)

abbrev SheetAt (C : Type) [Fintype C] := let _ := ord; (H₀).Sheet k L C

def arrange (hlog : history (request G c p) = schedule L)
    (q : SheetAt G c p hp hist k C) : let _ := ord; Sheet.Owners q l₀ y₀ :=
  let _ := ord
  fun i => seats G c p hp hist (q.row i) (q.label i) hlog (q.phase i) (q.mem i)

end
end ForestBCR.Poly.OwnerIndex
