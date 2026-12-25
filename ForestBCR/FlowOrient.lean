import ForestBCR.FlowWeights
/-! # The orientation of each pair and both directions of each edge -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def touch (a : Request) (r i : ℕ) :=
  (history a).any fun t => !(met a i t.1) && same a t.1 r (endpoint a i).1

def site (a : Request) (rev : Bool) (r i : ℕ) :=
  if decide (touch a r i = rev) then (endpoint a i).1 else (endpoint a i).2

def sites (a : Request) (rev : Bool) (r : ℕ) :=
  (List.range a.1.1.2.length).map (site a rev r)

def oriented (a : Request) : Links :=
  a.1.1.1.2 ++ a.1.1.1.2.map Prod.swap

def symmMask (m : ℕ) (p : Mask) :=
  (List.range m).map fun i => p.getD i false || p.getD (m+i) false

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {r i : X → ℕ}
    {m : X → ℕ} {p : X → Mask}

theorem touch_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => touch (a x) (r x) (i x)) input encBool := by
  let z := fst input slotEnc
  let y := (snd input slotEnc).fst'
  have u := met_time (ha.comp z) (hi.comp z) y
  have v := same_time (ha.comp z) y (hr.comp z) ((endpoint_time ha hi).fst'.comp z)
  exact anyWithInput (test:=fun x (t : Slot) => !(met (a x) (i x) t.1) &&
    same (a x) t.1 (r x) (endpoint (a x) (i x)).1)
    (history_time.comp ha) (bool_and.comp ((bool_not.comp u).prod v))

theorem sites_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun x => sites (a x) rev (r x)) input (encList encUnary) := by
  let z := fst input encUnary
  let i := snd input encUnary
  have u := touch_time (ha.comp z) (hr.comp z) i
  have v := endpoint_time (ha.comp z) i
  exact listTabulate (g:=fun x => site (a x) rev (r x)) (length_list' ha.fst'.fst'.snd')
    ((u.decide_eq' (const rev)).ite v.fst' v.snd')

theorem oriented_time (ha : ComputableInPolyTime a input requestEnc) :
    ComputableInPolyTime (fun x => oriented (a x)) input linksEnc := by
  let v := id' (encIn:=linkEnc)
  have f : ComputableInPolyTime Prod.swap linkEnc linkEnc := v.snd'.prod v.fst'
  exact listAppend' ha.fst'.fst'.fst'.snd' ((map f).comp ha.fst'.fst'.fst'.snd')

theorem symmMask_time (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input maskEnc) :
    ComputableInPolyTime (fun x => symmMask (m x) (p x)) input maskEnc := by
  let z := fst input encUnary
  let i := snd input encUnary
  exact listTabulate hm (bool_or.comp ((listGetDWithInput (hp.comp z) i false).prod
    (listGetDWithInput (hp.comp z) (unary_add' (hm.comp z) i) false)))

end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}

def port (rev : Bool) (r : Fin n) (i : Fin d) : Fin n :=
  if touch (request G c p) r.val i.val = rev then G.first i else G.second i

theorem port_ends (r i) : Ends G i (port G c p false r i) (port G c p true r i) := by
  cases h : touch (request G c p) r.val i.val <;> simp [port,h,Ends]

theorem sites_eq (rev : Bool) (r : Fin n) (i : Fin d) :
    (sites (request G c p) rev r.val).getD i.val 0 = (port G c p rev r i).val := by
  have h : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [sites,h,List.map_range_eq_ofFn,List.getD_ofFn _ i,site,endpoint_eq,port]
  simp only [decide_eq_true_eq];split <;> rfl

theorem port_outside (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) (t) (ht : t ∈ L) (r : Fin n) (i : Fin d)
    (hi : i ∈ G.separated t.prior) : port G c p false r i ∉ G.part t.prior r := by
  have he : touch (request G c p) r.val i.val = true ↔
      ∃ b ∈ L, i ∈ G.separated b.prior ∧ G.part b.prior r = G.part b.prior (G.first i) := by
    simp only [touch,hlog,schedule,List.any_eq_true,List.mem_map,endpoint_eq,
      Bool.and_eq_true]
    simp [same_eq,edges_mask]
    simp only [← Bool.not_eq_true,met_eq,edges_mask,not_not]
  unfold port
  split
  next h =>
    intro hmem
    have := he.mpr ⟨t,ht,hi,(part_eq hmem).symm⟩
    exact Bool.false_ne_true (h.symm.trans this)
  next h =>
    obtain ⟨b,hb,hb',hv⟩ := he.mp (by simpa using h)
    have hmem : G.first i ∈ G.part b.prior r := hv.symm ▸ G.self_part _ _
    intro hs
    simp only [separated,mem_filter,mem_univ,true_and] at hb' hi
    rcases hist.chain ht hb with h'|h'
    · exact hb' (hv.symm.trans (part_eq (part_grow h' _ hs)).symm)
    exact hi ((part_eq (part_grow h' _ hmem)).trans (part_eq hs).symm)

theorem oriented_len : (oriented (request G c p)).length = m+m := by
  simp [oriented,request,config,encode,links]

def number : Fin m ⊕ Fin m ≃ Fin (oriented (request G c p)).length :=
  finSumFinEquiv.trans (finCongr (oriented_len G c p).symm)

theorem number_l (i : Fin m) : (number G c p (.inl i)).val = i.val := by simp [number]
theorem number_r (i : Fin m) : (number G c p (.inr i)).val = m+i.val := by simp [number, Nat.add_comm]

theorem oriented_eq (e) : (oriented (request G c p)).getD (number G c p e).val (0,0) =
    ((G.src e).val,(G.dst e).val) := by
  cases e with
  | inl i =>
    rw [number_l]
    change (links G ++ _).getD _ _ = _
    rw [List.getD_append _ _ _ _ (by simp [links]),links,List.getD_ofFn _ i]
    rfl
  | inr i =>
    rw [number_r]
    change (links G ++ (links G).map Prod.swap).getD _ _ = _
    rw [List.getD_append_right _ _ _ _ (by simp [links]),links,List.length_ofFn,
      Nat.add_sub_cancel_left,List.map_ofFn,List.getD_ofFn _ i]
    rfl

theorem symmMask_eq (u : Mask) :
    edges m (symmMask m u) = (picked (number G c p) u).image und := by
  ext i
  simp only [edges,symmMask,List.map_range_eq_ofFn,mem_filter,mem_univ,true_and,
    List.getD_ofFn,Bool.or_eq_true,mem_image,picked]
  constructor
  · rintro (h|h)
    · exact ⟨.inl i,by rw [number_l];exact h,rfl⟩
    · exact ⟨.inr i,by rw [number_r];exact h,rfl⟩
  rintro ⟨j,h,rfl⟩
  cases j with
  | inl j => rw [number_l] at h;exact .inl h
  | inr j => rw [number_r] at h;exact .inr h

end Correct
end ForestBCR.Flow
