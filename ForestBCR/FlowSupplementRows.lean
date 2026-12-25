import ForestBCR.FlowColour

/-!
For each residue, the row solver receives exactly the original arc
capacities and the demands from the shortened large-record intervals.
A common denominator is computed separately for each pair of row and
residue. Selection of the demand endpoints is shared with the main lists.
-/
namespace ForestBCR.Flow.Supplement
open Finset Routing Network ForestBCR.Poly Params Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def unit (a : Request) (l r : ℕ) := denom (arcList a r ++ need a l r)

def amounts (a : Request) (l r : ℕ) : Pair :=
  ((arcList a r).map (integral (unit a l r)),(need a l r).map (integral (unit a l r)))

def entry (a : Request) (rev : Bool) (l r k : ℕ) :=
  row (args a rev r) (amounts a l r) k

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {l r k : X → ℕ}

theorem unit_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => unit (a z) (l z) (r z)) input encNat :=
  denom_time.comp (listAppend' (arcList_time ha hr) (need_time ha hl hr))

theorem entry_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun z => entry (a z) rev (l z) (r z) (k z)) input recordEnc := by
  have u := unit_time ha hl hr
  have w := multiply_time (arcList_time ha hr) u
  have d := multiply_time (need_time ha hl hr) u
  exact row_time ((ha.fst'.fst'.fst'.fst'.prod hr).prod
    ((oriented_time ha).prod (sites_time ha rev hr))) (w.prod d) hk
end Time

noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (l : Fin g) (r : Fin n) (rev : Bool)

def scale (a : Request) (l : Fin g) (r : Fin n) : ℝ := 1 / unit a l.val r.val

theorem scale_pos (a : Request) (l : Fin g) (r : Fin n) : 0 < scale a l r :=
  one_div_pos.mpr (Nat.cast_pos.mpr (denom_pos _))

theorem scaled_arc (hp : G.Valid id p.real) :
    (fun e => scale (request G c p) l r *
      now (number G c p) (amounts (request G c p) l.val r.val) e) = arcs p.real r := by
  let a := request G c p
  have he : arcList a r.val = List.ofFn (p.fwd r) ++ List.ofFn (p.rev r) := by
    simp only [arcList,a,request,RatPoint.rows,List.getD_ofFn]
  funext e
  change scale a l r * ((List.getD ((arcList a r.val).map (integral (unit a l.val r.val)))
    (number G c p e).val 0:ℕ):ℝ) = _
  rw [he,List.map_append,List.map_ofFn,List.map_ofFn]
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp),List.getD_ofFn _ i]
    apply integral_eq (c:=arcList a r.val ++ need a l.val r.val) _
      (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.fwd r i))
    rw [he];exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn _ i]
    apply integral_eq (c:=arcList a r.val ++ need a l.val r.val) _
      (Rat.cast_nonneg (K:=ℝ) |>.mp (hp.rev r i))
    rw [he];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem scaled_extra (hp : G.Valid id p.real) :
    let _ := priorityOrder (request G c p) d
    (fun i : Fin d => scale (request G c p) l r * due (amounts (request G c p) l.val r.val) i) =
      ForestBCR.Record.extra p.real r l := by
  let a := request G c p
  let _ := priorityOrder a d
  let f (i : Fin d) := amount a l.val r.val i.val
  have he : need a l.val r.val = List.ofFn f := by
    have hlen : a.1.1.2.length = d := by simp [a,request,config,encode]
    rw [need,hlen,List.map_range_eq_ofFn]
  funext i
  have hv : (f i:ℝ) = ForestBCR.Record.extra p.real r l i := amount_eq G c p r i l
  change scale a l r * ((List.getD ((need a l.val r.val).map (integral (unit a l.val r.val)))
    i.val 0:ℕ):ℝ) = _
  rw [he,List.map_ofFn,List.getD_ofFn,← hv]
  exact integral_eq (c:=arcList a r.val ++ need a l.val r.val)
    (List.mem_append_right _ (he.symm ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)) (amount_nn G c p r i l hp)

def series (t : Fin (steps (request G c p) d)) : Flow.Record :=
  entry (request G c p) rev l.val r.val t.val

theorem series_correct (hp : G.Valid id p.real) :
    let a := request G c p
    Result (number G c p) G.src G.dst (port G c p rev r) r
      (now (number G c p) (amounts a l.val r.val)) (due (amounts a l.val r.val))
      (series G c p l r rev) := by
  let a := request G c p
  let _ := priorityOrder a d
  have he (i) : port G c p rev r i = G.first i ∨ port G c p rev r i = G.second i := by
    unfold port;split <;> simp
  have hh := extra_cuts hp r l he
  rw [← scaled_arc G c p l r hp,← scaled_extra G c p l r hp] at hh
  refine row_correct (number G c p) (oriented_eq G c p) (sites_eq G c p rev r)
    ?_ ?_ ?_ (scale_pos _ l r) hh
  · simp [sites,request,config,encode]
  · simp [amounts,arcList,oriented,request,RatPoint.rows,config,encode,links]
  · simp [amounts,need,request,config,encode]

def weights (rev : Bool) (r : Fin n) :=
  assigned (d:=d) (number G c p) (scale (request G c p) l r) (series G c p l r rev)

theorem weights_valid (hp : G.Valid id p.real) :
    let _ := priorityOrder (request G c p) d
    Packing G.src G.dst (arcs p.real r) r (port G c p rev r)
      (ForestBCR.Record.extra p.real r l) (weights G c p l rev r) := by
  dsimp only
  rw [← scaled_arc G c p l r hp,← scaled_extra G c p l r hp]
  exact (series_correct G c p l r rev hp).packing (scale_pos _ l r)

def pairs (hp : G.Valid id p.real) :
    let _ := priorityOrder (request G c p) d
    ForestBCR.Record.Pairs G id p.real r (ForestBCR.Record.extra p.real r l) :=
  ⟨port G c p false r,port G c p true r,port_ends G c p r,
    weights G c p l false r,weights G c p l true r,
    weights_valid G c p l r false hp,weights_valid G c p l r true hp⟩
end
end ForestBCR.Flow.Supplement
