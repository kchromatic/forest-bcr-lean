import ForestBCR.FlowTable

/-! # Constructing the oriented pair of simultaneous path packings -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly
open Paired (Weighted Paths ListWitness PathWitness pathAt)
open scoped Classical
noncomputable section

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (rev : Bool)

def series (r : Fin n) (t : Fin (steps (request G c p) d)) : Record :=
  entry (request G c p) rev r.val t.val

theorem series_correct (hp : G.Valid id p.real) (r : Fin n) :
    let a := request G c p
    Result (number G c p) G.src G.dst (port G c p rev r) r
      (now (number G c p) (amounts a r.val)) (due (amounts a r.val)) (series G c p rev r) := by
  let a := request G c p
  let _ := priorityOrder a d
  have he (i) : port G c p rev r i = G.first i ∨ port G c p rev r i = G.second i := by
    unfold port;split <;> simp
  have hh := owner_cuts hp r he
  rw [← scaled_arc G c p r hp,← scaled_owner G c p r] at hh
  refine row_correct (number G c p) (oriented_eq G c p) (sites_eq G c p rev r)
    ?_ ?_ ?_ (scale_pos _ r) hh
  · simp [sites,request,config,encode]
  · simp [amounts,arcList,oriented,request,RatPoint.rows,config,encode,links]
  · simp [amounts,requests,request,config,encode]

def weights (r : Fin n) :=
  assigned (d:=d) (number G c p) (scale (request G c p) r) (series G c p rev r)

theorem weights_valid (hp : G.Valid id p.real) (r : Fin n) :
    let _ := priorityOrder (request G c p) d
    Packing G.src G.dst (arcs p.real r) r (port G c p rev r)
      (increment (share p.real r)) (weights G c p rev r) := by
  dsimp only
  rw [← scaled_arc G c p r hp,← scaled_owner G c p r]
  exact (series_correct G c p rev hp r).packing (scale_pos _ r)

theorem witness (hp : G.Valid id p.real) :
    ListWitness (table (request G c p) rev) (weights G c p rev) := by
  let a := request G c p
  let e := index G c p rev
  let f (z : Fin n × Fin (steps a d)) := (z.1,output (number G c p) (series G c p rev z.1 z.2))
  refine ⟨?_,f ∘ e.symm,?_,?_⟩
  · intro j
    obtain ⟨⟨r,t⟩,rfl⟩ := e.surjective j
    rw [index_eq,line]
    dsimp only
    positivity
  · intro j
    obtain ⟨⟨r,t⟩,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,e,index_eq,line]
    intro ht
    have hu : 0 < (series G c p rev r t).2 := by
      by_contra hn
      have hh := Nat.eq_zero_of_not_pos hn
      unfold series at hh
      simp [hh] at ht
    obtain ⟨i,hi,_⟩ := (series_correct G c p rev hp r).valid t hu
    refine ⟨hi.trans_lt i.isLt,rfl,?_⟩
    rw [show (request G c p).1.2.length = m by simp [request,config]]
    rw [symmMask_eq G c p]; ext u; simp only [directedPath,mem_image,f,output,series]
  · intro i y
    rw [sum_filter,← e.sum_comp,Fintype.sum_prod_type]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,e,index_eq,line,f]
    rw [sum_eq_single y.1]
    · unfold weights assigned
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      rcases y with ⟨r,P⟩
      simp only [Prod.mk.injEq,true_and,series,scale,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,mul_one,
        div_eq_inv_mul]
    · intro r _ hr
      apply sum_eq_zero
      intro t _
      exact ite_eq_right (fun h => hr (congrArg Prod.fst h.2))
    simp

theorem paths (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) :
    PathWitness hp c L (builder (request G c p)) := by
  let _ := priorityOrder (request G c p) d
  exact ⟨⟨port G c p false,port G c p true, port_ends G c p,
    weights G c p false,weights G c p true, weights_valid G c p false hp,weights_valid G c p true hp⟩,
    port_outside G c p hist hlog,witness G c p false hp,witness G c p true hp⟩

end
end ForestBCR.Flow
