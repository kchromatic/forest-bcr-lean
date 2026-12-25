import ForestBCR.FlowWitness
import ForestBCR.Records

/-! # Exact computation of the large-record classes and supplemental amounts -/
namespace ForestBCR.Flow.Supplement
open Finset Routing Network ForestBCR.Poly Params Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def isLarge (a : Request) (i r : ℕ) :=
  decide (7/5 * previous a i r < service a i r)

def prevCount (a : Request) (i r : ℕ) :=
  (List.range a.1.1.2.length).countP fun j => earlier a j i && isLarge a j r

def residue (a : Request) (i r : ℕ) := prevCount a i r % g

def amount (a : Request) (l r i : ℕ) :=
  if isLarge a i r && decide (residue a i r = l) then
    service a i r - previous a i r / (7/5)^(g-1)
  else 0

def need (a : Request) (l r : ℕ) := (List.range a.1.1.2.length).map (amount a l r)

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {l r i : X → ℕ}

theorem isLarge_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => isLarge (a z) (i z) (r z)) input encBool :=
  rat_lt' (rat_mul' (const (7/5)) (previous_time ha hi hr)) (service_time ha hi hr)

theorem prevCount_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => prevCount (a z) (i z) (r z)) input encUnary := by
  let p := fst input encUnary
  let j := snd input encUnary
  have b := bool_and.comp ((earlier_time (ha.comp p) j (hi.comp p)).prod
    (isLarge_time (ha.comp p) j (hr.comp p)))
  exact countPWithInput (test:=fun z j => earlier (a z) j (i z) && isLarge (a z) j (r z))
    (range.comp (length_list' ha.fst'.fst'.snd')) b

theorem residue_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => residue (a z) (i z) (r z)) input encNat :=
  binary_mod' (unary_to_binary.comp (prevCount_time ha hi hr)) (const g)

theorem amount_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => amount (a z) (l z) (r z) (i z)) input encRat := by
  have t := (residue_time ha hi hr).decide_eq' (unary_to_binary.comp hl)
  have b := bool_and.comp ((isLarge_time ha hi hr).prod t)
  exact b.ite (rat_sub' (service_time ha hi hr)
    (rat_div' (previous_time ha hi hr) (const ((7/5)^(g-1))))) (const 0)

theorem need_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => need (a z) (l z) (r z)) input costsEnc := by
  let p := fst input encUnary
  exact listTabulate (length_list' ha.fst'.fst'.snd')
    (amount_time (ha.comp p) (hl.comp p) (hr.comp p) (snd _ _))
end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (r : Fin n) (i : Fin d) (l : Fin g)

theorem isLarge_eq :
    let _ := priorityOrder (request G c p) d
    isLarge (request G c p) i.val r.val = true ↔ largeRecord (share p.real r) i := by
  let _ := priorityOrder (request G c p) d
  rw [isLarge,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_mul,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_ofNat,previous_eq,service_eq]
  rfl

theorem prevCount_eq :
    let _ := priorityOrder (request G c p) d
    prevCount (request G c p) i.val r.val = (ForestBCR.Record.prev (share p.real r) i).card := by
  let a := request G c p
  let _ := priorityOrder a d
  have hh (L : List ℕ) (f : ℕ → Bool) : L.countP f =
      (L.map fun j => if f j then 1 else 0).sum := by
    induction L with
    | nil => simp
    | cons j L ih => rw [List.countP_cons,ih,List.map_cons,List.sum_cons,add_comm]
  have hl : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [prevCount,hl,hh,List.map_range_eq_ofFn,List.sum_ofFn]
  simp only [ForestBCR.Record.prev,card_filter]
  exact sum_congr rfl fun j _ => by
    simp only [Bool.and_eq_true,earlier_eq,isLarge_eq]

theorem residue_eq :
    let _ := priorityOrder (request G c p) d
    residue (request G c p) i.val r.val =
      (ForestBCR.Record.colour (share p.real r) i).val := by
  rw [residue,prevCount_eq]
  rfl

theorem amount_eq :
    let _ := priorityOrder (request G c p) d
    (amount (request G c p) l.val r.val i.val : ℝ) = ForestBCR.Record.extra p.real r l i := by
  let _ := priorityOrder (request G c p) d
  simp only [amount,Bool.and_eq_true,decide_eq_true_eq,isLarge_eq,residue_eq,← Fin.ext_iff,
    apply_ite Rat.cast,Rat.cast_zero,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    previous_eq,service_eq,ForestBCR.Record.extra,ForestBCR.Record.low]
  split
  · rfl
  · exact (sub_self _).symm

theorem amount_nn (hp : G.Valid id p.real) : 0 ≤ amount (request G c p) l.val r.val i.val := by
  let _ := priorityOrder (request G c p) d
  rw [← Rat.cast_nonneg (K:=ℝ),amount_eq]
  exact sub_nonneg.mpr (ForestBCR.Record.low_bounds (p:=share p.real r) (fun j => hp.p j r) l i).2

theorem extra_cuts {V D E : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {s : D → V} {p : Point E D V} (hp : G.Valid id p) (r : V) (l : Fin g)
    (hs : ∀ i, s i = G.first i ∨ s i = G.second i) :
    Simultaneous G.src G.dst (arcs p r) r s (ForestBCR.Record.extra p r l) := by
  intro U hr
  rw [← sum_filter]
  have h0 : 0 ≤ Pruning.outgoing G.src G.dst (arcs p r) U :=
    sum_nonneg fun e _ => mul_nonneg (by unfold Pruning.leaves; split <;> simp) (hp.arc_nn r e)
  rw [arcs_out] at h0 ⊢
  nth_rw 1 [← sub_zero (G.outgoing _ _ U)]
  have hn : ∀ i, 0 ≤ share p r i := fun i => hp.p i r
  refine (ForestBCR.Record.intervals hn l).bound _ h0
    (fun i _ => (ForestBCR.Record.low_bounds hn l i).1) ?_
    (fun i _ => (ForestBCR.Record.low_bounds hn l i).2)
  intro j hj
  have hh := (mem_filter.mp hj).2
  apply hp.cut r j U hr
  rcases hs j with he|he
  · exact Or.inl (he ▸ hh)
  · exact Or.inr (he ▸ hh)

end Correct
end ForestBCR.Flow.Supplement
