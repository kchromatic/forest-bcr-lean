import ForestBCR.ChartSorted
import ForestBCR.PolyArcProof
/-! # The entire rational subdivision of one directed edge -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Restoration
open Scan (Anchor anchorEnc)
open scoped Classical
open Subdivision (Partition Good bill rate point_link point_height point_coord affine_mix
  mix_in fee_factor lip start start_mem)
open Flow (number number_l number_r)
variable {n m k : ℕ} {J : Type} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
  (p : RatPoint m k n) {L : List (Phase (Fin n) (Fin m))}
  {x : Fin m → ℝ} {i r : Fin n} {P : Finset (Fin m)}
  {hist : G.History x P (realWeights c) L} {M : ℝ} {hm : 0 ≤ M}
  {d : Trace.Earlier G L r i J M} {q : Rule}
  {a : Trace.Test hist hm d q} {Q : Finset (Fin m ⊕ Fin m)}
  {e : Fin m ⊕ Fin m} {z : Partition} {g : PathData → ℚ}

def body (b : Request) (j : ℕ) (l : Costs) :=
  (ticks l).map fun t => piece b j (back l t) t

def edge (b : Request) (r N j : ℕ) : PathData :=
  let v := ((Flow.oriented b).getD j (0,0)).2
  (0,nodeAt b j 0) :: (body b j (marks b j r N) ++ [(0,home v)])

def uncropped (b : Request) (r N : ℕ) (path : List ℕ) :=
  path.flatMap (edge b r N)

section Time
open Turing.MultiTapeTM ComputableInPolyTime
variable {I : Type} {input : I ↪ List Bool} {b : I → Request} {t u : I → ℚ} {l : I → Costs}
    {r j N : I → ℕ} {path : I → List ℕ}

theorem nodeAt_time (hb : ComputableInPolyTime b input requestEnc)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => nodeAt (b z) (j z) (t z)) input anchorEnc := by
  have v := ends_time hb hj
  exact v.fst'.prod (v.snd'.prod (param_time hb hj ht))

theorem piece_time (hb : ComputableInPolyTime b input requestEnc)
    (hj : ComputableInPolyTime j input encUnary) (hu : ComputableInPolyTime u input encRat)
    (ht : ComputableInPolyTime t input encRat) :
    ComputableInPolyTime (fun z => piece (b z) (j z) (u z) (t z)) input pieceEnc := by
  have a := hb.fst'.snd'
  have w := listGetDWithInput (listAppend' a a) hj 0
  exact (rat_mul' (rat_sub' ht hu) w).prod (nodeAt_time hb hj ht)

theorem body_time (hb : ComputableInPolyTime b input requestEnc)
    (hj : ComputableInPolyTime j input encUnary) (hl : ComputableInPolyTime l input costsEnc) :
    ComputableInPolyTime (fun z => body (b z) (j z) (l z)) input pathEnc := by
  let p := fst input encRat
  let t := snd input encRat
  exact mapWithInput (f:=fun z q => piece (b z) (j z) (back (l z) q) q) (ticks_time.comp hl)
    (piece_time (hb.comp p) (hj.comp p) (back_time (hl.comp p) t) t)

theorem edge_time (hb : ComputableInPolyTime b input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hN : ComputableInPolyTime N input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => edge (b z) (r z) (N z) (j z)) input pathEnc := by
  have v := (listGetDWithInput (Flow.oriented_time hb) hj (0,0)).snd'
  have u := body_time hb hj (marks_time hb hj hr hN)
  exact ((const 0).prod (nodeAt_time hb hj (const 0))).cons'
    (listAppend' u (((const 0).prod (v.prod (v.prod (const 0)))).cons' (const [])))

theorem uncropped_time (hb : ComputableInPolyTime b input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hN : ComputableInPolyTime N input encUnary)
    (hp : ComputableInPolyTime path input (encList encUnary)) :
    ComputableInPolyTime (fun z => uncropped (b z) (r z) (N z) (path z)) input pathEnc := by
  let p := fst input encUnary
  exact flatMapWithInput (f:=fun z => edge (b z) (r z) (N z)) hp
    (edge_time (hb.comp p) (hr.comp p) (hN.comp p) (snd _ _))
end Time


noncomputable section

theorem through_body {l : Costs} (he : e ∈ Q) (hg : ∀ t ∈ z.ticks, Good a e z t)
    (h : Evaluates a g) (hm : subsetR l = z.cuts) (h₀ : Blend 0) (h₁ : Blend 1) :
    Along a Q g (Subdivision.point hist r e h₀) (Subdivision.point hist r e h₁)
      (Subdivision.charge a e z) (body (request G c p) (number G c p e).val l) := by
  let f := fun t => piece (request G c p) (number G c p e).val (back l t) t
  let A (_s t u : ℝ) := ∀ ht : Blend t, Along a Q g (Subdivision.point hist r e h₀)
    (Subdivision.point hist r e ht) u ((thru l t).map f)
  have hc : A 0 1 (Subdivision.charge a e z) := by
    apply z.chain (f:=Subdivision.bill a e z) A
    · intro h
      rw [thru_zero,List.map_nil]
      exact stay .. 
    intro t ht b h' ht'
    obtain ⟨v,rfl,hv⟩ := extend hm ht
    rw [hv,List.map_append,List.map_singleton]
    have hl := z.valid _ (z.left ht).1
    exact (h' hl).append (cell G c p he (hg v ht) ht (back_eq hm v) hl ht' h)
  have hh := hc h₁
  rw [thru_one hm] at hh
  exact hh

theorem through_edge {N : ℕ} (he : e ∈ Q) (h : Evaluates a g)
    (hg : ∀ t ∈ (partition G c p r N e).ticks, Good a e (partition G c p r N e) t) :
    Along a Q g (Sample.vertex hist r (G.src e)) (Sample.vertex hist r (G.dst e))
      (Subdivision.charge a e (partition G c p r N e))
      (edge (request G c p) r.val N (number G c p e).val) := by
  have h₀ : Blend 0 := ⟨le_rfl,zero_le_one⟩
  have h₁ : Blend 1 := ⟨zero_le_one,le_rfl⟩
  have hh := through_body G c p he hg h (marks_eq G c p r N e) h₀ h₁
  have ha := Subdivision.point_ends hist r e 0 h₀ (Or.inl rfl) i
  have hb := Subdivision.point_ends hist r e 1 h₁ (Or.inr rfl) i
  simp only [one_ne_zero,↓reduceIte] at ha hb
  have hx : At (nodeAt (request G c p) (number G c p e).val 0) (Subdivision.point hist r e h₀) := by
    simpa only [Rat.cast_zero] using node_at G c p hist r e 0 (by simpa using h₀)
  have hw := (junction (Q:=Q) h hx ha.1.symm ha.2.1.symm ha.2.2.symm).append
    (hh.append (junction h (home_at hist r (G.dst e)) hb.1 hb.2.1 hb.2.2))
  simpa only [edge,Flow.oriented_eq,zero_add,add_zero,List.singleton_append] using hw

end
end ForestBCR.Poly.Chart
