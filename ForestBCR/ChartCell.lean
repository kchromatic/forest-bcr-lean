import ForestBCR.ChartMove
/-! # A rational partial step at exactly the crossing coordinate -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Restoration
open Scan (Anchor anchorEnc)
open scoped Classical
noncomputable section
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

def arcFee (b : Request) (j : ℕ) := (b.1.2 ++ b.1.2).getD j 0

def piece (b : Request) (j : ℕ) (u v : ℚ) : Piece :=
  ((v-u)*arcFee b j,nodeAt b j v)

theorem fee_arc (e : Fin m ⊕ Fin m) :
    (arcFee (request G c p) (number G c p e).val : ℝ) = arcCost (realWeights c) e := by
  change (((List.ofFn c ++ List.ofFn c).getD (number G c p e).val 0 : ℚ) : ℝ) = _
  cases e with
  | inl i =>
    rw [number_l,List.getD_append _ _ _ _ (by simp),List.getD_ofFn];rfl
  | inr i =>
    rw [number_r,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getD_ofFn];rfl

theorem interpolate_start (e : Fin m ⊕ Fin m) (s u v : ℝ) :
    mix s (start e u) (start e v) = start e (mix s u v) := by
  cases e <;> simp [mix,start]; ring

theorem enter {u v : ℚ} (he : e ∈ Q) (hg : Good a e z v)
    (ht : (v:ℝ) ∈ z.ticks) (hu : (u:ℝ) = z.lo v)
    (hl : Blend (z.lo v)) (hr : Blend (v:ℝ)) :
    Entry a Q (Subdivision.point hist r e hl) (Subdivision.point hist r e hr)
      (Subdivision.rate hist hm q d e z v) (bill a e z v) (piece (request G c p) (number G c p e).val u v) := by
  intro f hf hy l h s hs hs'
  have hp : (0:ℝ) < s := Rat.cast_pos.mpr hs
  have hb : Blend (s:ℝ) := ⟨hp.le,hs'⟩
  have hh := (z.left ht).2.1
  obtain ⟨h₁,h₂⟩ := mix_in hh.le hb
  have hmid : Blend (mix s (z.lo v) v) := ⟨hl.1.trans h₁,h₂.trans hr.2⟩
  have hstep : f.Step (Subdivision.point hist r e hmid)
      ((mix s (z.lo v) v - z.lo v)*arcCost (realWeights c) e) := by
    constructor
    · rw [hy]; exact point_link hist r e hl hmid h₁
    · rw [hy,point_height,point_height];exact lip hist r e h₁
  refine ⟨f.push hstep,f.follows_push hf hstep (Or.inr
    ⟨e,he,_,_,hl,hmid,h₁,hy,rfl,rfl⟩),?_,?_,?_,?_,?_⟩

  · have hlast : ((readAt i.val l l.length).2.2:ℝ) = start e (z.lo v) := by
      rw [h.cells,(h.samples _ le_rfl).coord]
      change f.last.t = _
      rw [hy];rfl
    unfold shorten piece
    apply h.push hstep
    · simp only [nodeAt,ends_eq]
      refine ⟨rfl,rfl,?_,(Node.edge_node hist (G.left (und e)) (G.right (und e)) r
        (start_mem e hmid)).choose_spec⟩
      simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,hlast,param_eq]
      exact interpolate_start e s _ _
    simp only [Rat.cast_mul,Rat.cast_sub,fee_arc,hu,mix]
    ring
  · rw [Trace.push_last,point_coord,point_coord,point_coord,affine_mix hh.le hb hg.coord]
  · intro h'
    subst s
    rw [Trace.push_last]
    have h' : mix ((1:ℚ):ℝ) (z.lo v) v = v := by simp [mix]
    simp only [Subdivision.point,Sample.interior,h']
  · rw [Trace.push_paid,hy,point_height,point_height,affine_mix hh.le hb hg.height,
      fee_factor hg ht hb hp hl hmid]
    unfold Subdivision.rate Partition.raw Subdivision.height mix
    ring

  · rw [Trace.push_last]
    intro h₁ h₂
    have hcov := ((hg.own.left hh hp hb.2).mp ⟨⟨hl,h₁⟩,⟨hmid,h₂⟩⟩)
    rw [Subdivision.bill,ite_eq_left (show Subdivision.mark hist hm q r e i a.l z v from hcov)]

theorem cell {u v : ℚ} (he : e ∈ Q) (hg : Good a e z v)
    (ht : (v:ℝ) ∈ z.ticks) (hu : (u:ℝ) = z.lo v)
    (hl : Blend (z.lo v)) (hr : Blend (v:ℝ)) (h : Evaluates a g) :
    Along a Q g (Subdivision.point hist r e hl) (Subdivision.point hist r e hr) (bill a e z v)
      [piece (request G c p) (number G c p e).val u v] :=
  move h (Subdivision.bill_nn ht) (Subdivision.rate_nn ht)
    (enter G c p he hg ht hu hl hr)

end
end ForestBCR.Poly.Chart
