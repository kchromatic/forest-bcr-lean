import ForestBCR.ScanKeep

/-! # The recorded arc code is exactly the first-passage choice -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Restoration Segments Subdivision Chart RayIndex Flow Shortcut
open scoped Classical
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ) (p : RatPoint m k n)
    {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)} {x : Fin m → ℝ}
    (hist : G.History x P (realWeights c) L)
    (hw : observe (clock (request G c p)) = phases L)
    {i r : Fin n} {Q : Finset (Fin m ⊕ Fin m)}
    (hr : Routing.Route G.src G.dst r i Q)
    {s t : ℝ} {hs : Blend s} {ht : Blend t} {e : Fin m ⊕ Fin m}
    {y z : Sample G L r} {u v : Anchor} {α β : ℝ} {l : PathData}
local notation "A" => request G c p
local notation "num" => number G c p
local notation "mask" => pack (number G c p) Q


def encodeArc : Option (Fin m ⊕ Fin m) → ℕ
  | none => 0
  | some e => (num e).val + 1

lemma encodeArc_inj : Function.Injective (encodeArc G c p) := by
  intro u v h
  cases u <;> cases v <;> simp [encodeArc,Fin.val_inj] at h ⊢
  exact h

include hw hist in
lemma anchor_progress (i : Fin n) (h : At u y) :
    ((readPoint A r.val i.val u).1 : ℝ) = y.pt.along i := by
  rw [readPoint,Chart.point,h.left,h.right]
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,sep_eq G c p hw,
    level_eq G c p hw,h.coord]
  exact (Subdivision.project hist h.geodesic i).1.symm

include hist in
lemma direction (hy : At u (Sample.arc hist r e hs)) (hz : At v (Sample.arc hist r e ht))
    (hst : s < t) : origin u v = (G.src e).val := by
  simp only [origin,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),hy.coord,hz.coord,hy.left,hy.right]
  cases e <;> simp [Sample.arc,Sample.interior,Subdivision.start,src,hst,not_lt.mpr hst.le,und]

include hr hist in
theorem arc_number (hy : At u (Sample.arc hist r e hs)) (hz : At v (Sample.arc hist r e ht))
    (he : e ∈ Q) (hst : s < t) :
    port A (mask) u v = encodeArc G c p (some e) := by
  rw [port,direction G c hist hy hz hst,encodeArc]
  exact congrArg (· + 1) (ArcOrder.first_eq (idx:=num) (oriented_eq G c p)
    (r:=r) (v:=i) (by rw [picked_pack];exact hr) (by rw [picked_pack];exact he))

include hr hist in
theorem retained (hy : At u y) (hz : At v z) (hl : link G (realWeights c) α y.paint z.paint)
    (hh : y.pt.z - z.pt.z ≤ α) (hf : Trace.follows hist i Q y z α) :
    ∃ b : Crossing G (realWeights c) L r i Q y z α 0, b.cuts = ∅ ∧
      ∀ a, y.pt.along i ≤ a → a < z.pt.along i → encodeArc G c p (b.pick a) = port A (mask) u v := by
  by_cases hi : y.pt.along i < z.pt.along i
  case neg =>
    exact ⟨Crossing.jump hl hh (max_le (sub_nonpos.mpr (not_lt.mp hi)) le_rfl),
      rfl,fun _ h h' => (hi (h.trans_lt h')).elim⟩
  rcases hf with h|⟨e,he,s,t,hs,ht,hst,rfl,rfl,rfl⟩
  · exact (hi.ne h.1).elim
  obtain ⟨b,hb,hb'⟩ := Crossing.forward_step hist (hs:=hs) (ht:=ht) hl hh he hst hi
  refine ⟨b,hb,fun a _ _ => ?_⟩
  rw [hb']
  exact (arc_number G c p hist hr (hs:=hs) (ht:=ht) hy hz he (lt_of_le_of_ne hst (by
    rintro rfl; exact (lt_irrefl _ hi)))).symm

end ForestBCR.Poly.Scan
end
