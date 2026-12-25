import ForestBCR.ScanRetain

/-! # The recorded list selects precisely the first passage of each coordinate -/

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


def levels (u : Log) : Finset ℝ := (u.map fun v => (v.1 : ℝ)).toFinset

structure Reports (u : Log) (b : Crossing G (realWeights c) L r i Q y z α β) : Prop where
  cuts : b.cuts = levels u
  port : ∀ a : ℚ, y.pt.along i ≤ a → select u a = encodeArc G c p (b.pick a)

variable {u₀ : Log} {a₀ : ℚ} {w : Sample G L r} {α' β' : ℝ} {e₀ : ℕ}

theorem extend_report (b : Crossing G (realWeights c) L r i Q y z α β)
    (b' : Crossing G (realWeights c) L r i Q z w α' β')
    (hc : ∀ e, 0 ≤ realWeights c e)
    (h : Reports G c p u₀ b')
    (hb : b.cuts = ∅)
    (he : ∀ a, y.pt.along i ≤ a → a < z.pt.along i → encodeArc G c p (b.pick a) = e₀)
    (ha : (a₀ : ℝ) = z.pt.along i) :
    Reports G c p ((a₀,e₀)::u₀) (b.join b' hc) := by
  constructor
  · simp [Crossing.join,hb,h.cuts,levels,ha]
  intro a hy
  by_cases hx : (a:ℝ) < z.pt.along i
  · have h₀ : a < a₀ := Rat.cast_lt (K:=ℝ) |>.mp (by rwa [ha])
    simp [Crossing.join,hx,he _ hy hx,select,h₀]
  have hx' := not_lt.mp hx
  have h₀ : ¬ a < a₀ := by rwa [← Rat.cast_lt (K:=ℝ),ha]
  simp [Crossing.join,hx,select,h₀]
  exact h.port _ hx'

variable {J : Type} [LinearOrder J] {I : Finset J} {M : ℝ}
    {B : ℕ} (hm : 0 ≤ M) (d : Trace.Earlier G L r i J M) (q : Rule)
    (f : Trace G (realWeights c) L r i) {rk : J ≃ Fin B}
    {g : Input} {es : List (Action J)} {j : ℕ}

local notation "φ" => Trace.profile f hist hm d
local notation "δ" => Prefix.data (Trace.profile f hist hm d) q

include hist hr hw
theorem reports_scan (hf : f.followsPath hist Q) (hq : Trace.bounded q)
    (hv : Matches l f) (hg : Describes rk g (δ))
    (h : (δ).Legal j I es) (hj : j ≤ f.n) :
    ∃ b : Crossing G (realWeights c) L r i Q (f.p j) f.last
      (es.map ((φ).geom q).cost).sum (es.map ((φ).geom q).lost).sum,
      Reports G c p (report A r.val i.val (mask) l g (es.map (encode rk))) b := by
  let R := (φ).geom q
  have hp := f.physical hist hm d q hq
  have hh t ht := anchor_progress G c p hist hw i (hv.samples t ht)
  induction h with
  | finish ht =>
    rw [le_antisymm hj ht,List.map_nil,List.sum_nil,List.map_nil,List.sum_nil]
    exact ⟨Crossing.jump (link.same _) (by simp [Trace.last]) (by simp [Trace.last]),
      by simp [Crossing.jump,report,levels],fun _ _ => rfl⟩
  | @keep j I es ht _ _ ih =>
    obtain ⟨b,hb⟩ := ih ht
    obtain ⟨e,he,h'⟩ := retained G c p hist hr (hv.samples j hj) (hv.samples _ ht)
      (f.steps _ ht) (f.lip _ ht) (hf _ ht)
    exact ⟨e.join b hist.cost_nonneg,extend_report G c p e b hist.cost_nonneg hb he h' (hh _ ht)⟩
  | @jump j I es k _ hk _ ih =>
    have hu := (δ).later k _ hk
    obtain ⟨b,hb⟩ := ih hu.2
    have hr' := hp.2 k j hk
    let u : Crossing G (realWeights c) L r i Q (f.p j) (f.p ((δ).last k))
        (R.cost (.jump k j)) (R.lost (.jump k j)) :=
      Crossing.jump (link.trans hist.cost_nonneg hr'.1 hr'.2) (f.jump_lip hist hm d k j _) le_rfl
    simp only [report,List.map_cons,List.flatMap_cons,encode,record,decide_eq_true_eq,
      Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,ite_true,Nat.add_sub_cancel,hg.land_eq hk,
      List.singleton_append]
    exact ⟨u.join b hist.cost_nonneg,extend_report G c p u b hist.cost_nonneg hb rfl
      (fun _ _ _ => rfl) (hh _ hu.2)⟩
  | reject _ _ _ ih =>
    rw [List.map_cons,List.sum_cons,Shortcut.Data.Geometry.cost,zero_add,
      List.map_cons,List.sum_cons,Shortcut.Data.Geometry.lost,zero_add]
    simpa only [List.map_cons,report,List.flatMap_cons,encode,record,decide_eq_true_eq,
      Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Bool.false_eq_true,List.nil_append]
      using ih hj
    simp

end ForestBCR.Poly.Scan
end

