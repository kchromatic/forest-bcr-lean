import ForestBCR.ScanCrossKeys

/-! # The queue order agrees with traversal time on the trace. -/
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Chart RayIndex
open scoped Classical
noncomputable section
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {C : Type} [Fintype C] {q : H.Sheet k L C} {μ : q.Mosaic u.grid}
  {w : List Atlas.Row} {f : C → Atlas.Row}
  (h : Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ w f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "keyT" => tagOf G c p u

local notation "cc" => contactCode G c p f
local notation "K" => Traffic.Index C (Fin m)
include hw hg hr hf
omit [Fintype J] in
theorem code_lo (t : T) (i : K) :
    ((cc (keyT t) i).1 : ℝ) = μ.lo i.1 (u.loc t) :=
  Atlas.lo_eq G c p hg hr hw hf i.1 (u.loc t)

omit [Fintype J] in
theorem code_paint (t : T) (i : K) :
    paints (position A (keyT t) (cc (keyT t) i)) (u.atPoint μ i t) := by
  let l := Atlas.lo A (f i.1) (stamp (u.loc t))
  have hl : (l:ℝ) = μ.lo i.1 (u.loc t) := Atlas.lo_eq G c p hg hr hw hf i.1 (u.loc t)
  rw [Traffic.atPoint,← hl]
  exact Logged.paints_at (u:=u) hw hg hr t i.2 l

include hist hs hk in
omit [Fintype J] in
theorem code_inj (t : T) : Set.InjOn (cc (keyT t)) ↑(u.childList μ t) := by
  intro i hi j hj he
  have he₁ := congrArg (fun z : Mark => (z.1:ℝ)) he
  have he₂ := congrArg Prod.snd he
  refine Prod.ext ?_ (Option.some.inj (encodeArc_inj G c p he₂))
  change ((cc (keyT t) i).1:ℝ) = ((cc (keyT t) j).1:ℝ) at he₁
  rw [code_lo hw hg hr hf,code_lo hw hg hr hf] at he₁
  by_contra hn
  rcases μ.apart hist hs hk hn (u.position hist μ i hi).1.1
      (u.position hist μ j hj).1.1 with h₁|h₁
  · exact ((μ.strict _ _).trans_le h₁).ne he₁
  exact ((μ.strict _ _).trans_le h₁).ne he₁.symm

include hist hs hk in
omit [Fintype J] in
theorem code_time (t : T) {i j : K} (hi : i ∈ u.childList μ t) (hj : j ∈ u.childList μ t)
    (he : (cc (keyT t) i).1 ≤ (cc (keyT t) j).1) : u.atLo μ i t ≤ u.atLo μ j t := by
  have h₁ : ((cc (keyT t) i).1:ℝ) ≤ ((cc (keyT t) j).1:ℝ) := Rat.cast_le.mpr he
  rw [code_lo hw hg hr hf,code_lo hw hg hr hf] at h₁
  have hi' := u.position hist μ i hi
  have hj' := u.position hist μ j hj
  have h₂ : μ.mid i.1 (u.loc t) ≤ μ.mid j.1 (u.loc t) := by
    by_cases hn : i.1 = j.1
    · rw [hn]
    rcases μ.apart hist hs hk hn hi'.1.1 hj'.1.1 with h'|h'
    · exact (μ.interior _ _).2.le.trans (h'.trans (μ.interior _ _).1.le)
    exact ((μ.strict _ _).not_ge (h'.trans h₁)).elim
  exact sub_nonneg.mp ((u.links μ hi' hj' h₂ h₁).nn hist.cost_nonneg)

end
end ForestBCR.Poly.Scan

