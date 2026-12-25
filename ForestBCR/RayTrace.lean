import ForestBCR.Trace
import ForestBCR.Main

/-! # The physical scan relative to exactly the earlier surviving rays -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Restoration Params Segments
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {u : D × Bool} {r : R}

/-- The list may use any index set. Only indices of strictly earlier rays
in the fixed order should be placed in active. -/
structure Previous (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (S : Finset (D × Bool)) (u : D × Bool) (J : Type) where
  active : Finset J
  label : J → D × Bool
  survives : u ∈ S
  positive : 0 < H.rayTime k L r u
  distinct : Set.InjOn label ↑active
  good : ∀ j ∈ active, label j ∈ S ∧ label j ≠ u
  smaller : ∀ j ∈ active, 0 < H.rayTime k L r (label j) ∧ H.rayTime k L r (label j) ≤ H.rayTime k L r u

namespace Previous
variable (d : H.Previous k L r S u J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
def cap (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) :=
  1 + 2 * peak (H.rayTime k L r) univ

theorem cap_pos : 0 ≤ cap H k L r :=
  add_nonneg zero_le_one (mul_nonneg (by norm_num) (peak_nonneg ..))

def prior : Trace.Earlier H.G L (H.root r) (H.loc u) J (cap H k L r) where
  active := d.active
  loc j := H.loc (d.label j)
  dur j := H.rayTime k L r (d.label j)
  pos j hj := (d.smaller j hj).1
  early j hj := ray_meet hist hs ho hk (d.good j hj).2 (d.smaller j hj).2
  high j _ := by
    have hh := le_peak (p:=H.rayTime k L r) (mem_univ (d.label j))
    unfold cap
    linarith

variable [LinearOrder J]
def scan (f : Trace H.G c L (H.root r) (H.loc u)) : Prefix J :=
  f.profile hist cap_pos (d.prior hist hs ho hk)

theorem packed (hp : H.Packed k L c S) (f : Trace H.G c L (H.root r) (H.loc u))
    (q : Rule) (hq : Trace.bounded q) :
    (d.scan hist hs ho hk f).Packed q d.active := by
  apply hp.shortcut hist.cost_nonneg _ _ (fun t => (f.p t).paint) d.label u d.survives
    f.start d.distinct d.good d.positive.le (ray_time_le hist k r u)
  · intro j hj
    change Trace.time (d.prior hist hs ho hk) j ≤ _ ∧ _
    have he : Trace.time (d.prior hist hs ho hk) j = H.rayTime k L r (d.label j) := by
      simp [Trace.time,prior,hj]
    change Trace.time _ j ≤ _ ∧ Trace.time (d.prior hist hs ho hk) j ≤ _
    rw [he]
    exact ⟨(d.smaller j hj).2,ray_time_le hist k r _⟩
  exact f.physical hist cap_pos (d.prior hist hs ho hk) q hq

theorem partial_region (hp : H.Packed k L c S) (f : Trace H.G c L (H.root r) (H.loc u))
    {N : ℕ} (hN : d.active.card ≤ N)
    (hz : (f.p f.n).pt.along (H.loc u) + (d.scan hist hs ho hk f).discounted
      (firstRule N) d.active ≤ H.rayTime k L r u) :
    (Sample.contact hist (cap_pos (H:=H) (k:=k) (r:=r) (L:=L)) (f.p f.n) (H.loc u) (H.loc u)).Partial
      (γ N) (H.rayTime k L r u) :=
  f.first hist cap_pos (d.prior hist hs ho hk) N hN
    (d.packed hist hs ho hk hp f _ (Trace.bounded_first N)) _ hz

theorem full_region (hp : H.Packed k L c S) (f : Trace H.G c L (H.root r) (H.loc u))
    (hz : (f.p f.n).pt.along (H.loc u) ≤ a * H.rayTime k L r u)
    (hw : (d.scan hist hs ho hk f).discounted secondRule d.active ≤ dstar * H.rayTime k L r u) :
    (Sample.contact hist (cap_pos (H:=H) (k:=k) (r:=r) (L:=L)) (f.p f.n) (H.loc u) (H.loc u)).Full
      (H.rayTime k L r u) :=
  f.second hist cap_pos (d.prior hist hs ho hk)
    (d.packed hist hs ho hk hp f _ Trace.bounded_second) _ hz hw
end Previous
end ForestBCR.Pruning.Run
