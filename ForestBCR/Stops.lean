import ForestBCR.RayTrace

/-!
# Thresholds on finite traces

A short trace can end off the geodesic. Only an upper bound on the
potential drop is used in the cost argument. The progress coordinate
still certifies which locations must have been crossed.
-/

noncomputable section
namespace ForestBCR.Segments.Trace
open Network Finset Restoration
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {M : ℝ} (f : Trace G c L r i)
    (hist : G.History x P c L) (hm : 0 ≤ M) (d : Earlier G L r i J M)

def take (t : ℕ) (ht : t ≤ f.n) : Trace G c L r i where
  n := t
  p := f.p
  start := f.start
  init := f.init
  length := f.length
  steps _ hu := f.steps _ (hu.trans_le ht)
  lip _ hu := f.lip _ (hu.trans_le ht)

def progress (t : ℕ) := (f.p t).pt.along i

def payment (q : Rule) (t : ℕ) :=
  ∑ j ∈ range t, ((f.profile hist hm d).data q).piece d.active j

theorem payment_exact (q : Rule) {m} (h : m ≤ f.n) :
    ((f.take m h).profile hist hm d).discounted q d.active = f.payment hist hm d q m := by
  unfold Prefix.discounted Shortcut.Data.W
  simp only [Nat.zero_le,↓reduceIte]
  rfl

theorem payment_up (q : Rule) {m n} (h : m ≤ n) (hn : n ≤ f.n) :
    f.payment hist hm d q m ≤ f.payment hist hm d q n := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  exact fun j hj _ => ((f.profile hist hm d).data q).piece_nonneg d.active
    ((mem_range.mp hj).trans_le hn)

theorem final_payment (q : Rule) :
    (f.profile hist hm d).discounted q d.active = f.payment hist hm d q f.n :=
  f.payment_exact hist hm d q le_rfl

include hist in
theorem progress_nn (t) : 0 ≤ f.progress t :=
  sub_nonneg.mpr ((min_le_right ..).trans (hist.stem_upper ..))

theorem drop_le :
    (f.profile hist hm d).drop ≤ f.progress f.n := by
  change (f.p 0).pt.z - (f.p f.n).pt.z ≤ G.phi L r i - (f.p f.n).pt.shared i
  rw [f.init]
  exact sub_le_sub le_rfl (min_le_left ..)

theorem raw_height :
    G.phi L r i - (f.p f.n).pt.z ≤ ∑ j ∈ range f.n, f.length j := by
  have hh := sum_le_sum (s:=range f.n) fun t ht => f.lip t (mem_range.mp ht)
  rw [sum_range_sub' (fun t => (f.p t).pt.z) f.n,f.init] at hh
  exact hh

variable [LinearOrder J]
theorem cost_height (q : Rule) (hq : bounded q) :
    (f.profile hist hm d).drop ≤ (f.profile hist hm d).cost q d.active := by
  let y := Sample.contact hist hm (f.p f.n) i i
  have hu : y.dist ≤ _ := Sample.minimum hist hm _ i i (f.shortened hist hm d q hq)
  have he : (f.profile hist hm d).drop = y.drop := by
    unfold y;rw [Sample.drop,← f.init];rfl
  rw [he]
  unfold Contact.drop
  linarith only [y.metric,y.off_nn,hu]
end ForestBCR.Segments.Trace

namespace ForestBCR.Pruning.Run.Previous
open Network Finset Restoration Params Segments
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {u : D × Bool} {r : R} [LinearOrder J]
    (d : H.Previous k L r S u J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S)
    (f g : Trace H.G c L (H.root r) (H.loc u)) (N : ℕ)
    (he : f.progress f.n + (d.scan hist hs ho hk f).discounted (firstRule N) d.active =
      H.rayTime k L r u)
    (hl : g.progress g.n ≤ a * H.rayTime k L r u)

def token : Token J where
  N := N
  V := d.active
  l := H.rayTime k L r u
  pos := d.positive
  t := f.progress f.n / H.rayTime k L r u
  t_nn := div_nonneg (f.progress_nn hist _) d.positive.le
  wT := (d.scan hist hs ho hk f).discounted (firstRule N) d.active
  event := by rw [div_mul_cancel₀ _ d.positive.ne'];exact he
  short := d.scan hist hs ho hk f
  long := d.scan hist hs ho hk g
  short_stop := by
    rw [div_mul_cancel₀ _ d.positive.ne']
    exact f.drop_le hist cap_pos (d.prior hist hs ho hk)
  first_visit := le_rfl
  long_stop := (g.drop_le hist cap_pos (d.prior hist hs ho hk)).trans hl
  packShort := d.packed hist hs ho hk hp f _ (Trace.bounded_first N)
  packLong := d.packed hist hs ho hk hp g _ Trace.bounded_second

theorem actual_excess : 0 ≤ (d.token hist hs ho hk hp f g N he hl).v :=
  sub_nonneg.mpr (g.cost_height hist cap_pos (d.prior hist hs ho hk) _ Trace.bounded_second)

include hp
theorem short_cover (hN : d.active.card ≤ N) (t : ℕ) (ht : t ≤ f.n)
    (h : f.progress t + f.payment hist cap_pos (d.prior hist hs ho hk) (firstRule N) t ≤
      H.rayTime k L r u) :
    (Sample.contact hist (cap_pos (H:=H) (k:=k) (r:=r) (L:=L)) (f.p t)
      (H.loc u) (H.loc u)).Partial (γ N) (H.rayTime k L r u) := by
  apply d.partial_region hist hs ho hk hp (f.take t ht) hN
  unfold scan
  exact (add_le_add le_rfl (f.payment_exact hist cap_pos (d.prior hist hs ho hk) (firstRule N) ht).le).trans h

theorem long_cover (t : ℕ) (ht : t ≤ g.n)
    (h : g.progress t ≤ a * H.rayTime k L r u)
    (hw : g.payment hist cap_pos (d.prior hist hs ho hk) secondRule t ≤ dstar * H.rayTime k L r u) :
    (Sample.contact hist (cap_pos (H:=H) (k:=k) (r:=r) (L:=L)) (g.p t)
      (H.loc u) (H.loc u)).Full (H.rayTime k L r u) := by
  apply d.full_region hist hs ho hk hp (g.take t ht) h
  unfold scan
  exact (g.payment_exact hist cap_pos (d.prior hist hs ho hk) secondRule ht).le.trans hw
end ForestBCR.Pruning.Run.Previous
