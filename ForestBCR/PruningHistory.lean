import ForestBCR.PruningLight

/-!
Run construction and accounting for all phases, including phases of
zero duration. Inspecting additional zero-duration partitions causes no
problem for the estimates. The final partition is repeated thereafter.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
open Network (Phase integrate)
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R] [Fintype D]
    [LinearOrder D] {G : Network V E D} {x : Point E D R} {root : R → V}
    {H : Run V E D R} {P B : Finset E} {c : E → ℝ} {L : List (Phase V E)}
    {k : Finset E → Finset V → D}

def timeline (P : Finset E) (L : List (Phase V E)) (t : ℕ) : Finset E :=
  match L, t with
  | [], _ => P
  | _::_, 0 => P
  | p::l, n+1 => timeline (insert p.edge P) l n

omit [Fintype V] [Fintype E] in
lemma timeline_start (P : Finset E) (L : List (Phase V E)) : timeline P L 0 = P := by
  cases L <;> rfl

omit [Fintype V] [Fintype E] in
lemma timeline_mono (P : Finset E) (L : List (Phase V E)) : Monotone (timeline P L) := by
  induction L generalizing P with
  | nil => exact fun _ _ _ => le_rfl
  | cons p l ih =>
    apply monotone_nat_of_le_succ
    rintro (_|n)
    · rw [timeline_start,timeline,timeline_start]
      exact subset_insert _ _
    exact ih _ (Nat.le_succ n)

omit [Fintype D] [LinearOrder D] in
lemma timeline_end (h : G.History x.total P c L) :
    G.growing x.total (timeline P L L.length) = ∅ := by
  induction h with
  | done _ he => exact he
  | next _ _ _ _ ih => exact ih

omit [Fintype D] [LinearOrder D] in
lemma timeline_covers (h : G.History x.total P c L) (a : Phase V E) (ha : a ∈ L) :
    ∃ t, timeline P L t = a.prior := by
  induction h with
  | done => contradiction
  | next _ _ _ _ ih =>
    rcases List.mem_cons.mp ha with he|hl
    · exact ⟨0,by rw [he]; rfl⟩
    obtain ⟨t,ht⟩ := ih hl
    exact ⟨t+1,ht⟩

omit [Fintype D] [LinearOrder D] in
lemma timeline_cases (h : G.History x.total P c L) (t : ℕ) :
    (∃ a ∈ L, timeline P L t = a.prior) ∨ G.growing x.total (timeline P L t) = ∅ := by
  induction h generalizing t with
  | done _ he => exact .inr he
  | next _ _ _ _ ih =>
    cases t with
    | zero => exact .inl ⟨_,List.mem_cons_self ..,rfl⟩
    | succ t =>
      rcases ih t with ⟨a,ha,hh⟩|he
      · exact .inl ⟨a,List.mem_cons_of_mem _ ha,hh⟩
      exact .inr he

/-- Run seen by the isolated-pair algorithm. -/
def mkRun (h : G.History x.total ∅ c L) (hv : G.Valid root x) : Run V E D R where
  G := G
  root := root
  x := x
  valid := hv
  edges := timeline ∅ L
  grow := timeline_mono _ _
  active := fun t U => U ∈ G.growing x.total (timeline ∅ L t)
  acts := fun _ _ hp hs => mem_filter.mpr ⟨hp,.inl hs⟩
  inactive := by
    intro t U hu hn
    rw [show (∑ r, G.load (fun e => x.fwd r e + x.rev r e) U) = G.load x.total U from
      Network.rows G x U]
    exact not_lt.mp fun he => hn (mem_filter.mpr ⟨hu,.inr he⟩)
  ends := ⟨L.length, fun U _ => by rw [timeline_end h]; simp⟩
  owner := Network.theta x

structure Sync (H : Run V E D R) (L : List (Phase V E)) : Prop where
  hg : H.growing
  hθ : ∀ i, H.owner i = Network.theta H.x i
  covers : ∀ a ∈ L, ∃ t, H.edges t = a.prior
  only : ∀ t, (∃ a ∈ L, H.edges t = a.prior) ∨ H.G.growing H.x.total (H.edges t) = ∅

theorem sync_mkRun (h : G.History x.total ∅ c L) (hv : G.Valid root x) :
    (mkRun h hv).Sync L :=
  ⟨fun _ _ h' => h',fun _ => rfl,timeline_covers h,timeline_cases h⟩

theorem primary_sequence [Nonempty D] (H : Run V E D R) :
    ∃ k : Finset E → Finset V → D, ∀ t, H.Primary t (k (H.edges t)) := by
  have hex (P : Finset E) : ∃ f, ∀ t, H.edges t = P → H.Primary t f := by
    by_cases h : ∃ s, H.edges s = P
    · obtain ⟨s,rfl⟩ := h
      obtain ⟨f,hf⟩ := H.primary_exists s
      refine ⟨f,fun t ht => ?_⟩
      obtain ⟨hl,ha,hm⟩ := hf
      constructor
      · simpa only [parts,live,block,ht] using hl
      · simpa only [parts,arm,block,ht] using ha
      · simpa only [parts,arm,live,block,ht] using hm
    exact ⟨fun _ => Classical.arbitrary D, fun t ht => (h ⟨t,ht⟩).elim⟩
  choose k hk using hex
  exact ⟨k,fun t => hk _ _ rfl⟩

variable {z : R → E ⊕ E → ℝ}
omit [Fintype D] in
lemma kept_le (hz : ∀ r, H.Row r (z r)) (e) : kept z e ≤ H.x.total e :=
  sum_le_sum fun r _ => add_le_add ((hz r).le (.inl e)) ((hz r).le (.inr e))

omit [Fintype D] in
lemma rate_compare (hz : ∀ r, H.Row r (z r)) (P : Finset E) :
    budget (H.G.rate (H.G.growing H.x.total P)) (kept z) -
      budget (H.G.rate (H.G.growing H.x.total P)) H.x.total ≤
    budget (H.G.rate (H.G.act P)) (kept z) -
      budget (H.G.rate (H.G.act P)) H.x.total := by
  unfold budget
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  linarith only [mul_nonneg (sub_nonneg.mpr (H.G.rate_act P H.x.total e))
    (sub_nonneg.mpr (kept_le hz e))]

lemma integrated (h : H.G.History H.x.total P c L)
    (hg : H.growing) (hθ : ∀ i, H.owner i = Network.theta H.x i)
    (hcov : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hz : ∀ r, H.Row r (z r)) :
    budget c (kept z) ≤ budget c H.x.total - integrate L (H.G.maxCharge H.x) +
      5/2 * integrate L (fun P => H.phaseP (k P) P) +
      (10+2/(3/40)) * (integrate L (H.G.fCharge H.root H.x) + integrate L (H.G.wCharge H.root H.x)) +
      integrate L (fun P => H.phaseG (k P) P) + integrate L (H.G.fCharge H.root H.x) +
      integrate L (H.G.kCharge H.x) + integrate L (H.G.nCharge H.x) +
      3/20 * integrate L (fun P => H.unbought (k P) P) := by
  induction h with
  | done hc =>
    simp only [integrate,List.map_nil,List.sum_nil,sub_zero,mul_zero,add_zero]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (kept_le hz e) (hc e)
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hcov _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := retained_phase (hk t) hg hθ hz
    rw [he] at hh
    have hi := ih fun a ha => hcov a (List.mem_cons_of_mem _ ha)
    rw [budget_debit,budget_debit] at hi
    simp only [integrate,List.map_cons,List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd,
      mul_le_mul_of_nonneg_left (rate_compare hz P) hd]

theorem retained_cost (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hz : ∀ r, H.Row r (z r)) :
    let s := H.G.stats H.root H.x c L
    budget c (kept z) ≤ s.J + s.Z + 5/2 * integrate L (fun P => H.phaseP (k P) P) +
      (10+2/(3/40))*s.Ds + integrate L (fun P => H.phaseG (k P) P) + s.F + s.K + s.Dn +
      3/20 * integrate L (fun P => H.unbought (k P) P) := by
  have hh := integrated h hs.hg hs.hθ hs.covers hk hz
  simp only [Network.Stats.Z,Network.Stats.Ds,Network.stats]
  linarith only [hh]

theorem final_completion (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hbuy : ∀ t i, H.Good t i → H.G.Path B (H.G.first i) (H.G.second i)) :
    let s := H.G.stats H.root H.x c L
    ∃ F, H.G.feasible F ∧ H.G.forest F ∧ price c F ≤ price c B + 20/3 *
      (s.J + s.Z + 5/2 * integrate L (fun P => H.phaseP (k P) P) +
      (10+2/(3/40))*s.Ds + integrate L (fun P => H.phaseG (k P) P) + s.F + s.K + s.Dn +
      3/20 * integrate L (fun P => H.unbought (k P) P)) := by
  choose z hz using H.row_exists
  obtain ⟨F,hf,hg,hp⟩ := complete hz hbuy h.cost_nonneg
  exact ⟨F,hf,hg,hp.trans (by gcongr; exact retained_cost h hs hk hz)⟩

end ForestBCR.Pruning.Run
