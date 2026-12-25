import ForestBCR.PolyDeleteTests

/-!
# Packing on the final pass

The packing condition here is restricted to tests listed by the producer
on the final survivor set. This restriction matters for efficiency. An
existence argument may minimize over all possible networks, while running
the test loop requires an efficient method of generating the relevant tests.
-/
namespace ForestBCR.Poly.Deletion
open Network Finset Pruning
open scoped Classical
noncomputable section

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {s r : Step}

def Listed (T : Tests) (a : Request) (s : Slot) (I : Finset (Fin d × Bool))
    (N : Finset (Fin m)) :=
  ∃ r ∈ T (a,s), deleted d r.1 = I ∧ edges m r.2 = N

def survivors (d : ℕ) (s : Slot) := (deleted d s)ᶜ

def Packs [LinearOrder (Fin d)] (T : Tests) (a : Request) (s : Slot) (H : Run (Fin n) (Fin m) (Fin d) (Fin n))
    (k : Finset (Fin m) → Finset (Fin n) → Fin d) (L : List (Phase (Fin n) (Fin m)))
    (c : Fin m → ℝ) :=
  ∀ (I : Finset (Fin d × Bool)), I ⊆ survivors d s → ∀ N : Finset (Fin m), Listed T a s I N →
    (∀ u ∈ I, ∀ v ∈ I, H.G.part N (H.loc u) = H.G.part N (H.loc v)) →
    ∀ l : Fin d × Bool → ℝ, (∀ u ∈ I, l u ≤ H.lifetime k L u) →
      Params.A * ((∑ u ∈ I, l u) - peak l I) ≤ price c N

theorem spare_measure {f l : Fin d × Bool → ℝ}
    (hi : deleted d r.1 ⊆ survivors d s.1)
    (hl : ∀ u ∈ deleted d r.1, l u ≤ f u) {v} (hv : v ∈ deleted d r.1) :
    (∑ u ∈ deleted d r.1, l u) - peak l (deleted d r.1) ≤
      ∑ u ∈ deleted d (spare r (stamp v)).1 \ deleted d s.1, f u := by
  let I := deleted d r.1
  have he : deleted d (spare r (stamp v)).1 \ deleted d s.1 = I.erase v := by
    rw [(spare_eq r v).1]
    ext u
    exact mem_sdiff.trans (and_iff_left_of_imp (fun h => mem_compl.mp (hi (mem_erase.mp h).2)))
  rw [he,← add_sum_erase _ _ hv]
  have h₁ : l v ≤ peak l I := le_peak hv
  have h₂ : ∑ u ∈ I.erase v, l u ≤ ∑ u ∈ I.erase v, f u :=
    sum_le_sum fun u hu => hl _ (mem_erase.mp hu).2
  change l v + ∑ u ∈ I.erase v, l u - peak l I ≤ _
  linarith only [h₁,h₂]

theorem spare_represents {v : Fin d × Bool} (hr : H.Represents k (survivors d s.1) (edges m s.2))
    (hi : deleted d r.1 ⊆ survivors d s.1) (hv : v ∈ deleted d r.1)
    (hmax : ∀ u ∈ deleted d r.1, ∀ t, H.present k t u → H.present k t v)
    (hc : ∀ u ∈ deleted d r.1, ∀ w ∈ deleted d r.1,
      H.G.part (edges m r.2) (H.loc u) = H.G.part (edges m r.2) (H.loc w)) :
    let z := extend (request G c p) s (spare r (stamp v))
    H.Represents k (survivors d z.1) (edges m z.2) := by
  dsimp only [survivors]
  rw [deleted_extend,network_extend,(spare_eq r v).1,(spare_eq r v).2]
  intro t u hu
  obtain ⟨w,hw,hw',he⟩ := hr _ _ hu
  have hL := Run.part_lift (N:=edges m s.2 ∪ edges m r.2) subset_union_left he
  by_cases hn : w ∈ (deleted d r.1).erase v
  · have h := (mem_erase.mp hn).2
    exact ⟨v,mem_compl.mpr (fun x => (mem_union.mp x).elim (mem_compl.mp (hi hv))
      (notMem_erase _ _)),hmax w h t hw',(Run.part_lift subset_union_right (hc v hv w h)).trans hL⟩
  exact ⟨w,mem_compl.mpr (fun x => (mem_union.mp x).elim (mem_compl.mp hw) hn),hw',hL⟩

theorem solve_correct (T : Tests) (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) :
    let _ := priorityOrder (request G c p) d
    let H := Run.mkRun hist hp
    (∀ t, H.Primary t (k (H.edges t))) →
    let a := request G c p
    let s := (solve T a).1
    let B := edges m (purchase T a)
    Packs T a s H k L (realWeights c) ∧
      ∀ t : ℝ, 2*G.savedRank B L - price (realWeights c) B ≤ t →
        ∑ u ∈ (survivors d s)ᶜ, H.lifetime k L u ≤ t / (2-Params.A) := by
  let _ := priorityOrder (request G c p) d
  intro _ H hk a s B
  have hs : H.Sync L := Run.sync_mkRun hist hp
  have ho := priority_ordered G c p hist hlog
  have hw := clock_of_schedule G c p hp hc hist hlog
  obtain ⟨hstop,hr,hb⟩ := final_correct G c p (scan T) (H:=H) rfl rfl hc hp hist hlog hs hk
  refine ⟨?_,?_⟩
  · intro I hi N hN hconn l hl
    obtain ⟨r,ht,rfl,rfl⟩ := hN
    rcases (deleted d r.1).eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [Params.A])
        (sub_nonpos.mpr (peak_nonneg ..))).trans (sum_nonneg fun e _ => hist.cost_nonneg e)
    obtain ⟨v,hv,hmax⟩ := Run.last_present hs ho hk h
    have hh := spare_represents G c p hr hi hv hmax hconn
    have hx := scan_stops G c p hstop ht v
    rw [ne_eq,accept_iff G c p (H:=H) rfl hlog hw _ _ hs hk] at hx
    have hprice := not_lt.mp (fun h => hx ⟨hh,h⟩)
    rw [(spare_eq r v).2] at hprice
    refine le_trans ?_ hprice
    apply mul_le_mul_of_nonneg_left _ (by norm_num [Params.A] : 0 ≤ Params.A)
    have he := spare_measure (s:=solve T a) (f:=H.lifetime k L) (r:=r) (l:=l) (v:=v) hi hl hv
    refine he.trans_eq (sum_congr ?_ (fun _ _ => rfl))
    ext; simp only [mem_sdiff]; rfl
  · intro t h
    refine le_trans ?_ (hb t h)
    exact le_of_eq (sum_congr (by ext; simp only [survivors,mem_compl];rfl) (fun _ _ => rfl))

end
end ForestBCR.Poly.Deletion
