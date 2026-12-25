import ForestBCR.PruningHistory
import ForestBCR.PruningTraffic

/-!
Physical sources of the exterior flow. Each source is an endpoint
occurrence, hence two distinct demands at one vertex remain distinct.
The live sources are nested over inspections. The min-cut formula for
the light parts thus has a common maximizing path decomposition.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
open Network (Phase integrate)
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {U W : Finset V} {i : D} {a b : Bool} {r : R} {u : D × Bool}
    {k : Finset E → Finset V → D} {P : Finset E}

def loc (H : Run V E D R) (u : D × Bool) := H.tip u.1 u.2
def mass (H : Run V E D R) (r : R) (u : D × Bool) := H.x.p u.1 r
def holder (H : Run V E D R) (P : Finset E) (u : D × Bool) :=
  H.G.part P (H.loc u)
def heightP (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (P : Finset E) :=
  peak (fun U => base (Network.share H.x r) (k P U)) (H.G.act P)
def sources (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (P : Finset E) :=
  univ.filter fun u => H.holder P u ∈ H.G.act P ∧ k P (H.holder P u) = u.1 ∧
    H.low (k P) r (H.heightP k r P) (H.holder P u)

lemma mem_sources :
    u ∈ H.sources k r (H.edges t) ↔ H.block t (H.loc u) ∈ H.parts t ∧
      k (H.edges t) (H.block t (H.loc u)) = u.1 ∧
      H.root r ∉ H.block t (H.loc u) ∧ H.mass r u ≤ H.heightP k r (H.edges t) := by
  rw [sources,mem_filter,and_iff_right (mem_univ _)]
  change _ ∧ k (H.edges t) (H.block t (H.loc u)) = u.1 ∧
    H.low _ r _ (H.block t (H.loc u)) ↔ _
  by_cases h : k (H.edges t) (H.block t (H.loc u)) = u.1
  · simp only [low, h, mass]; rfl
  · simp only [h, false_and, and_false]

omit [Fintype D] [LinearOrder D] in
lemma live_tip (hl : H.live t i) (ha : H.tip i a ∈ U) (hb : H.tip i b ∈ U)
    (hu : H.part t U) : a = b := by
  have he := ((hu.mem _).mp ha).trans ((hu.mem _).mp hb).symm
  cases a <;> cases b
  · rfl
  · exact (hl he).elim
  · exact (hl he.symm).elim
  · rfl

lemma source_holder (hk : H.Primary t (k (H.edges t))) (hu : u ∈ H.sources k r (H.edges t)) :
    H.live t u.1 := by
  obtain ⟨hp,he,_⟩ := mem_sources.mp hu
  rw [← he]; exact hk.live _ hp

lemma primary_earlier (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hs : H.G.PrefixAt (H.edges t)) (hle : s ≤ t)
    (hp : H.block t (H.loc u) ∈ H.parts t) (he : k (H.edges t) (H.block t (H.loc u)) = u.1) :
    H.block s (H.loc u) ∈ H.parts s ∧ k (H.edges s) (H.block s (H.loc u)) = u.1 := by
  have hl : H.live t u.1 := he ▸ (hk t).live _ hp
  have ha : H.arm s u.1 (H.block s (H.loc u)) := ⟨u.2,rfl⟩
  have hm := (hl.earlier hle).mem ha
  have hmin := (hk s).first _ hm u.1 (hl.earlier hle) ha
  refine ⟨hm,hmin.eq_or_lt.resolve_right fun hlt => ?_⟩
  have hl' : H.live t (k (H.edges s) (H.block s (H.loc u))) :=
    (mem_filter.mp (hs u.1 (mem_filter.mpr ⟨mem_univ _,hl⟩) _ hlt)).2
  obtain ⟨b,hb⟩ := (hk s).arm _ hm
  have hu := (hk t).first _ hp _ hl' ⟨b,block_move hle hb⟩
  exact hlt.not_ge (he ▸ hu)

lemma width_earlier (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hs : H.G.PrefixAt (H.edges t)) (hle : s ≤ t) (r) :
    H.heightP k r (H.edges t) ≤ H.heightP k r (H.edges s) := by
  unfold heightP
  rcases peak_mem (fun U => base (Network.share H.x r) (k (H.edges t) U))
    (H.G.act (H.edges t)) with h0|⟨U,hu,h⟩
  · rw [h0]; exact peak_nonneg _ _
  obtain ⟨b,hb⟩ := (hk t).arm U hu
  let v := (k (H.edges t) U,b)
  have he : H.block t (H.loc v) = U := hb
  obtain ⟨hp,hm⟩ := primary_earlier (u:=v) hk hs hle (by rw [he]; exact hu) (by rw [he])
  rw [← h]
  change base _ v.1 ≤ _
  rw [← hm]
  exact width_base hp _ _

lemma sources_earlier (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hs : H.G.PrefixAt (H.edges t)) (hle : s ≤ t) (r) :
    H.sources k r (H.edges t) ⊆ H.sources k r (H.edges s) := by
  intro u hu
  obtain ⟨hp,he,hr,hm⟩ := mem_sources.mp hu
  obtain ⟨hp',he'⟩ := primary_earlier (u:=u) hk hs hle hp he
  exact mem_sources.mpr ⟨hp',he',fun h => hr (Network.part_grow (H.grow hle) _ h),
    hm.trans (width_earlier hk hs hle r)⟩

lemma source_value_eq (hk : H.Primary t (k (H.edges t))) (r : R) (S : Finset V) :
    Rank.value H.tail H.head (H.arc r) H.loc (H.mass r) (H.sources k r (H.edges t)) S =
      H.sourceValue (k (H.edges t)) r (H.heightP k r (H.edges t)) (H.edges t) S := by
  let A := H.sources k r (H.edges t)
  let B := H.parts t
  let F := B.filter (H.low (k (H.edges t)) r (H.heightP k r (H.edges t)))
  have live (u) (h : u ∈ A) := source_holder hk h
  have mem (u) (h : u ∈ A) : H.block t (H.loc u) ∈ F := by
    obtain ⟨hp,he,hr,hm⟩ := mem_sources.mp h
    exact mem_filter.mpr ⟨hp,hr,by rw [he]; exact hm⟩
  have same (u) (h : u ∈ A) := (mem_sources.mp h).2.1
  let f (u) := Rank.charge H.loc (H.mass r) A S u
  let g (U) := H.injection (k (H.edges t)) r (H.heightP k r (H.edges t)) S U
  unfold Rank.value sourceValue
  apply congrArg (_ + ·)
  change ∑ u, f u = ∑ U ∈ B, g U
  have h1 : ∑ u ∈ A, f u = ∑ u, f u := sum_subset (subset_univ A)
    (fun u _ h => by simp [f,Rank.charge,h])
  have h2 : ∑ U ∈ F, g U = ∑ U ∈ B, g U :=
    sum_subset (filter_subset _ _) fun U hu hn => by
      have hh : ¬ H.low (k (H.edges t)) r (H.heightP k r (H.edges t)) U :=
        fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      simp [g,injection,hh]
  rw [← h1,← h2]
  refine sum_bij (fun u _ => H.block t (H.loc u)) mem ?_ ?_ ?_
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    have hij : i = j := (same _ hi).symm.trans ((congrArg (k (H.edges t)) he).trans (same _ hj))
    subst j
    have hab := live_tip (i:=i) (a:=a) (b:=b) (live _ hi) (H.self _ _)
      (((H.part_block _ _).mem _).mpr he.symm) (H.part_block _ _)
    rw [hab]
  · intro U hu
    obtain ⟨hm,hl⟩ := mem_filter.mp hu
    obtain ⟨b,hb⟩ := hk.arm U hm
    let u := (k (H.edges t) U,b)
    have he : H.block t (H.loc u) = U := hb
    refine ⟨u,mem_sources.mpr ?_,he⟩
    rw [he]
    exact ⟨hm,rfl,hl⟩
  · intro u hu
    have he : (∃ b, H.tip u.1 b ∈ H.block t (H.loc u) ∩ S) ↔ H.loc u ∈ S := by
      constructor
      · rintro ⟨b,hb⟩
        have h := live_tip (a:=b) (b:=u.2) (live _ hu) (mem_inter.mp hb).1
          (H.self _ _) (H.part_block _ _)
        subst b
        exact (mem_inter.mp hb).2
      · exact fun h => ⟨u.2,mem_inter.mpr ⟨H.self _ _,h⟩⟩
    unfold f g Rank.charge injection
    simp only [hu, true_and, (mem_filter.mp (mem _ hu)).2, same _ hu,he, mass]

lemma g_eq_rank (hk : H.Primary t (k (H.edges t))) (r : R) :
    H.g (k (H.edges t)) r (H.heightP k r (H.edges t)) (H.edges t) =
      Rank.rank H.tail H.head (H.arc r) (H.root r) H.loc (H.mass r) (H.sources k r (H.edges t)) := by
  apply le_antisymm
  · rw [Rank.rank,source_value_eq hk]
    exact (H.g_min _ _ _ _).2 _ (Rank.avoids _)
  · rw [g, ← source_value_eq hk]
    exact Rank.upper _ _ (H.g_min _ _ _ _).1

lemma prefix_all (hs : H.Sync L) (ho : H.G.Ordered L) (t) :
    H.G.PrefixAt (H.edges t) := by
  rcases hs.only t with ⟨p,hp,h⟩|h
  · rw [h]; exact ho p hp
  intro i hi
  have hl : H.live t i := (mem_filter.mp hi).2
  have hh := H.G.growth_sub _ H.x.total (hl.mem (U:=H.block t (H.tip i false)) ⟨false,rfl⟩)
  rw [h] at hh
  contradiction

structure Maximizing (H : Run V E D R) (k : Finset E → Finset V → D) (r : R)
    (n : D × Bool → ℝ) (w : D × Bool → Finset (E ⊕ E) → ℝ) : Prop where
  routes : Routing.Packing H.tail H.head (H.arc r) (H.root r) H.loc n w
  capacity : ∀ i, n i ≤ H.mass r i
  tight : ∀ t, ∑ u ∈ H.sources k r (H.edges t), n u =
    Rank.rank H.tail H.head (H.arc r) (H.root r) H.loc (H.mass r) (H.sources k r (H.edges t))

theorem common_max (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (r) : ∃ n w, H.Maximizing k r n w := by
  let C := univ.filter fun A => ∃ t, H.sources k r (H.edges t) = A
  have hc : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A := by
    intro A ha B hb
    obtain ⟨s,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨t,rfl⟩ := (mem_filter.mp hb).2
    rcases le_total s t with h|h
    · exact .inr (sources_earlier hk (prefix_all hs ho _) h _)
    · exact .inl (sources_earlier hk (prefix_all hs ho _) h _)
  obtain ⟨n,w,hw,hn,he⟩ := Rank.route_maxima H.tail H.head (H.root r) H.loc
    (H.arc_nonneg r) (m:=H.mass r) (fun u => H.valid.p u.1 r) hc
  exact ⟨n,w,hw,hn,fun t => he _ (mem_filter.mpr ⟨mem_univ _,t,rfl⟩)⟩

variable {n : R → D × Bool → ℝ} {w : R → D × Bool → Finset (E ⊕ E) → ℝ} {c : E → ℝ}

theorem Maximizing.short (hw : H.Maximizing k r (n r) (w r))
    (hk : H.Primary t (k (H.edges t))) (hu : U ∈ H.parts t)
    (hl : H.low (k (H.edges t)) r (H.heightP k r (H.edges t)) U) :
    Rank.traffic H.tail H.head (w r) (H.sources k r (H.edges t))ᶜ U ≤
      H.directedGap (k (H.edges t)) r U := by
  obtain ⟨b,hb⟩ := hk.arm U hu
  let v := (k (H.edges t) U,b)
  have he : H.block t (H.loc v) = U := hb
  have hm : v ∈ H.sources k r (H.edges t) := mem_sources.mpr (by rw [he]; exact ⟨hu,rfl,hl⟩)
  have h := Rank.short_bound hw.routes (H.arc_nonneg _) hw.capacity (hw.tight t) hm hl.1
    (show H.loc v ∈ U from by rw [← he]; exact H.self _ _)
    (fun _ hr hv => directed r hr (i:=v.1) (b:=v.2) hv)
  rw [directedGap, Network.toward, ite_eq_right hl.1]
  rw [exit_eq] at h
  convert h using 2
  ext; simp
  rfl

def duration (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (u : D × Bool) :=
  integrate L (fun P => if u ∈ H.sources k r P then 1 else 0)

def lifetime (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (u : D × Bool) :=
  integrate L (fun P => if H.holder P u ∈ H.G.act P ∧ k P (H.holder P u) = u.1 then 1 else 0)

theorem duration_nn (h : H.G.History H.x.total P c L) (k r u) :
    0 ≤ H.duration k L r u := by
  have hz : integrate L (fun _ => 0) = 0 := by simp [integrate]
  rw [← hz]
  exact h.monotone (by intros; split <;> simp)

theorem duration_le (h : H.G.History H.x.total P c L) (k r u) :
    H.duration k L r u ≤ H.lifetime k L u := by
  apply h.monotone
  intro T
  split
  · next ha =>
      obtain ⟨hp,he,_⟩ := (mem_filter.mp ha).2
      rw [ite_eq_left ⟨hp,he⟩]
  · split <;> simp

omit [Fintype V] [Fintype E] in
lemma timed_sum {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (n : I → J → ℝ)
    (A : Finset E → I → Finset J) (L : List (Phase V E)) :
    (∑ i, ∑ j, n i j * integrate L (fun P => if j ∈ A P i then 1 else 0)) =
      integrate L (fun P => ∑ i, ∑ j ∈ A P i, n i j) := by
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate, List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have he := sum_subset (s₁:=A p.prior i) (s₂:=univ)
      (f:=fun j => n i j * (p.duration * if j ∈ A p.prior i then 1 else 0))
      (subset_univ _) (fun j _ hj => by simp [hj])
    rw [← he]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left hj,mul_one,mul_comm]

lemma mass_time (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) :
    (∑ r, ∑ u, n r u * H.duration k L r u) =
      integrate L (fun P => H.phaseG (k P) P) := by
  rw [show (∑ r, ∑ u, n r u * H.duration k L r u) = _ from
      timed_sum n (fun P r => H.sources k r P) L]
  unfold integrate
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he]
  exact congrArg (_ * ·) (sum_congr rfl fun r _ =>
    ((hw r).tight t).trans (g_eq_rank (hk t) r).symm)

theorem deleted (h : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hw : ∀ r, H.Maximizing k r (n r) (w r))
    (S : Finset (D × Bool)) :
    integrate L (fun P => H.phaseG (k P) P) - ∑ u ∈ Sᶜ, H.lifetime k L u ≤
      ∑ r, ∑ u ∈ S, n r u * H.duration k L r u := by
  rw [← mass_time hs hk hw, sum_comm, sum_comm (s:=univ) (t:=S), sub_le_iff_le_add,
    ← sum_add_sum_compl S]
  refine add_le_add le_rfl (sum_le_sum fun u _ => ?_)
  calc
    _ ≤ ∑ r, H.x.p u.1 r * H.lifetime k L u := sum_le_sum fun r _ =>
      mul_le_mul ((hw r).capacity u) (duration_le h k r u) (duration_nn h k r u) (H.valid.p ..)
    _ = _ := by rw [← sum_mul,H.valid.mass,one_mul]

end ForestBCR.Pruning.Run
