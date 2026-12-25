import ForestBCR.RayCredit
import ForestBCR.OwnerWidth

/-!
# Group rank over time

For each connected group, its active period is witnessed either by the
owner or by one of its rays. This follows by looking at the last active
inspection, including in histories with zero-duration inspections.
The nonprimary cost is exactly the one paid by the paired-path account.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Selection Params
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t : ℕ}
    (d : H.Family G)

def alive (P : Finset E) (i : G) := ∃ a, d.owner i = some a ∧ a ∈ H.G.separated P
def liveRay (k : Finset E → Finset V → D) (P : Finset E) (i : G) :=
  ∃ u ∈ d.labels i, u ∈ H.rays k (d.row i) P
def during (k : Finset E → Finset V → D) (P : Finset E) (i : G) : ℝ :=
  if d.alive P i ∨ d.liveRay k P i then 1 else 0
def accrual (P : Finset E) (i : G) : ℝ :=
  match d.owner i with
  | none => 0
  | some a => 2 * H.G.delay P a - H.G.missed P a (H.root (d.row i))

def height (L : List (Phase V E)) (i : G) :=
  match d.owner i with
  | none => 0
  | some a => H.G.meetTime L a

def income (L : List (Phase V E)) (i : G) :=
  match d.owner i with
  | none => 0
  | some a => Record.net H.G L a (H.root (d.row i))

def duration (k : Finset E → Finset V → D) (L : List (Phase V E)) (i : G) :=
  ∑ u ∈ d.labels i, H.rayTime k L (d.row i) u

lemma owner_earned (hk : H.Primary t (k (H.edges t))) (i) :
    d.accrual (H.edges t) i ≤ ∑ u, d.own k (H.edges t) u i := by
  cases h : d.owner i with
  | none => simp [accrual,own,h]
  | some a =>
    have he : ∑ u, d.own k (H.edges t) u i =
        H.labelUnit k (H.edges t) (a,false) + H.labelUnit k (H.edges t) (a,true) := by
      rw [Fintype.sum_prod_type,sum_eq_single a]
      · rw [Fintype.sum_bool,add_comm]; simp [own,h,labelUnit]
      · intro j _ hj
        simp [own,h,Ne.symm hj]
      · simp
    rw [accrual,h,he]
    exact sub_le_iff_le_add.mpr (pair_lost hk a _)

lemma phase_earn (hk : H.Primary t (k (H.edges t))) (i) :
    2 * (d.time k (H.edges t) i + d.accrual (H.edges t) i - d.during k (H.edges t) i) ≤
      d.raw k (H.edges t) i := by
  by_cases h : d.alive (H.edges t) i ∨ d.liveRay k (H.edges t) i
  · rw [raw,sum_add_distrib,during,ite_eq_left h,time]
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (add_le_add_right (d.owner_earned hk i) _) _) (by norm_num)) (le_max_left _ _)
  have he : d.time k (H.edges t) i = 0 := sum_eq_zero fun u _ =>
    ite_eq_right (fun h' => h (.inr ⟨u,h'⟩))
  have ha : d.accrual (H.edges t) i = 0 := by
    cases hh : d.owner i with
    | none => simp [accrual,hh]
    | some a =>
      have hn : a ∉ H.G.separated (H.edges t) := fun h' => h (.inl ⟨a,hh,h'⟩)
      simp [accrual,hh,missed,delay,hn]
  rw [he,ha,during,ite_eq_right h,add_zero,sub_zero,mul_zero,raw]
  exact le_max_right _ _

lemma witnessed (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (i : G) {z : ℝ} (hz : 0 ≤ z)
    (ha : d.height L i ≤ z) (hu : ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ z) :
    integrate L (fun A => d.during k A i) ≤ z := by
  let T := L.toFinset.filter fun p => d.alive p.prior i ∨ d.liveRay k p.prior i
  rcases T.eq_empty_or_nonempty with h|h
  · have hh : integrate L (fun A => d.during k A i) = integrate L (fun _ => 0) := by
      refine integrate_on fun p hp => ite_eq_right ?_
      exact fun he => notMem_empty p (h ▸
        (show p ∈ T from mem_filter.mpr ⟨List.mem_toFinset.mpr hp,he⟩))
    rw [hh]; simpa [integrate] using hz
  let idx (p : Phase V E) := if hp : p ∈ L then (hs.covers p hp).choose else 0
  have hidx (p : Phase V E) (hp : p ∈ L) : H.edges (idx p) = p.prior := by
    rw [show idx p = _ from dite_eq_left hp]
    exact (hs.covers p hp).choose_spec
  obtain ⟨p,hp,hmax⟩ := T.exists_max_image idx h
  obtain ⟨hp',hw⟩ := mem_filter.mp hp
  have he := hidx p (List.mem_toFinset.mp hp')
  rw [← he] at hw
  have hm (b : Phase V E) (hb : b ∈ L)
      (h : d.alive b.prior i ∨ d.liveRay k b.prior i) :
      idx b ≤ idx p := hmax _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,h⟩)
  rcases hw with ⟨a,h₁,h₂⟩|⟨u,h₁,h₂⟩
  · rw [height,h₁] at ha
    apply le_trans _ ha
    apply hist.on_phases
    intro b hb
    unfold during delay
    split
    next h =>
      have hl : H.live (idx p) a := (mem_filter.mp h₂).2
      have hh : a ∈ H.G.separated (H.edges (idx b)) :=
        mem_filter.mpr ⟨mem_univ _,hl.earlier (hm b hb h)⟩
      rw [hidx b hb] at hh
      rw [ite_eq_left hh]
    · split <;> simp
  · apply le_trans _ (hu u h₁)
    apply hist.on_phases
    intro b hb
    unfold during
    split
    next h =>
      have hh := ray_earlier hk (prefix_all hs ho _) (hm b hb h) _ h₂
      rw [hidx b hb] at hh
      rw [ite_eq_left hh]
    · split <;> simp

lemma duration_eq (k L i) :
    integrate L (fun A => d.time k A i) = d.duration k L i := by
  have he (A) : d.time k A i =
      ∑ u ∈ d.labels i, if u ∈ H.rays k (d.row i) A then (1:ℝ) else 0 := by
    unfold time ray
    simp only [← sum_filter,← filter_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  unfold duration rayTime
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,sum_add_distrib,mul_sum] at ih ⊢
    rw [ih]


lemma income_eq (L : List (Phase V E)) (i) :
    2 * integrate L (fun A => d.accrual A i) = d.income L i + 2*d.height L i := by
  cases h : d.owner i with
  | none => simp [accrual,income,height,h,integrate]
  | some a =>
    simp only [accrual,income,height,h,Record.net,rootCredit,earned,Window.len,meetTime]
    induction L with
    | nil => simp [integrate]
    | cons p L ih =>
      simp only [integrate,List.map_cons,List.sum_cons] at ih ⊢
      linarith only [ih]

lemma timed_earn (hist : H.G.History x P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (i) :
    2 * (integrate L (fun A => d.time k A i) + integrate L (fun A => d.accrual A i)
        - integrate L (fun A => d.during k A i)) ≤
      integrate L (fun A => d.raw k A i) := by
  induction hist with
  | done => simp [integrate]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := d.phase_earn (hk t) i
    rw [he] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    simp only [integrate,List.map_cons,List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

lemma one_group (hist : H.G.History x P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (i) {z : ℝ} (hz : 0 ≤ z)
    (ha : d.height L i ≤ z) (hu : ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ z) :
    2 * d.duration k L i + d.income L i - 2 * (z-d.height L i) ≤
      integrate L (fun A => d.raw k A i) := by
  have hh := d.timed_earn hist hs.covers hk i
  rw [duration_eq] at hh
  linarith only [hh,d.income_eq L i,d.witnessed hist hs ho hk i hz ha hu]

lemma mass_integral (L : List (Phase V E)) (f : Finset E → G → ℝ) :
    integrate L (fun A => ∑ i, d.mass i * f A i) =
      ∑ i, d.mass i * integrate L (fun A => f A i) := by
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,mul_sum,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
    exact congrArg (· + _) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

def T (k : Finset E → Finset V → D) (L : List (Phase V E)) :=
  ∑ i, d.mass i * d.duration k L i

/-- Ray rank accounting after restoring the true label identities.
z bounds the longest ray and the owner's height in each group. -/
theorem rank_bound (hist : H.G.History x P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (cost z : G → ℝ)
    (hz : ∀ i, 0 ≤ z i) (ha : ∀ i, d.height L i ≤ z i)
    (hu : ∀ i, ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ z i)
    (hc : ∀ i, ∃ Q, H.connects Q (d.tree i) ∧ price c Q ≤ cost i)
    {t₀ : ℝ} (ht : ∀ S, 2 * H.G.savedRank S L - price c S ≤ t₀) :
    2 * d.T k L - (∑ i, d.mass i * (cost i - d.income L i)) -
      2 * (∑ i, d.mass i * (z i-d.height L i)) ≤
      t₀/α + 5*α*d.T k L + 4*lam*H.widthTotal k L := by
  choose Q hQ hp using hc
  have hh := d.purchased hist hs hk Q cost hQ hp (fun s => ht _)
  have he := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (d.one_group hist hs ho hk i (hz i) (ha i) (hu i)) (d.nn i))
  unfold gain total at hh
  rw [d.mass_integral L (d.raw k),d.mass_integral L (d.time k)] at hh
  simp_rw [duration_eq] at hh
  unfold T
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,mul_left_comm] at hh he ⊢
  linarith only [he,hh]

end ForestBCR.Pruning.Run.Family
end
