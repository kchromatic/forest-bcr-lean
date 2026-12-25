import ForestBCR.Shortcut

/-!
# The two restoration regions

The geometry used in the scan is isolated here. For an earlier label j
the two routes coincide from their first meeting. A projected coordinate
on the current route is expressed relative to the potential of j so that
the coordinate of that meeting on both routes is m. The data below specify
the elementary inequalities for this projection and for the physical
distance. From these, the full and partial tests are proved uniformly for
all contacts, including boundary points.
-/

noncomputable section
namespace ForestBCR.Restoration
open Params

/-- Coordinates relative to j. The quantity r is the drop in potential
from j to the projection on the current label's route. -/
structure Contact (m : ℝ) where
  proj : ℝ
  off : ℝ
  dist : ℝ
  r : ℝ
  proj_nn : 0 ≤ proj
  off_nn : 0 ≤ off
  metric : proj + off ≤ dist
  r_lower : proj - off ≤ r
  r_upper : r ≤ max m proj
  before : proj < m → r = m

namespace Contact

variable {l m : ℝ} (x z : Contact m)

def drop : ℝ := x.proj - x.off
def offset (l : ℝ) : ℝ := a - x.drop / l

def Partial (γ l : ℝ) : Prop :=
  x.proj + γ * x.off ≤ l ∧ x.dist + x.off ≤ B' * l

def Full (l : ℝ) : Prop :=
  x.proj ≤ a * l ∧ x.dist ≤ b * l + x.drop

theorem partial_project {γ : ℝ} (hγ : 0 < γ) (hm : l ≤ m) (hx : x.Partial γ l) :
    x.r = m := by
  rcases lt_or_ge x.proj m with hb | ha
  · exact x.before hb
  have hoff : x.off = 0 := by
    refine le_antisymm ?_ x.off_nn
    exact nonpos_of_mul_nonpos_right (by linarith only [hm, ha, hx.1]) hγ
  have he : x.proj = m := by linarith only [hm, ha, hx.1, congrArg (γ * ·) hoff, mul_zero γ]
  have hr := x.r_upper
  rw [he, max_self] at hr
  linarith only [hr, x.r_lower, he, hoff]

theorem partial_jump {γ : ℝ} (hγ : 0 < γ) (hm : l ≤ m)
    (hx : x.Partial γ l) (hz : z.Partial γ l) :
    x.dist ≤ B' * l ∧
    x.dist + z.dist ≤ z.drop - x.drop + (2 * B' + 1) * l ∧
    max (z.r - x.r) 0 ≤ 0 * l := by
  refine ⟨by linarith only [hx.2, x.off_nn], ?_, ?_⟩
  · unfold drop
    linarith only [hx.1, hx.2, hz.2, z.proj_nn, x.off_nn, mul_nonneg hγ.le x.off_nn]
  · rw [x.partial_project hγ hm hx, z.partial_project hγ hm hz]
    simp

theorem offset_nonneg (hl : 0 < l) (hx : x.Full l) : 0 ≤ x.offset l := by
  unfold offset
  exact sub_nonneg.mpr ((div_le_iff₀ hl).mpr (by unfold drop; linarith only [hx.1, x.off_nn]))

theorem offset_mul (hl : 0 < l) : x.offset l * l = a * l - x.drop := by
  unfold offset
  rw [sub_mul, div_mul_cancel₀ _ hl.ne']

theorem full_dist (hl : 0 < l) (hx : x.Full l) : x.dist ≤ (β - x.offset l) * l := by
  rw [sub_mul, x.offset_mul hl]
  unfold β
  linarith only [hx.2]

theorem full_misses (hl : 0 < l) (hm : l ≤ m) (hx : x.Full l) (hz : z.Full l) :
    max (z.r - x.r) 0 ≤ min (x.offset l) cap * l := by
  have hnn : 0 ≤ min (x.offset l) cap * l :=
    mul_nonneg (le_min (x.offset_nonneg hl hx) (by norm_num [cap, ε, b])) hl.le
  refine max_le ?_ hnn
  rcases lt_or_ge (a * l) m with hlt | hle
  · rw [z.before (hz.1.trans_lt hlt), x.before (hx.1.trans_lt hlt), sub_self]
    exact hnn
  have hzr : z.r ≤ a * l := z.r_upper.trans (max_le hle hz.1)
  have hxr : (1 - b / 2) * l ≤ x.r := by
    rcases lt_or_ge x.proj m with h | h
    · rw [x.before h]
      norm_num [b]
      linarith only [hm, hl]
    · have hdist := hx.2
      unfold drop at hdist
      linarith only [x.metric, hdist, hm, h, x.r_lower]
  rw [min_mul_of_nonneg _ _ hl.le]
  refine le_min ?_ ?_
  · rw [x.offset_mul hl]
    unfold drop
    linarith only [hzr, x.r_lower]
  · unfold a at hzr
    unfold cap
    linarith only [hzr,hxr]

theorem full_jump (hl : 0 < l) (hm : l ≤ m) (hx : x.Full l) (hz : z.Full l) :
    x.dist ≤ (β - x.offset l) * l ∧
    x.dist + z.dist ≤ z.drop - x.drop + 2 * (β - x.offset l) * l ∧
    max (z.r - x.r) 0 ≤ min (x.offset l) cap * l := by
  refine ⟨x.full_dist hl hx, ?_, x.full_misses z hl hm hx hz⟩
  rw [mul_assoc, sub_mul, x.offset_mul hl]
  unfold β
  linarith only [hx.2, hz.2]

end Contact


/-- A pricing rule and an associated region, shared by all earlier labels
of one row in one scan. -/
structure Rule where
  discount : ℝ
  penalty : ℝ
  bonus : ℝ
  member : ∀ {m : ℝ}, Contact m → ℝ → Prop
  distance : ∀ {m : ℝ}, Contact m → ℝ → ℝ
  extra : ∀ {m : ℝ}, Contact m → ℝ → ℝ
  missed : ∀ {m : ℝ}, Contact m → ℝ → ℝ
  discount_pos : 0 < discount
  discount_lt : discount < 1
  penalty_nn : 0 ≤ penalty
  bonus_nn : 0 ≤ bonus
  check : ∀ {m l} (x : Contact m), 0 < l → member x l →
    discount * ((1+bonus)*extra x l + penalty*missed x l - bonus*A) ≤
      (1-discount)*bonus*(A-distance x l)
  jump : ∀ {m l} (x z : Contact m), 0 < l → l ≤ m → member x l → member z l →
    x.dist ≤ distance x l * l ∧
    x.dist + z.dist ≤ z.drop - x.drop + extra x l * l ∧
    max (z.r - x.r) 0 ≤ missed x l * l

/-- The factor on the off-route distance, positive even when many labels
cover one segment. -/
def γ (N : ℕ) : ℝ := (1-pT)^N

theorem γ_pos (N : ℕ) : 0 < γ N :=
  pow_pos (by norm_num [pT_eq]) _

def firstRule (N : ℕ) : Rule where
  discount := pT
  penalty := 0
  bonus := B' - 1
  member x l := x.Partial (γ N) l
  distance _ _ := B'
  extra _ _ := 2 * B' + 1
  missed _ _ := 0
  discount_pos := by norm_num [pT_eq]
  discount_lt := by norm_num [pT_eq]
  penalty_nn := le_rfl
  bonus_nn := by norm_num [B']
  check := by
    intro m l x _ _
    simpa only [zero_mul, add_zero] using partial_local.le
  jump := fun x z _ hm hx hz => x.partial_jump z (γ_pos N) hm hx hz

def secondRule : Rule where
  discount := pF
  penalty := k
  bonus := ζ
  member x l := x.Full l
  distance x l := β - x.offset l
  extra x l := 2 * (β - x.offset l)
  missed x l := min (x.offset l) cap
  discount_pos := by norm_num [pF_eq]
  discount_lt := by norm_num [pF_eq]
  penalty_nn := by norm_num [k_eq]
  bonus_nn := by norm_num [ζ_eq]
  check := fun x _ _ => full_local (x.offset _)
  jump := fun x z hl hm hx hz => x.full_jump z hl hm hx hz

variable {J : Type*}

/-- A subdivided raw path, with coordinates in the different routes' frames
synchronized through their differences. Distances are physical, potential
drops and projected increments are shared with the price tree. -/
structure Prefix (J : Type*) where
  n : ℕ
  height : ℕ → ℝ
  source : ℕ → ℝ
  length : ℕ → ℝ
  dur : J → ℝ
  meet : J → ℝ
  pos : ∀ j, 0 < dur j
  early : ∀ j, dur j ≤ meet j
  c : ∀ j, ℕ → Contact (meet j)
  height_diff : ∀ j t u, (c j u).drop - (c j t).drop = height t - height u
  source_diff : ∀ j t u, (c j u).r - (c j t).r = source u - source t
  lipschitz : ∀ t, t < n → height t - height (t+1) ≤ length t

namespace Prefix
open scoped Classical
variable (f : Prefix J) (r : Rule)

/-- The last marked vertex, defaulting to zero when there is no contact. -/
def last (j : J) : ℕ :=
  (insert 0 ((Finset.range (f.n+1)).filter (fun t => r.member (f.c j t) (f.dur j)))).max'
    (Finset.insert_nonempty _ _)

theorem last_contact (j : J) {t : ℕ} (ht : t < f.last r j) :
    f.last r j ≤ f.n ∧ r.member (f.c j (f.last r j)) (f.dur j) := by
  let S := (Finset.range (f.n+1)).filter (fun u => r.member (f.c j u) (f.dur j))
  have hl : f.last r j ∈ insert 0 S := Finset.max'_mem _ _
  have hs := Finset.mem_of_mem_insert_of_ne hl (Nat.ne_of_gt ((Nat.zero_le t).trans_lt ht))
  obtain ⟨hn,hm⟩ := Finset.mem_filter.mp hs
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hn), hm⟩

theorem le_last (j : J) {t : ℕ} (ht : t ≤ f.n)
    (hc : r.member (f.c j t) (f.dur j)) : t ≤ f.last r j := by
  refine Finset.le_max' _ t (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht), hc⟩

/-- Within each affine piece all region inequalities are affine, so both
endpoints suffice for coverage. Isolated contacts can still be inspected. -/
def data : Shortcut.Data J where
  n := f.n
  raw t := f.length t - (f.height t - f.height (t+1))
  last := f.last r
  cover j t := r.member (f.c j t) (f.dur j) ∧ r.member (f.c j (t+1)) (f.dur j)
  eligible j t := r.member (f.c j t) (f.dur j) ∧ t < f.last r j
  cover_contact j _ ht hc := ⟨hc.1, f.le_last r j ht hc.2⟩
  later j _ hc := ⟨hc.2, (f.last_contact r j hc.2).1⟩
  raw_nonneg t ht := sub_nonneg.mpr (f.lipschitz t ht)
  dur := f.dur
  dur_nonneg j := (f.pos j).le
  C j t := r.distance (f.c j t) (f.dur j)
  E j t := r.extra (f.c j t) (f.dur j)
  I j t := r.missed (f.c j t) (f.dur j)
  A := A
  p := r.discount
  k := r.penalty
  z := r.bonus
  p_pos := r.discount_pos
  p_lt := r.discount_lt
  k_nonneg := r.penalty_nn
  z_nonneg := r.bonus_nn
  test j t hc := r.check (f.c j t) (f.pos j) hc.1

def geom : (f.data r).Geometry where
  height := f.height
  coord := f.source
  segment := f.length
  distance j t := (f.c j t).dist
  cost_eq _ _ := (add_sub_cancel _ _).symm
  at_contact j t hc :=
    (r.jump (f.c j t) (f.c j (f.last r j)) (f.pos j) (f.early j)
      hc.1 (f.last_contact r j hc.2).2).1
  jump_cost := by
    intro j t hc
    have hu := (r.jump (f.c j t) (f.c j (f.last r j)) (f.pos j) (f.early j)
      hc.1 (f.last_contact r j hc.2).2).2.1
    rw [f.height_diff] at hu
    exact hu
  projected := by
    intro j t hc
    have hu := (r.jump (f.c j t) (f.c j (f.last r j)) (f.pos j) (f.early j)
      hc.1 (f.last_contact r j hc.2).2).2.2
    rw [f.source_diff] at hu
    exact hu


open Finset

def rawCost : ℝ := ∑ t ∈ range f.n, f.length t
def drop : ℝ := f.height 0 - f.height f.n
def discounted (V : Finset J) : ℝ := (f.data r).W 0 V

theorem raw_sum :
    ∑ t ∈ range f.n, (f.data r).raw t = f.rawCost - f.drop := by
  simp only [data, rawCost, drop]
  rw [sum_sub_distrib, sum_range_sub']

theorem discounted_nonneg (V : Finset J) : 0 ≤ f.discounted r V := by
  unfold discounted Shortcut.Data.W
  exact sum_nonneg fun t ht => by
    rw [ite_eq_left (Nat.zero_le _)]
    exact (f.data r).piece_nonneg _ (mem_range.mp ht)

/-- Every discount multiplier is at least the factor obtained by
charging every one of the N labels on every segment. -/
theorem first_lower {V : Finset J} {N : ℕ} (hV : V.card ≤ N) :
    γ N * (f.rawCost - f.drop) ≤ f.discounted (firstRule N) V := by
  let d := f.data (firstRule N)
  have h₀ : 0 ≤ 1 - pT := by norm_num [pT_eq]
  have h₁ : 1 - pT ≤ 1 := by norm_num [pT_eq]
  rw [← f.raw_sum (firstRule N), mul_sum]
  apply sum_le_sum
  intro t ht
  rw [ite_eq_left (Nat.zero_le _)]
  change γ N * d.raw t ≤ (∏ j ∈ V, d.factor t j) * d.raw t
  apply mul_le_mul_of_nonneg_right _ (d.raw_nonneg t (mem_range.mp ht))
  calc
    γ N ≤ (1-pT)^V.card := pow_le_pow_of_le_one h₀ h₁ hV
    _ = ∏ _j ∈ V, (1-pT) := by rw [prod_const]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => h₀)
      intro j _
      unfold Shortcut.Data.factor
      split
      · exact le_rfl
      · exact h₁

variable [LinearOrder J]

def cost (V : Finset J) : ℝ := (((f.data r).run V).map (f.geom r).cost).sum
def lost (V : Finset J) : ℝ := (((f.data r).run V).map (f.geom r).lost).sum

def Packed (V : Finset J) : Prop :=
  A * ∑ j ∈ Shortcut.Data.labels ((f.data r).run V), f.dur j ≤
    f.cost r V + (((f.data r).run V).map (f.geom r).link).sum

theorem run_bound {V : Finset J} (hp : f.Packed r V) :
    f.cost r V + r.penalty * f.lost r V ≤ (1+r.bonus)*(f.drop + f.discounted r V) :=
  (f.geom r).restored V hp

theorem lost_nonneg (V : Finset J) : 0 ≤ f.lost r V := by
  apply List.sum_nonneg
  intro u hu
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
  cases e <;> simp [Shortcut.Data.Geometry.lost]

theorem first_no_miss (V : Finset J) (N : ℕ) : f.lost (firstRule N) V = 0 := by
  let d := f.data (firstRule N)
  have hm := (f.geom (firstRule N)).missed (d.legal_run V)
  have hzero : ∀ e, d.misses e = 0 := by
    intro e
    cases e <;> simp [d, Shortcut.Data.misses, data, firstRule]
  have he : ((d.run V).map d.misses).sum = 0 :=
    List.sum_eq_zero (fun u hu => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
      exact hzero e)
  exact le_antisymm (hm.trans_eq he) (f.lost_nonneg _ V)

theorem first_bound {V : Finset J} {N : ℕ} (hp : f.Packed (firstRule N) V) :
    f.cost (firstRule N) V ≤ B' * (f.drop + f.discounted (firstRule N) V) := by
  have hh := f.run_bound _ hp
  change _ + 0 * _ ≤ (1 + (B' - 1)) * _ at hh
  simpa only [zero_mul, add_zero, add_sub_cancel] using hh

theorem second_bound {V : Finset J} (hp : f.Packed secondRule V) :
    f.cost secondRule V - f.drop + k * f.lost secondRule V ≤
      ζ * f.drop + (1 + ζ) * f.discounted secondRule V := by
  have hh := f.run_bound _ hp
  change _ + k * _ ≤ (1+ζ) * _ at hh
  linarith only [hh]

end Prefix

end ForestBCR.Restoration
end
