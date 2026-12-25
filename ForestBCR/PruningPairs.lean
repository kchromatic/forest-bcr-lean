import ForestBCR.PruningPrice
import ForestBCR.Degree

/-!
Signatures and eligible arms along a finite history of parts.
Times are inspection indices. A completed history may be extended
constantly beyond the last inspection. Arms are actual components
of monotonically increasing sets of merged edges.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset
open scoped Classical

variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]

/-- Data from the first run, independent of the second completion.
The threshold for owner mass is kept separate from the rule for
the existence of the row certificates. -/
structure Run (V E D R : Type) [Fintype V] [Fintype E] [Fintype R] where
  G : Network V E D
  root : R → V
  x : Point E D R
  valid : G.Valid root x
  edges : ℕ → Finset E
  grow : Monotone edges
  active : ℕ → Finset V → Prop
  acts : ∀ t U, U ∈ G.parts (edges t) → G.separates U → active t U
  inactive : ∀ t U, U ∈ G.parts (edges t) → ¬active t U →
    ∑ r, G.load (fun e => x.fwd r e + x.rev r e) U ≤ 7/5
  ends : ∃ t, ∀ U ∈ G.parts (edges t), ¬active t U
  owner : D → ℝ

namespace Run
variable (H : Run V E D R)

def tip (i : D) (b : Bool) : V := if b then H.G.second i else H.G.first i

def block (t : ℕ) (u : V) := H.G.part (H.edges t) u
def part (t : ℕ) (S : Finset V) := S ∈ H.G.parts (H.edges t)
def live (t : ℕ) (i : D) := H.block t (H.G.first i) ≠ H.block t (H.G.second i)
def arm (t : ℕ) (i : D) (S : Finset V) := ∃ b, H.block t (H.tip i b) = S
def outside (t : ℕ) (i j : D) := ∀ S, H.arm t i S → ¬H.arm t j S
def q (r : R) (S : Finset V) := H.G.load (fun e => H.x.fwd r e + H.x.rev r e) S
def tv (i j : D) := ∑ r, max (H.x.p i r - H.x.p j r) 0

def arc (r : R) : E ⊕ E → ℝ := Sum.elim (H.x.fwd r) (H.x.rev r)
def tail : E ⊕ E → V := Sum.elim H.G.left H.G.right
def head : E ⊕ E → V := Sum.elim H.G.right H.G.left

lemma arc_nonneg (r : R) (e) : 0 ≤ H.arc r e := by
  cases e with
  | inl e => exact H.valid.fwd r e
  | inr e => exact H.valid.rev r e

lemma exit_eq (r : R) (S : Finset V) :
    outgoing H.tail H.head (H.arc r) S = H.G.outgoing (H.x.fwd r) (H.x.rev r) S := by
  rw [outgoing, Fintype.sum_sum_type, Network.outgoing, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hu : H.G.left e ∈ S <;> by_cases hv : H.G.right e ∈ S <;>
    simp [tail,head,arc,leaves,hu,hv]

lemma boundary_load (z : E ⊕ E → ℝ) (S : Finset V) :
    boundary H.tail H.head z S = H.G.load (fun e => z (.inl e) + z (.inr e)) S := by
  rw [boundary, Fintype.sum_sum_type, Network.load, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hu : H.G.left e ∈ S <;> by_cases hv : H.G.right e ∈ S <;>
    simp [tail,head,Network.crosses,splits,crosses,leaves,hu,hv]

lemma boundary_eq_q (r : R) (S : Finset V) :
    boundary H.tail H.head (H.arc r) S = H.q r S := H.boundary_load _ _

variable {H} {s t : ℕ} {S T : Finset V} {i j : D} {u v : V}

lemma directed (r : R) (hr : H.root r ∉ S) {b : Bool} (hv : H.tip i b ∈ S) :
    H.x.p i r ≤ outgoing H.tail H.head (H.arc r) S := by
  rw [exit_eq]
  exact H.valid.cut r i S hr (by cases b <;> simp [tip] at hv <;>
    first | exact Or.inl hv | exact Or.inr hv)

lemma endpoint_load (r : R) {b : Bool}
    (h : ¬(H.tip i b ∈ S ↔ H.root r ∈ S)) : H.x.p i r ≤ H.q r S := by
  by_cases hr : H.root r ∈ S
  · have hs : H.tip i b ∈ Sᶜ := mem_compl.mpr (fun hm => h (iff_of_true hm hr))
    have hh := directed (H:=H) r (by simpa) hs
    apply hh.trans
    rw [← boundary_eq_q]
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_right _ (H.arc_nonneg r e)
    by_cases h1 : H.tail e ∈ S <;> by_cases h2 : H.head e ∈ S <;>
      simp [crosses, leaves, h1, h2]
  · have hs : H.tip i b ∈ S := by by_contra hn; exact h (iff_of_false hn hr)
    rw [← boundary_eq_q, boundary_eq]
    exact (directed r hr hs).trans (le_add_of_nonneg_right (outgoing_nonneg (H.arc_nonneg _) _ _ _))

lemma part_block (H : Run V E D R) (t : ℕ) (v : V) : H.part t (H.block t v) :=
  H.G.mem_parts _ _

lemma self (H : Run V E D R) (t : ℕ) (v : V) : v ∈ H.block t v := H.G.self_part _ _

lemma part.mem (h : H.part t S) (v) : v ∈ S ↔ H.block t v = S :=
  Network.mem_part_iff_eq h v

lemma arm.part (h : H.arm t i S) : H.part t S := by
  obtain ⟨b,rfl⟩ := h
  exact H.part_block _ _

lemma block_move (h : s ≤ t) (hu : H.block s u = H.block s v) :
    H.block t u = H.block t v :=
  Network.part_eq (Network.part_grow (H.grow h) v ((H.part_block s v).mem u |>.mpr hu))

lemma part.grow (hu : H.part s S) (hv : H.part t T) (h : s ≤ t) (hu' : u ∈ S) (hv' : u ∈ T) :
    S ⊆ T := by
  rw [← (hu.mem _).mp hu', ← (hv.mem _).mp hv']
  exact Network.part_grow (H.grow h) _

lemma part.together (hu : H.part s S) (hv : H.part t T) (h : s ≤ t) (hu' : u ∈ S) (hv' : v ∈ S) :
    u ∈ T ↔ v ∈ T := ⟨fun hm => hu.grow hv h hu' hm hv',fun hm => hu.grow hv h hv' hm hu'⟩

lemma live.earlier (hj : H.live t j) (h : s ≤ t) : H.live s j :=
  fun he => hj (block_move h he)

lemma live.split (hi : H.live t i) (ha : H.arm t i S) :
    splits S (H.G.first i) (H.G.second i) := by
  have hp := ha.part
  obtain ⟨b,hb⟩ := ha
  rw [splits, hp.mem, hp.mem, ← hb]
  unfold live at hi
  cases b <;> simp [tip,hi,Ne.symm hi]

lemma live.acts (hi : H.live t i) (b : Bool) :
    H.active t (H.block t (H.tip i b)) :=
  H.acts _ _ (H.part_block _ _) ⟨i,hi.split ⟨b,rfl⟩⟩

lemma live.q (hi : H.live t i) (ha : H.arm t i S) (r : R) : H.x.p i r ≤ H.q r S :=
  H.valid.row S i (hi.split ha) r

lemma dead (hn : ¬ H.live t i) (a b : Bool) : H.block t (H.tip i a) = H.block t (H.tip i b) := by
  have he : H.block t (H.G.first i) = H.block t (H.G.second i) := not_not.mp hn
  cases a <;> cases b <;> simp [tip,he]

/-- Every arm of j is an arm of i. -/
def linked (H : Run V E D R) (t : ℕ) (j i : D) : Prop :=
  ∀ S, H.arm t j S → H.arm t i S

lemma linked.later (hk : H.linked s j i) (h : s ≤ t) : H.linked t j i := by
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,ha⟩ := hk _ ⟨b,rfl⟩
  exact ⟨a,block_move h ha⟩

lemma linked.live (hk : H.linked t j i) (hj : H.live t j) : H.live t i := by
  obtain ⟨b,hb⟩ := hk _ ⟨false,rfl⟩
  obtain ⟨a,ha⟩ := hk _ ⟨true,rfl⟩
  exact fun hn => hj (hb.symm.trans ((dead (H:=H) (t:=t) (i:=i) (fun h => h hn) b a).trans ha))

lemma linked.symm {d : D} (hd : H.linked s d i) (hl : H.live s d) : H.linked s i d := by
  intro A ha
  obtain ⟨b,hb⟩ := ha
  by_contra he
  obtain ⟨x,hx⟩ := hd _ ⟨false,rfl⟩
  obtain ⟨y,hy⟩ := hd _ ⟨true,rfl⟩
  have hxb : x ≠ b := fun heq => he ⟨false,hx.symm.trans (by rw [heq,hb])⟩
  have hyb : y ≠ b := fun heq => he ⟨true,hy.symm.trans (by rw [heq,hb])⟩
  have heq : x = y := by cases b <;> cases x <;> cases y <;> first | rfl | contradiction
  subst y
  exact hl (hx.symm.trans hy)

lemma arm.block_tip (h : H.arm t i S) : ∃ b, H.tip i b ∈ S := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b,H.self _ _⟩

lemma tv_le (hi : H.live s i) (hj : H.live s j) (ha : H.arm s i S)
    (hb : H.arm s j S) (hs : ∑ r, H.q r S ≤ 1 + 3/40) : H.tv i j ≤ 3/40 := by
  have he : H.tv i j + ∑ r, H.x.p j r ≤ ∑ r, H.q r S := by
    rw [tv, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith [hi.q ha r]) (sub_nonneg.mpr (hj.q hb r))
  rw [H.valid.mass] at he
  linarith

variable [LinearOrder D]

/-- An isolated pair with canonical representative i, passing all tests. -/
structure Good (H : Run V E D R) (t : ℕ) (i : D) : Prop where
  live : H.live t i
  isolated : ∀ j, H.live t j → ¬H.outside t i j → H.linked t j i ∧ i ≤ j
  slack : ∀ S, H.arm t i S → ∑ r, H.q r S ≤ 1 + 3/40
  threshold : 3/20 ≤ H.owner i
  far : ∀ j, H.live t j → H.outside t i j → 3/40 < H.tv i j

/-- If the earlier representative touches the later pair when it is
still live, the two representatives are identical. -/
lemma Good.agree (hi : H.Good s i) (hj : H.Good t j)
    (h : s ≤ t) (hil : H.live t i) (hne : ¬H.outside t j i) : i = j := by
  obtain ⟨hl,hji⟩ := hj.isolated _ hil hne
  have ha : H.arm t i (H.block t (H.tip i false)) := ⟨false,rfl⟩
  have hb := hl _ ha
  have hn : ¬H.outside s i j :=
    fun he => (hi.far _ (hj.live.earlier h) he).not_ge
      (tv_le hil hj.live ha hb (hj.slack _ hb))
  exact le_antisymm (hi.isolated _ (hj.live.earlier h) hn).2 hji

/-- A common separated demand implies a common representative. -/
lemma Good.same_rep (hi : H.Good s i) (hj : H.Good t j)
    (h : s ≤ t) {k : D} (hk : H.live t k)
    (hsk : ¬H.outside s i k) (htk : ¬H.outside t j k) : i = j := by
  have hki := (hi.isolated k (hk.earlier h) hsk).1.later h
  have hkj := (hj.isolated k hk htk).1
  have ha : H.arm t k (H.block t (H.tip k false)) := ⟨false,rfl⟩
  exact hi.agree hj h (hki.live hk) (fun he => he _ (hkj _ ha) (hki _ ha))

/-- The list of crossing demands agrees at both inspections. -/
lemma Good.signatures (hi : H.Good s i) (hj : H.Good t j)
    (h : s ≤ t) {k : D} (hk : H.live t k)
    (hsk : ¬H.outside s i k) (htk : ¬H.outside t j k) (d : D) :
    (H.live s d ∧ ¬H.outside s i d) ↔ (H.live t d ∧ ¬H.outside t j d) := by
  have he := hi.same_rep hj h hk hsk htk
  subst j
  constructor
  · rintro ⟨hl,hn⟩
    have hc := (hi.isolated _ hl hn).1.later h
    have hrev := (hi.isolated _ hl hn).1.symm hl
    exact ⟨(hrev.later h).live hj.live,fun ho => ho _ (hc _ ⟨true,rfl⟩) ⟨true,rfl⟩⟩
  · rintro ⟨hl,hn⟩
    have hc := (hj.isolated _ hl hn).1
    have ha : H.arm t d (H.block t (H.tip d false)) := ⟨false,rfl⟩
    have hb := hc _ ha
    exact ⟨hl.earlier h,fun he => (hi.far _ (hl.earlier h) he).not_ge
      (tv_le hj.live hl hb ha (hj.slack _ hb))⟩

/-- The eligibility comparison uses every exterior demand. -/
structure Eligible (H : Run V E D R) (r : R) (t : ℕ) (i : D) (S : Finset V) : Prop where
  good : H.Good t i
  arm : H.arm t i S
  pos : 0 < H.x.p i r
  dominates : ∀ j, H.live t j → H.outside t i j → 5/4 * H.x.p j r ≤ H.x.p i r
  small : H.q r S < 5/4 * H.x.p i r

variable {r : R}

lemma Good.exterior (hi : H.Good s i) (hj : H.Good t j)
    (h : s ≤ t) (hd : i ≠ j) : H.outside s i j := by
  by_contra hn
  have hc := (hi.isolated _ (hj.live.earlier h) hn).1.later h
  have ha : H.arm t j (H.block t (H.tip j false)) := ⟨false,rfl⟩
  exact hd (hi.agree hj h (hc.live hj.live) (fun he => he _ ha (hc _ ha)))

/-- An earlier eligible arm has the same side as the root across
every later eligible arm of a different representative. -/
lemma Eligible.nesting (hi : H.Eligible r s i S) (hj : H.Eligible r t j T)
    (h : s ≤ t) (hd : i ≠ j) (hu : u ∈ S) : u ∈ T ↔ H.root r ∈ T := by
  have ht := hi.dominates j (hj.good.live.earlier h) (hi.good.exterior hj.good h hd)
  obtain ⟨b,hb⟩ := hi.arm.block_tip
  rw [hi.arm.part.together hj.arm.part h hu hb]
  by_contra he
  exact hj.small.not_ge (ht.trans (endpoint_load r he))

lemma Eligible.unique (hi : H.Eligible r t i S) (hj : H.Eligible r t j T) : i = j := by
  by_contra hd
  have h1 := hi.dominates j hj.good.live (hi.good.exterior hj.good le_rfl hd)
  have h2 := hj.dominates i hi.good.live (hj.good.exterior hi.good le_rfl (Ne.symm hd))
  linarith only [h1,h2,hi.pos]

end Run
end ForestBCR.Pruning
