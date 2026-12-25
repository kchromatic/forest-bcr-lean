import ForestBCR.LocationOwners
/-!
Selector offsets. The right-closed graph convention is immaterial for
midpoint selectors. If the selected position is strictly short of the
root, one normalized interval contains it, with a possible equality
only at the lower end. A selector avoiding all endpoints removes that
last equality.
-/
noncomputable section
namespace ForestBCR.Pruning.Run.Sheet.Mosaic
open Network Finset
open scoped Classical
variable {V E D R C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {P : Finset E} {r : R} {u : D × Bool}
    {k : Finset E → Finset V → D} {c : E → ℝ} {B : Finset ℝ} [Fintype C]
    {s : H.Sheet k L C} {i j : C} {l x : ℝ} (m : s.Mosaic B)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

include hist hs hk in
lemma offset_cover (r u) (hl : 0 < l) (ha : l ∈ B) (hb : Params.a*l ∈ B)
    (hx : 0 < x) (hx' : x < Params.ε)
    (hφ : (1+x)*l < H.G.phi L (H.root r) (H.loc u)) :
    ∃ i, m.Inside i r u l (Params.a*l) ∧ m.winLo i r u l ≤ x ∧ x < m.winHi i r u l := by
  have hh : l < (1+x)*l := by linarith [mul_pos hx hl]
  have hh' : (1+x)*l < Params.a*l := mul_lt_mul_of_pos_right (add_lt_add_right hx' _) hl
  obtain ⟨i,hi,h₁,h₂⟩ := m.cover hist hs hk r u (hl.trans hh).le hφ
  have he := (m.miss ha i u).resolve_left (hh.trans h₂).not_ge
  have hg := (m.miss hb i u).resolve_right (h₁.trans_lt hh').not_ge
  have hu : m.Inside i r u l (Params.a*l) :=
    ⟨hi,he.trans_lt (m.interior i u).1,(m.interior i u).2.trans_le hg⟩
  obtain ⟨hc,hd⟩ := m.window_eq hl hu
  refine ⟨i,hu,?_,?_⟩
  · rw [← hc] at h₁;exact le_of_add_le_add_left (le_of_mul_le_mul_right h₁ hl)
  · rw [← hd] at h₂;exact lt_of_add_lt_add_left (lt_of_mul_lt_mul_right h₂ hl.le)

lemma active (h₁ : m.winLo i r u l < x) (h₂ : x < m.winHi i r u l) :
    0 < l ∧ m.Inside i r u l (Params.a*l) := by
  by_contra hn
  rw [winLo,ite_eq_right hn] at h₁
  rw [winHi,ite_eq_right hn] at h₂
  exact h₂.not_ge h₁.le

lemma window_position (hl : 0 < l) (h : m.Inside i r u l (Params.a*l))
    (h₁ : m.winLo i r u l ≤ x) (h₂ : x ≤ m.winHi i r u l) :
    m.lo i u ≤ (1+x)*l ∧ (1+x)*l ≤ m.hi i u := by
  obtain ⟨ha,hb⟩ := m.window_eq hl h
  rw [← ha,← hb]
  exact ⟨mul_le_mul_of_nonneg_right (add_le_add_right h₁ _) hl.le,
    mul_le_mul_of_nonneg_right (add_le_add_right h₂ _) hl.le⟩

lemma unique_active (h₁ : m.winLo i r u l < x) (h₂ : x < m.winHi i r u l)
    (h₃ : m.winLo j r u l < x) (h₄ : x < m.winHi j r u l)
    (hd : DisjointLevels (fun i => m.winLo i r u l) (fun i => m.winHi i r u l)) : i = j := by
  by_contra hn
  exact (hd i j hn (h₁.trans h₂) (h₃.trans h₄)).elim
    ((h₃.trans h₂).not_ge) ((h₁.trans h₄).not_ge)
end ForestBCR.Pruning.Run.Sheet.Mosaic
