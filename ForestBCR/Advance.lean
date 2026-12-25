import ForestBCR.Append

/-!
# Finite stopping and clipping

A single argument covers both stopping rules. At a cell where the
charge is clipped, test containment at the clipping point. Stability
then pays the clipped cost out of the same original cell.
-/
noncomputable section
namespace ForestBCR.Segments.Trace
open Network Finset Restoration
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {M : ℝ} {hist : G.History x P c L}
    {hm : 0 ≤ M} {d : Earlier G L r i J M} {q : Rule}

structure Test (hist : G.History x P c L) (hm : 0 ≤ M) (d : Earlier G L r i J M) (q : Rule) where
  l : ℝ
  scale : ℝ
  target : ℝ
  clip : ℝ
  pos : 0 < target

def follows (hist : G.History x P c L) (i : V) (Q : Finset (E ⊕ E))
    (y z : Sample G L r) (w : ℝ) :=
  (y.pt.along i = z.pt.along i ∧ y.pt.z = z.pt.z ∧ w = 0) ∨
    ∃ e ∈ Q, ∃ s t, ∃ hs : Blend s, ∃ ht : Blend t, s ≤ t ∧
      y = Sample.interior hist r (und e) (Subdivision.start_mem e hs) ∧
      z = Sample.interior hist r (und e) (Subdivision.start_mem e ht) ∧
      w = (t-s) * arcCost c e

def followsPath (f : Trace G c L r i) (hist : G.History x P c L) (Q : Finset (E ⊕ E)) :=
  ∀ j < f.n, follows hist i Q (f.p j) (f.p (j+1)) (f.length j)

theorem follows_push (f : Trace G c L r i) {Q} (hf : f.followsPath hist Q)
    {a w} (h : f.Step a w) (ha : follows hist i Q f.last a w) :
    (f.push h).followsPath hist Q := by
  intro j hj
  change j < f.n+1 at hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hs
  · simp only [push,le_refl,↓reduceIte,Nat.lt_irrefl,Nat.not_succ_le_self]
    exact ha
  · simp only [push,hs,hs.le,show j + 1 ≤ f.n from hs,↓reduceIte]
    exact hf j hs

namespace Test
variable (a : Test hist hm d q) (Q : Finset (E ⊕ E)) (f : Trace G c L r i)

def score := f.last.pt.along i + a.scale * f.paid hist hm d q

def Ready (b : ℝ) := f.followsPath hist Q ∧ a.score f ≤ a.target ∧
  min (f.paid hist hm d q) a.clip ≤ b

def Reached := a.score f = a.target ∧ (a.scale ≠ 0 ∨ a.target < G.phi L r i)

def Contains (a : Test hist hm d q) :=
  ∀ f : Trace G c L r i, a.score f ≤ a.target →
    f.paid hist hm d q ≤ a.clip → mem (i:=i) hist hm q f.last i a.l

def Through (y z : Sample G L r) (u : ℝ) :=
  0 ≤ u ∧ ∀ _ : a.Contains, ∀ (f : Trace G c L r i) (b : ℝ), a.Ready Q f b → f.last = y →
    ∃ g, a.Ready Q g (b + u) ∧ (a.Reached g ∨ g.last = z)

variable {a Q f} {y z w : Sample G L r} {u v b : ℝ}

theorem Through.ident (a : Test hist hm d q) (Q) (y) : a.Through Q y y 0 :=
  ⟨le_rfl,fun _ f _ hf he => ⟨f,by simpa using hf,Or.inr he⟩⟩

theorem Through.add (h : a.Through Q y z u) (k : a.Through Q z w v) :
    a.Through Q y w (u+v) := by
  refine ⟨add_nonneg h.1 k.1,fun ha f b hf he => ?_⟩
  obtain ⟨g,hg,h'|h'⟩ := h.2 ha f b hf he
  · exact ⟨g,⟨hg.1,hg.2.1,hg.2.2.trans (by linarith [k.1])⟩,Or.inl h'⟩
  rw [← add_assoc]
  exact k.2 ha g _ hg h'

theorem interpolate {j k l : ℝ} (hj : j ≤ l) (hk : l < k) :
    ∃ t, Blend t ∧ mix t j k = l := by
  have hh : 0 < k-j := sub_pos.mpr (hj.trans_lt hk)
  refine ⟨(l-j)/(k-j),⟨div_nonneg (sub_nonneg.mpr hj) hh.le,
    (div_le_one hh).mpr (by linarith)⟩,?_⟩
  unfold mix
  linarith only [div_mul_cancel₀ (l-j) hh.ne']

/-- A cell is interpolated at every fraction. If both endpoints of
any positive initial piece qualify, the entire cell budget is available. -/
def Interpolates (a : Test hist hm d q) (Q : Finset (E ⊕ E))
    (y z : Sample G L r) (u rate : ℝ) :=
  ∀ (f : Trace G c L r i), f.followsPath hist Q → f.last = y →
    ∀ t, Blend t → ∃ g : Trace G c L r i, g.followsPath hist Q ∧
      g.last.pt.along i = mix t (y.pt.along i) (z.pt.along i) ∧
      (t = 1 → g.last = z) ∧
      g.paid hist hm d q = f.paid hist hm d q + t*rate ∧
      (0 < t → mem (i:=i) hist hm q y i a.l → mem (i:=i) hist hm q g.last i a.l → rate ≤ u)

theorem Through.cell {rate : ℝ} (hn : 0 ≤ u) (hr : 0 ≤ rate)
    (hi : a.Interpolates Q y z u rate) :
    a.Through Q y z u := by
  refine ⟨hn,fun ha f b hf hy => ?_⟩
  let j := a.score f
  let k := z.pt.along i + a.scale * (f.paid hist hm d q + rate)
  have hs : j ≤ a.target := hf.2.1
  have hh : ∃ t, Blend t ∧ mix t j k ≤ a.target ∧
      ((mix t j k = a.target ∧ (a.scale ≠ 0 ∨ a.target < G.phi L r i)) ∨ t = 1) := by
    rcases le_or_gt k a.target with h|h
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simpa [mix] using h,Or.inr rfl⟩
    obtain ⟨t,ht,he⟩ := interpolate hs h
    refine ⟨t,ht,he.le,Or.inl ⟨he,?_⟩⟩
    by_cases hz : a.scale = 0
    · have h' : a.target < z.pt.along i := by simpa [k,hz] using h
      exact Or.inr (h'.trans_le (along_le hist _))
    exact Or.inl hz
  obtain ⟨t,ht,ht',hend⟩ := hh
  have key (s) (g : Trace G c L r i)
      (hp : g.last.pt.along i = mix s (y.pt.along i) (z.pt.along i))
      (hw : g.paid hist hm d q = f.paid hist hm d q + s*rate) :
      a.score g = mix s j k := by
    unfold score; rw [hp,hw]; unfold j k score; rw [hy]; unfold mix; ring
  obtain ⟨g,hg,hp,he,hw,hc⟩ := hi f hf.1 hy t ht
  have hh := key t g hp hw
  refine ⟨g,⟨hg,hh.le.trans ht',?_⟩,hend.imp (fun h => ⟨hh.trans h.1,h.2⟩) he⟩
  rw [hw]
  rcases le_or_gt a.clip (f.paid hist hm d q) with hl|hl
  · exact (min_le_right ..).trans ((min_eq_right hl ▸ hf.2.2 : a.clip ≤ b).trans
      (le_add_of_nonneg_right hn))
  have hb : f.paid hist hm d q ≤ b := by simpa [min_eq_left hl.le] using hf.2.2
  have hu : ∃ s, 0 ≤ s ∧ s ≤ t ∧
      min (f.paid hist hm d q + t*rate) a.clip = f.paid hist hm d q + s*rate := by
    rcases le_or_gt (f.paid hist hm d q + t*rate) a.clip with h|h
    · exact ⟨t,ht.1,le_rfl,min_eq_left h⟩
    obtain ⟨s,hs',hs''⟩ := interpolate hl.le h
    refine ⟨s*t,mul_nonneg hs'.1 ht.1,mul_le_of_le_one_left ht.1 hs'.2,?_⟩
    rw [min_eq_right h.le,← hs''];unfold mix;ring
  obtain ⟨s,hs₀,hst,hs₁⟩ := hu
  rw [hs₁]
  rcases hs₀.eq_or_lt with h|h
  · rw [← h,zero_mul,add_zero];exact hb.trans (le_add_of_nonneg_right hn)
  have hs₂ : Blend s := ⟨hs₀,hst.trans ht.2⟩
  obtain ⟨g',_,hp',_,hw',hc'⟩ := hi f hf.1 hy s hs₂
  have hl' : a.score g' ≤ a.target := by
    rw [key s g' hp' hw']
    unfold mix at ht' ⊢
    rcases le_total j k with h|h
    · linarith only [ht',mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]
    · linarith only [hs,mul_nonneg hs₀ (sub_nonneg.mpr h)]
  have hu' := hc' h (hy ▸ ha f hs hl.le) (ha g' hl' (by
    rw [hw',← hs₁];exact min_le_right ..))
  exact add_le_add hb ((mul_le_of_le_one_left hr hs₂.2).trans hu')

end Test
end ForestBCR.Segments.Trace
