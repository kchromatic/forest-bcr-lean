import ForestBCR.Stops
/-! # Exact shared subdivisions for finitely many piecewise-affine tests -/
noncomputable section
namespace ForestBCR.Subdivision
open Finset
open scoped Classical
abbrev Line := ℝ × ℝ
def val (f : Line) (t : ℝ) := f.1*t + f.2
def root (f : Line) := -f.2/f.1
def Gap (S : Finset ℝ) (a b : ℝ) :=
  ∀ t, a < t → t < b → t ∉ S

theorem Gap.sub {S T a b} (h : Gap S a b) (ht : T ⊆ S) : Gap T a b :=
  fun t hl hr hm => h t hl hr (ht hm)

variable {a b t : ℝ} {S T : Finset ℝ} {f g : ℝ → ℝ}

def Fixed (f : ℝ → ℝ) (a b : ℝ) := ∃ l : Line, ∀ t, a ≤ t → t ≤ b → f t = val l t

def PL (f : ℝ → ℝ) : Prop :=
  ∃ (S : Finset ℝ) (F : Finset Line), ∀ a b, Gap S a b →
    ∃ l ∈ F, ∀ t, a ≤ t → t ≤ b → f t = val l t

theorem PL.line (l : Line) : PL (val l) :=
  ⟨∅,{l},fun _ _ _ => ⟨l,mem_singleton_self _,fun _ _ _ => rfl⟩⟩

theorem PL.affine (m k : ℝ) : PL (fun t => m*t+k) := line (m,k)
theorem PL.const (c : ℝ) : PL (fun _ => c) := by simpa using affine 0 c
theorem PL.id : PL (fun t => t) := by simpa using affine 1 0

theorem PL.combine (hf : PL f) (hg : PL g) (op : ℝ → ℝ → ℝ)
    (fn : Line → Line → Line) (h : ∀ l m t, op (val l t) (val m t) = val (fn l m) t) :
    PL (fun t => op (f t) (g t)) := by
  obtain ⟨S,F,hf⟩ := hf
  obtain ⟨T,K,hg⟩ := hg
  refine ⟨S ∪ T,(F ×ˢ K).image (fun u => fn u.1 u.2),fun a b hab => ?_⟩
  obtain ⟨l,hl,he⟩ := hf a b (hab.sub subset_union_left)
  obtain ⟨m,hm,hd⟩ := hg a b (hab.sub subset_union_right)
  exact ⟨fn l m,mem_image.mpr ⟨(l,m),mem_product.mpr ⟨hl,hm⟩,rfl⟩,fun t ht ht' => by
    dsimp only;rw [he t ht ht',hd t ht ht'];exact h ..⟩

theorem PL.add (hf : PL f) (hg : PL g) : PL (fun t => f t + g t) :=
  hf.combine hg (· + ·) (· + ·) fun l m t => by simp [val,add_mul]; ring
theorem PL.sub (hf : PL f) (hg : PL g) : PL (fun t => f t - g t) :=
  hf.combine hg (· - ·) (· - ·) fun l m t => by simp [val,sub_mul]; ring
theorem PL.scale (k : ℝ) (hf : PL f) : PL (fun t => k*f t) :=
  hf.combine hf (fun a _ => k*a) (fun l _ => (k*l.1,k*l.2)) fun l m t => by
    simp [val]; ring

theorem no_zero (l : Line) (h : ¬(a < root l ∧ root l < b))
    (ha : a < t) (hb : t < b) (ht : val l t ≤ 0) :
    ∀ x, a ≤ x → x ≤ b → val l x ≤ 0 := by
  unfold val at *
  unfold root at h
  rcases lt_trichotomy l.1 0 with hn|hn|hp
  · intro x hx _
    have ht' : t ≥ -l.2 / l.1 := (div_le_iff_of_neg hn).mpr (by linarith)
    have h' : -l.2 / l.1 ≤ a := le_of_not_gt fun h' => h ⟨h',ht'.trans_lt hb⟩
    linarith only [(div_le_iff_of_neg hn).mp (h'.trans hx)]
  · intro y _ _;simpa [hn] using ht
  · intro x _ hx
    have ht' : t ≤ -l.2 / l.1 := (le_div_iff₀ hp).mpr (by linarith)
    have h' : b ≤ -l.2 / l.1 := le_of_not_gt fun h' => h ⟨ha.trans_le ht',h'⟩
    linarith only [(le_div_iff₀ hp).mp (hx.trans h')]

def Stable (Q : ℝ → Prop) (a b : ℝ) : Prop :=
  ∀ t, a < t → t < b → (Q t ↔ Q a ∧ Q b)

theorem PL.sign (hf : PL f) :
    ∃ S, ∀ a b, Gap S a b → Stable (fun t => f t ≤ 0) a b := by
  obtain ⟨S,F,hf⟩ := hf
  refine ⟨S ∪ F.image root,fun a b hab => ?_⟩
  obtain ⟨l,hl,he⟩ := hf a b (hab.sub subset_union_left)
  have hh : ¬(a < root l ∧ root l < b) :=
    fun h => hab _ h.1 h.2 (mem_union_right _ (mem_image_of_mem _ hl))
  intro t ha hb
  have he' := ha.le.trans hb.le
  dsimp only;rw [he a le_rfl he',he b he' le_rfl,he t ha.le hb.le]
  constructor
  · intro ht; have h := no_zero l hh ha hb ht
    exact ⟨h _ le_rfl he',h _ he' le_rfl⟩
  · rintro ⟨h₁,h₂⟩
    unfold val at *
    rcases le_total 0 l.1 with h|h
    · linarith only [mul_le_mul_of_nonneg_left hb.le h,h₂]
    · linarith only [mul_le_mul_of_nonpos_left ha.le h,h₁]

theorem PL.max (hf : PL f) (hg : PL g) : PL (fun t => Max.max (f t) (g t)) := by
  obtain ⟨S,hS⟩ := (hf.sub hg).sign
  obtain ⟨T,hT⟩ := (hg.sub hf).sign
  obtain ⟨U,F,hf⟩ := hf
  obtain ⟨V,K,hg⟩ := hg
  refine ⟨(S ∪ T) ∪ (U ∪ V),F ∪ K,fun a b h => ?_⟩
  obtain ⟨l,hl,he⟩ := hf a b ((h.sub subset_union_right).sub subset_union_left)
  obtain ⟨m,hm,hd⟩ := hg a b ((h.sub subset_union_right).sub subset_union_right)
  rcases lt_or_ge a b with hab|hab
  · let t := (a+b)/2
    have hl' : a < t := by unfold t;linarith
    have hr' : t < b := by unfold t;linarith
    rcases le_total (f t) (g t) with h'|h'
    · have hq := hS a b ((h.sub subset_union_left).sub subset_union_left)
      have hh := (hq t hl' hr').mp (sub_nonpos.mpr h')
      refine ⟨m,mem_union_right _ hm,fun x hx hy => ?_⟩
      have hv : f x - g x ≤ 0 := by
        rcases hx.eq_or_lt with rfl|hx
        · exact hh.1
        rcases hy.eq_or_lt with rfl|hy
        · exact hh.2
        exact (hq x hx hy).mpr hh
      dsimp only;rw [max_eq_right (sub_nonpos.mp hv),hd _ hx hy]
    · have hq := hT a b ((h.sub subset_union_left).sub subset_union_right)
      have hh := (hq t hl' hr').mp (sub_nonpos.mpr h')
      refine ⟨l,mem_union_left _ hl,fun x hx hy => ?_⟩
      have hv : g x - f x ≤ 0 := by
        rcases hx.eq_or_lt with rfl|hx
        · exact hh.1
        rcases hy.eq_or_lt with rfl|hy
        · exact hh.2
        exact (hq x hx hy).mpr hh
      dsimp only;rw [max_eq_left (sub_nonpos.mp hv),he _ hx hy]
  rcases le_total (f a) (g a) with h'|h'
  · refine ⟨m,mem_union_right _ hm,fun x hx hy => ?_⟩
    obtain rfl := le_antisymm hx (hy.trans hab)
    dsimp only;rw [max_eq_right h',hd _ hx hy]
  · refine ⟨l,mem_union_left _ hl,fun x hx hy => ?_⟩
    obtain rfl := le_antisymm hx (hy.trans hab)
    dsimp only;rw [max_eq_left h',he _ hx hy]

theorem PL.min (hf : PL f) (hg : PL g) : PL (fun t => Min.min (f t) (g t)) := by
  have hh := (hf.add hg).sub (hf.max hg)
  have he (t : ℝ) : f t + g t - Max.max (f t) (g t) = Min.min (f t) (g t) := by
    rcases le_total (f t) (g t) with h|h
    · rw [max_eq_right h,min_eq_left h];ring
    · rw [max_eq_left h,min_eq_right h];ring
  simpa only [he] using hh

theorem PL.comparison (hf : PL f) (hg : PL g) :
    ∃ S, ∀ a b, Gap S a b → Stable (fun t => f t ≤ g t) a b := by
  simpa only [sub_nonpos] using (hf.sub hg).sign

theorem Stable.and {p q : ℝ → Prop} (hp : Stable p a b) (hq : Stable q a b) :
    Stable (fun t => p t ∧ q t) a b := by
  intro t ht hb
  dsimp only;rw [hp t ht hb,hq t ht hb]
  tauto

end ForestBCR.Subdivision
