import ForestBCR.ParentLinks
import ForestBCR.PortTransfer

/-! # Keeping a prefix without losing any of its parent offers -/
noncomputable section
namespace ForestBCR.Pruning.Run.Traffic
open Network Finset Restoration Params Segments ForestBCR.Window
open scoped Classical
variable {V E D R J T C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
variable (d : H.Traffic k L c S v)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (m : s.Mosaic d.grid) {i : C} {t : T} {e : E ⊕ E}

omit [Fintype J]

variable {x θ : ℝ} (hz : d.Chosen hist hs ho hk m x θ)

def Keep (x θ : ℝ) (t : T) (p : ℝ → V) (w : ℝ) :=
  funds c w (fun u N => H.holder N (d.loc t) = H.G.part N (p u) ∧
    ∀ f ∈ d.offers hist hs ho hk m x θ t, H.G.part N (f u) = H.G.part N (p u))

include hz
theorem keepTo {p : ℝ → V} {w : ℝ} (h : link H.G c w (site (H.loc (d.loc t))) p)
    (hp : ∀ j ∈ d.requests hist hs ho hk m x t,
      link H.G c (w - d.atTime m θ t j) (d.contact m θ t j) p) :
    d.Keep hist hs ho hk m x θ t p w := by
  have hh := (d.ordered_parent hist hs ho hk m hz t).portion hist.cost_nonneg
    (l:=0) (a:=site (H.loc (d.loc t))) (by simpa using d.from_start hist hs ho hk m hz t)
    hp (by simpa using h)
  rw [sub_zero] at hh
  refine hh.modify le_rfl fun u N hn => ⟨hn.1,?_⟩
  rintro _ ⟨j,hj,rfl⟩;exact hn.2 _ hj

theorem keep_all (t : T) :
    d.Keep hist hs ho hk m x θ t (d.visit t).last.paint (d.visit t).cost := by
  apply d.keepTo hist hs ho hk m hz _ (d.to_end hist hs ho hk m hz t)
  have he := (d.visit t).steps.walk
  rw [(d.visit t).first] at he
  exact he

theorem keep_hit (hθ : 0 ≤ θ)
    (ha : (d.children hist hs ho hk m).Active x i t)
    (he : (d.children hist hs ho hk m).hit i t = some e) :
    d.Keep hist hs ho hk m x θ t (d.paint t e ((1+θ)*(v.v t).l))
      (d.time m i t ((1+θ)*(v.v t).l)) := by
  have h := hz _ _ _ ha he
  apply d.keepTo hist hs ho hk m hz (d.before m h).1
  intro j hj
  obtain ⟨hl,_,h₁,h₂⟩ := d.position_parent hist hs ho hk m hz j hj
  have hc := ((d.hit hist hs ho hk m).mp he).1
  exact d.links m hl h (h₂.trans hc.2.2.1).le
    (h₁.trans (le_mul_of_one_le_left (v.v t).pos.le (by linarith)))

/-- For a missed child request there is no need to continue into the
jump. Connecting all earlier offers and the start is sufficient. -/
theorem keep_failed (hθ : 0 ≤ θ) (ht : (v.v t).full) :
    d.Keep hist hs ho hk m x θ t (site (H.loc (d.loc t))) ((1+θ)*(v.v t).l + (v.v t).v) := by
  have hu := d.ordered_parent hist hs ho hk m hz t
  have hh (j) (hj : j ∈ d.requests hist hs ho hk m x t) :
      d.atTime m θ t j ≤ (1+θ)*(v.v t).l + (v.v t).v := by
    obtain ⟨h,_,hl,_⟩ := d.position_parent hist hs ho hk m hz j hj
    exact ((d.after m h).2 ht).trans (add_le_add (hl.trans
      (le_mul_of_one_le_left (v.v t).pos.le (by linarith))) le_rfl)
  have hn := add_nonneg (mul_nonneg (add_nonneg zero_le_one hθ) (v.v t).pos.le) (d.nn t)
  have hf := hu.whole hist.cost_nonneg (d.from_start hist hs ho hk m hz t) hh hn
  refine hf.modify le_rfl fun u N h => ⟨rfl,?_⟩
  rintro _ ⟨j,hj,rfl⟩;exact (h _ hj).symm

def Absent (x : ℝ) (t : T) := ∀ i, (d.children hist hs ho hk m).Active x i t →
    ¬ (d.marks hist hs ho hk m).present i t

theorem finish (hθ : 0 ≤ θ)
    (hd : ∀ t, (v.v t).full → d.Absent hist hs ho hk m x t →
      (d.visit t).last.paint = site (H.root (d.row t)) ∧
      (d.visit t).cost ≤ (1+θ)*(v.v t).l + (v.v t).v) (t : T) :
    ∃ p w, w ≤ (if (v.v t).full then (1+θ)*(v.v t).l + (v.v t).v else B'*(v.v t).l) ∧
      d.Keep hist hs ho hk m x θ t p w ∧
      ((v.v t).full → d.Absent hist hs ho hk m x t → p = site (H.root (d.row t))) ∧
      ∀ i e, (d.children hist hs ho hk m).Active x i t →
        (d.children hist hs ho hk m).hit i t = some e →
        p = d.paint t e ((1+θ)*(v.v t).l) := by
  by_cases h : ∃ i e, (d.children hist hs ho hk m).Active x i t ∧
      (d.children hist hs ho hk m).hit i t = some e
  · obtain ⟨i,e,hi,he⟩ := h
    have hf := ((d.hit hist hs ho hk m).mp he).1.1
    rw [ite_eq_left hf]
    refine ⟨_,_,(d.after m (hz i t e hi he)).2 hf,
      d.keep_hit hist hs ho hk m hz hθ hi he,fun _ hn => ?_,?_⟩
    · exact (hn i hi (Or.inl (by simp [he]))).elim
    intro j e' hj he'
    obtain rfl := (d.children hist hs ho hk m).only_one x hi hj rfl
    obtain rfl := Option.some.inj (he.symm.trans he')
    rfl
  have hu (p : ℝ → V) : ∀ i e, (d.children hist hs ho hk m).Active x i t →
      (d.children hist hs ho hk m).hit i t = some e → p = d.paint t e ((1+θ)*(v.v t).l) :=
    fun i e ha he => (h ⟨i,e,ha,he⟩).elim
  by_cases hf : (v.v t).full
  · rw [ite_eq_left hf]
    by_cases hn : d.Absent hist hs ho hk m x t
    · exact ⟨_,_,(hd t hf hn).2,d.keep_all hist hs ho hk m hz t,fun _ _ => (hd t hf hn).1,hu _⟩
    exact ⟨_,_,le_rfl,d.keep_failed hist hs ho hk m hz hθ hf,fun _ h => (hn h).elim,hu _⟩
  rw [ite_eq_right hf]
  exact ⟨_,_,(d.visit t).short hf,d.keep_all hist hs ho hk m hz t,fun h => (hf h).elim,hu _⟩

end ForestBCR.Pruning.Run.Traffic
