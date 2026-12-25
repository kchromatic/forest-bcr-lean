import ForestBCR.ChartStop
/-! # A prefix with an exact code and a charge certificate -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Restoration
open Scan (Anchor anchorEnc)
open scoped Classical
noncomputable section
variable {n m k : ℕ} {J : Type} [LinearOrder J]
  {G : Network (Fin n) (Fin m) (Fin k)} {L : List (Phase (Fin n) (Fin m))}
  {c x : Fin m → ℝ} {i r : Fin n} {P : Finset (Fin m)}
  {hist : G.History x P c L} {M : ℝ} {hm : 0 ≤ M} {d : Trace.Earlier G L r i J M} {q : Rule}
  {a : Trace.Test hist hm d q} {Q : Finset (Fin m ⊕ Fin m)} {l w : PathData}
  {f : Trace G c L r i} {y z u : Sample G L r} {s b v B : ℝ} {g : PathData → ℚ}

def Evaluates (a : Trace.Test hist hm d q) (g : PathData → ℚ) :=
  ∀ l f, Matches l f → (g l : ℝ) = a.score f - a.target

def Fits (a : Trace.Test hist hm d q) (l : PathData) :=
  ∀ f, Matches l f → a.score f ≤ a.target → f.paid hist hm d q ≤ a.clip →
    Trace.mem (i:=i) hist hm q f.last i a.l

def Checked (a : Trace.Test hist hm d q) (g : PathData → ℚ) (w : PathData) :=
  ∃ h : PathData → ℚ, (∀ l f, Matches l f → (h l : ℝ) = f.paid hist hm d q - a.clip) ∧
    (∀ l t, l ++ t = w → Fits a l) ∧
    (∀ l v t, l ++ v :: t = w → Fits a (test i.val g l v).2 ∧ Fits a (test i.val h l v).2)

def Along (a : Trace.Test hist hm d q) (Q : Finset (Fin m ⊕ Fin m)) (g : PathData → ℚ)
    (y z : Sample G L r) (v : ℝ) (w : PathData) :=
  0 ≤ v ∧ ∀ (l suffix : PathData) (f : Trace G c L r i) (b : ℝ),
    a.Ready Q f b → f.last = y → Matches l f → Checked a g (l ++ (w ++ suffix)) →
    ∃ h, a.Ready Q h (b+v) ∧
      ((a.Reached h ∧ Matches (pass i.val g l (w++suffix)) h) ∨
      (h.last = z ∧ Matches (l++w) h ∧
        pass i.val g l (w++suffix) = pass i.val g (l++w) suffix))

omit [LinearOrder J] in
theorem stay (a : Trace.Test hist hm d q) (Q g) (y) : Along a Q g y y 0 [] :=
  ⟨le_rfl,fun _ _ f _ hf he h _ => ⟨f,by simpa using hf,Or.inr (by simp [he,h])⟩⟩

omit [LinearOrder J] in
theorem Along.append {p : PathData} (h : Along a Q g y z v w) (k : Along a Q g z u s p) :
    Along a Q g y u (v+s) (w++p) := by
  refine ⟨add_nonneg h.1 k.1,fun l r f b hf he hm hcheck => ?_⟩
  rw [← add_assoc,List.append_assoc]
  rw [List.append_assoc w p r] at hcheck
  obtain ⟨f',hf',h'|⟨he',hm',ht⟩⟩ := h.2 l (p++r) f b hf he hm hcheck
  · exact ⟨f',⟨hf'.1,hf'.2.1,hf'.2.2.trans (le_add_of_nonneg_right k.1)⟩,Or.inl h'⟩
  rw [ht,← List.append_assoc l w p]
  exact k.2 (l++w) r _ _ hf' he' hm' (by rwa [List.append_assoc])

omit [LinearOrder J] in
theorem Evaluates.opened (h : Evaluates a g) (hl : Matches l f) :
    0 < g l ↔ a.target < a.score f := by
  rw [← Rat.cast_pos (K:=ℝ),h _ _ hl,sub_pos]

omit [LinearOrder J] in
theorem junction (h : Evaluates a g) {v : Anchor} (hAt : At v z)
    (hlink : link G c 0 y.paint z.paint)
    (hz : y.pt.z = z.pt.z) (hp : y.pt.along i = z.pt.along i) :
    Along a Q g y z 0 [(0,v)] := by
  refine ⟨le_rfl,fun l r f b hf hy hm _ => ?_⟩
  have hs : f.Step z 0 := by constructor <;> rw [hy] <;> [exact hlink;simp [hz]]
  have ha := hm.push hs hAt (v:=0) (by simp)
  have hh : (f.push hs).paid hist ‹0 ≤ M› d q = f.paid hist ‹0 ≤ M› d q := by
    rw [Trace.push_paid,hy,hz];ring
  have he : a.score (f.push hs) = a.score f := by
    rw [Trace.Test.score,hh,Trace.push_last,← hp,← hy];rfl
  have hle : a.score (f.push hs) ≤ a.target := he ▸ hf.2.1
  refine ⟨f.push hs,⟨f.follows_push hf.1 hs (Or.inl ⟨hy ▸ hp,hy ▸ hz,rfl⟩),hle,?_⟩,
    Or.inr ⟨f.push_last hs,ha,?_⟩⟩
  · rw [hh,add_zero];exact hf.2.2
  rw [List.singleton_append,pass_cons,ite_eq_right (mt (h.opened ha).mp (not_lt.mpr hle))]


end
end ForestBCR.Poly.Chart
