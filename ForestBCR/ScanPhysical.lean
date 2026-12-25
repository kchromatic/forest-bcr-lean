import ForestBCR.ScanMasks

/-!
# A shortest-path realization of every retained shortcut link

Each retained link is replaced at the common threshold by an actual
computed path. Rejections are left for the branch tests. This fixes
the entire physical base network uniquely from the scan, the rounded
sample locations and the list of earlier label locations.
-/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Segments Shortcut Shortcut.Data Deletion.Spine
open scoped Classical
attribute [local instance 5000] klassSpine
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
    (w : RatPoint m k n)
    {J : Type} [LinearOrder J] {I : Finset J} {d : Shortcut.Data J}
    {x : ℕ} {es : List (Action J)}
    (p : ℕ → ℝ → Fin n) (loc : J → Fin n)

def route (u v : Fin n) := edges m (spoke (request G c w) u.val v.val)

def spine (d : Shortcut.Data J) (t : ℝ) : List (Action J) → Finset (Fin m)
  | [] => ∅
  | .keep y :: es => route G c w (p y t) (p (y+1) t) ∪ spine d t es
  | .jump j y :: es =>
    (route G c w (p y t) (loc j) ∪ route G c w (p (d.last j) t) (loc j)) ∪ spine d t es
  | .reject _ _ :: es => spine d t es

lemma canonical {b : ℝ} {a z : ℝ → Fin n} (hc : ∀ i, 0 ≤ c i)
    (h : Segments.link G (realWeights c) b a z) :
    funds (realWeights c) b (fun t N => N = route G c w (a t) (z t) ∧
      G.part N (a t) = G.part N (z t)) := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,fun T hT hs => ?_⟩
  obtain ⟨N,hn,hN⟩ := h T hT hs
  have hh t ht := spoke_correct G c w hc (hN t ht)
  refine ⟨fun t => route G c w (a t) (z t),?_,fun t ht => ⟨rfl,(hh t ht).1⟩⟩
  exact le_trans (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hh t ht).2
    (Selection.Levels.width_nn (hT.2 t ht).1.le _)) hn

variable (f : d.Geometry)

theorem branches (hc : ∀ e, 0 ≤ c e) (hf : f.physical p loc G (realWeights c)) (h : d.Legal x I es) :
    ∃ (q : J → ℝ → Fin n) (g : J → ℝ), (∑ j ∈ Shortcut.Data.labels es, g j) = (es.map f.link).sum ∧
      (∀ j ∈ Shortcut.Data.labels es, Segments.link G (realWeights c) (g j) (site (loc j)) (q j)) ∧
      funds (realWeights c) (es.map f.cost).sum (fun t N => N = spine G c w p loc d t es ∧ ∀ j ∈ Shortcut.Data.labels es,
        G.part N (q j t) = G.part N (p x t)) := by
  have hc' (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
  induction h with
  | finish =>
    exact ⟨fun _ => p 0,fun _ => 0,by simp [Shortcut.Data.labels],by simp [Shortcut.Data.labels],
      funds.base ∅ (by simp [ForestBCR.price]) (by simp [Shortcut.Data.labels,spine])⟩
  | @keep x I es hx _ _ ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    refine ⟨q,g,by simpa [Geometry.link,Shortcut.Data.labels] using hg,hl,?_⟩
    refine funds.join hc' (canonical G c w hc (hf.1 x hx)) hf' (by simp [Geometry.cost]) ?_
    rintro t S T ⟨rfl,hs⟩ ⟨rfl,ht⟩
    refine ⟨rfl,fun j hj => ?_⟩
    exact (enlarge (ht j hj) subset_union_right).trans (enlarge hs.symm subset_union_left)
  | @jump x I es j _ hj he ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    have hn : j ∉ Shortcut.Data.labels es := fun h => notMem_erase _ _ (he.subset h)
    have hh := hf.2 j x hj
    let r (i : J) := if i = j then site (loc j) else q i
    refine ⟨r,fun i => if i = j then 0 else g i,?_,?_,?_⟩
    · rw [Shortcut.Data.labels,sum_insert hn]
      simp only [ite_true,zero_add,List.map_cons,List.sum_cons,Geometry.link]
      exact (sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi hn)).trans hg
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [r,ite_true]
        exact funds.base ∅ (by simp [ForestBCR.price]) (fun _ _ _ => rfl)
      simpa only [r,ite_eq_right (ne_of_mem_of_not_mem hi hn)] using hl i hi
    have hb := funds.join hc' (canonical G c w hc hh.1) (canonical G c w hc hh.2.symm) le_rfl (z:=fun t S =>
      S = route G c w (p x t) (loc j) ∪ route G c w (p (d.last j) t) (loc j) ∧
      G.part S (loc j) = G.part S (p x t) ∧ G.part S (p (d.last j) t) = G.part S (p x t))
      (fun _ _ _ ha hb => ⟨by rw [ha.1,hb.1];rfl,enlarge ha.2.symm subset_union_left,
        (enlarge hb.2 subset_union_right).trans (enlarge ha.2.symm subset_union_left)⟩)
    refine funds.join hc' hb hf' (by simp [Geometry.cost]) ?_
    rintro t S T ⟨rfl,hs⟩ ⟨rfl,ht⟩
    refine ⟨rfl,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · rw [show r i = site (loc i) from ite_eq_left rfl]
      exact enlarge hs.1 subset_union_left
    rw [show r i = q i from ite_eq_right (ne_of_mem_of_not_mem hi hn)]
    exact (enlarge (ht i hi) subset_union_right).trans (enlarge hs.2 subset_union_left)
  | @reject x I es j _ hj he ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    have hn : j ∉ Shortcut.Data.labels es := fun h => notMem_erase _ _ (he.subset h)
    let r (i : J) := if i = j then p x else q i
    refine ⟨r,fun i => if i = j then f.distance j x else g i,?_,?_,?_⟩
    · rw [Shortcut.Data.labels,sum_insert hn]
      simp only [ite_true,List.map_cons,List.sum_cons,Geometry.link]
      exact congrArg (_ + ·) ((sum_congr rfl fun i hi =>
        ite_eq_right (ne_of_mem_of_not_mem hi hn)).trans hg)
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [r,ite_true];exact (hf.2 _ _ hj).1.symm
      simpa only [r,ite_eq_right (ne_of_mem_of_not_mem hi hn)] using hl i hi
    refine hf'.modify (by simp [Geometry.cost]) ?_
    rintro t S ⟨rfl,hs⟩
    refine ⟨rfl,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · simp [r]
    rw [show r i = q i from ite_eq_right (ne_of_mem_of_not_mem hi hn)]
    exact hs i hi


theorem realize (hc : ∀ e, 0 ≤ c e) (hf : f.physical p loc G (realWeights c)) (h : d.Legal x I es)
    {u : Fin n} (hu : p x = site u) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ View G (realWeights c) u loc (Shortcut.Data.labels es) ((es.map f.cost).sum + (es.map f.link).sum) (spine G c w p loc d t es) := by
  obtain ⟨q,g,hg,hl,hf'⟩ := branches G c w p loc f hc hf h
  have hh (j) (hj : j ∈ Shortcut.Data.labels es) :
      funds (realWeights c) (g j) (fun t S => G.part S (loc j) = G.part S (q j t)) := hl _ hj
  have hb : ∀ {b : ℝ} {a : ℝ → Finset (Fin m) → Prop}, funds (realWeights c) b a →
      funds (realWeights c) b (fun t S => 0 < t ∧ t ≤ 1 ∧ a t S) := by
    rintro b a ⟨S,hS,h⟩
    refine ⟨S,hS,fun T hT hs => ?_⟩
    obtain ⟨F,hF,hf⟩ := h T hT hs
    exact ⟨F,hF,fun t ht => ⟨(hT.2 t ht).1,(hT.2 t ht).2,hf t ht⟩⟩
  obtain ⟨t,B,N,⟨ht,ht',he,hB⟩,hN,hp⟩ := same_threshold (Q:=fun j t S => G.part S (loc j) = G.part S (q j t))
    (hb hf') hh
  subst B
  rw [hg] at hp
  rw [hu] at hB
  refine ⟨t,ht,ht',N,fun i hi => ?_,hp⟩
  exact (enlarge (hN i hi) subset_union_right).trans (enlarge (hB i hi) subset_union_left)


end ForestBCR.Poly.Scan
end
