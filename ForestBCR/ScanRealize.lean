import ForestBCR.ScanPhysical

/-!
# Finite threshold masks include a valid shortcut test

Every real threshold in the geometric proof has exactly the same
painted positions as one of the enumerated rational thresholds. The
identity of the actual mask follows by induction on the legal scan.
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

variable {b : ℕ} {r : J ≃ Fin b} {l : Layout} {a : Input}

def paints (y : Anchor) (z : ℝ → Fin n) :=
  ∀ t : ℝ, (if t ≤ y.2.2 then y.2.1 else y.1) = (z t).val

structure Placement (r : J ≃ Fin b) (l : Layout) (p : ℕ → ℝ → Fin n) (loc : J → Fin n)
    (m : ℕ) : Prop where
  length : m < l.1.length
  anchors : ∀ i ≤ m, paints (anchor l i) (p i)
  labels : ∀ i, l.2.getD (r i).val 0 = (loc i).val

omit [LinearOrder J] in
lemma Placement.round {m : ℕ} (h : Placement r l p loc m) {t : ℝ} (ht : t ≤ 1) :
    ∃ z ∈ thresholds l, ∀ i ≤ m, locate l z i = (p i t).val := by
  let T := (thresholds l).toFinset.filter (fun y : ℚ => t ≤ y)
  have hn : T.Nonempty := ⟨1,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..),
    by simpa using ht⟩⟩
  let z := T.min' hn
  have hh : z ∈ T := min'_mem _ _
  refine ⟨z,List.mem_toFinset.mp (mem_filter.mp hh).1,fun i hi => ?_⟩
  have ha : anchor l i ∈ l.1 := by
    rw [anchor,List.getD_eq_getElem _ _ (hi.trans_lt h.length)]
    exact List.getElem_mem _
  have he : z ≤ (anchor l i).2.2 ↔ t ≤ (anchor l i).2.2 := by
    refine ⟨fun h => (mem_filter.mp hh).2.trans (Rat.cast_le.mpr h),fun h => min'_le _ _ ?_⟩
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,ha,rfl⟩)),h⟩
  simp only [locate,decide_eq_true_eq,he,h.anchors i hi t]

theorem physical_cons (l : Layout) (a : Input) (t : ℚ) (u : Test) (v : List Test) :
    edges m (physical (request G c w) l a t (u::v)) =
    edges m (single (request G c w) l a t u) ∪ edges m (physical (request G c w) l a t v) := by
  have hm : (request G c w).1.2.length = m := by simp [request,config]
  ext i
  simp only [physical,edges,hm,List.map_range_eq_ofFn,List.getD_ofFn,List.any_cons,
    Bool.or_eq_true,mem_filter,mem_union,mem_univ,true_and]

variable {p loc}
theorem physical_eq {t : ℝ} {z : ℚ} (ha : Describes r a d)
    (h : Placement r l p loc d.n) (hz : ∀ i ≤ d.n, locate l z i = (p i t).val)
    (he : d.Legal x I es) :
    edges m (physical (request G c w) l a z (es.map (encode r))) =
      spine G c w p loc d t es := by
  have hm : (request G c w).1.2.length = m := by simp [request,config]
  induction he with
  | finish =>
    ext i
    simp [physical,spine,hm,edges]
  | keep hx _ _ ih =>
    rw [List.map_cons,physical_cons,ih,spine]
    simp only [encode,single,decide_eq_true_eq,ite_true,hz _ hx.le,hz _ hx]
    rfl
  | @jump x I es j _ hj _ ih =>
    have hl := d.later j x hj
    rw [List.map_cons,physical_cons,ih,spine]
    simp only [encode,single,decide_eq_true_eq,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      ite_false,ite_true,Nat.add_sub_cancel,h.labels,ha.land_eq hj,hz _ hl.2,
      hz _ (hl.1.le.trans hl.2),hm,edges_merge]
    rfl
  | reject _ _ _ ih =>
    rw [List.map_cons,physical_cons,ih,spine]
    simp [encode,single]

theorem enumerated [Fintype J] {v : TraceData} {f : Restoration.Prefix J}
    (hv : DescribesProfile r v.1.2 f)
    (hs : pending r v.2.1 I) (h : Placement r v.2.2 p loc f.n)
    (hc : ∀ e, 0 ≤ c e)
    (hf : (f.geom (rule v.1.1 v.1.2.2.2.length)).physical p loc G (realWeights c))
    {u : Fin n} (hu : p 0 = site u) :
    let q := rule v.1.1 v.1.2.2.2.length
    let es := (f.data q).run I
    ∃ B ∈ masks (request G c w) v,
      View G (realWeights c) u loc (Shortcut.Data.labels es)
        ((es.map (f.geom q).cost).sum + (es.map (f.geom q).link).sum) (edges m B) := by
  intro q es
  have he := (f.data q).legal_run I
  obtain ⟨t,_,ht,hB⟩ := realize G c w p loc (f.geom q) hc hf he hu
  obtain ⟨z,hz,hz'⟩ := h.round p loc ht
  refine ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
  rw [compile_run hv v.1.1 hs,physical_eq G c w (compile_correct hv v.1.1) h hz' he]
  exact hB

end ForestBCR.Poly.Scan
end
