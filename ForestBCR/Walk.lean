import ForestBCR.Tile

/-! # From a single cell to an arbitrary raw path -/
noncomputable section
namespace ForestBCR.Subdivision
open Selection.Levels Network Finset Segments Params Restoration
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {s t M : ℝ} {e : E ⊕ E}
    {hist : G.History x P c L} {hm : 0 ≤ M} {d : Trace.Earlier G L r i J M} {q : Rule}
    {a : Trace.Test hist hm d q} {Q : Finset (E ⊕ E)} {z : Partition}

theorem connect {y u : Sample G L r} (h : link G c 0 y.paint u.paint)
    (hz : y.pt.z = u.pt.z) (hp : y.pt.along i = u.pt.along i) :
    a.Through Q y u 0 := by
  refine ⟨le_rfl,fun _ f b hf hy => ?_⟩
  have hs : f.Step u 0 := by constructor <;> rw [hy] <;> [exact h;simp [hz]]
  refine ⟨f.push hs,⟨f.follows_push hf.1 hs (Or.inl ⟨hy ▸ hp,hy ▸ hz,rfl⟩),?_⟩,
    Or.inr (f.push_last hs)⟩
  have hh : (f.push hs).paid hist hm d q = f.paid hist hm d q := by
    rw [Trace.push_paid,hy,hz];ring
  unfold Trace.Test.score
  rw [hh,Trace.push_last,← hp,← hy,add_zero]
  exact hf.2

theorem Partition.chain (z : Partition) {f : ℝ → ℝ} (A : ℝ → ℝ → ℝ → Prop)
    (ha : A 0 0 0)
    (hc : ∀ t ∈ z.ticks, ∀ b, A 0 (z.lo t) b → A 0 t (b + f t)) :
    A 0 1 (∑ t ∈ z.ticks, f t) := by
  suffices hh : ∀ S : Finset ℝ, S ⊆ z.ticks →
      (∀ u ∈ S, ∀ v ∈ z.ticks, v < u → v ∈ S) →
      A 0 (highest S) (∑ u ∈ S, f u) by
    have hu : highest z.ticks = 1 := by
      exact le_antisymm (highest_le zero_le_one fun t ht => (z.valid t (mem_filter.mp ht).1).2)
        (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨z.ends.2,zero_lt_one⟩)))
    simpa [hu] using hh z.ticks Subset.rfl (fun _ _ _ h _ => h)
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _ _; simpa [highest] using ha
  | insert t S ht ih =>
    intro hsub hl
    have hm := hsub (mem_insert_self t S)
    have h₀ := (mem_filter.mp hm).2
    have h₁ : highest (insert t S) = t :=
      le_antisymm (highest_le h₀.le fun x hx => (mem_insert.mp hx).elim
        (fun h => h.le) (fun h => (ht _ h).le))
        (le_max' _ _ (mem_insert_of_mem (mem_insert_self ..)))
    have h₂ : highest S = z.lo t := by
      apply le_antisymm
      · apply highest_le (z.valid _ (z.left hm).1).1
        intro u hu
        exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
          ⟨(mem_filter.mp (hsub (mem_insert_of_mem hu))).1,ht u hu⟩))
      · apply highest_le (le_max' _ _ (mem_insert_self ..))
        intro u hu
        obtain ⟨hm',hlt⟩ := mem_filter.mp hu
        rcases (z.valid _ hm').1.eq_or_lt with he|h
        · exact he.symm.le.trans (le_max' _ _ (mem_insert_self ..))
        exact le_max' _ _ (mem_insert_of_mem (mem_of_mem_insert_of_ne
          (hl _ (mem_insert_self ..) _ (mem_filter.mpr ⟨hm',h⟩) hlt) hlt.ne))
    rw [h₁,sum_insert (fun h => lt_irrefl _ (ht t h)),add_comm]
    apply hc t hm
    rw [← h₂]
    exact ih ((subset_insert ..).trans hsub) fun u hu v hv h =>
      mem_of_mem_insert_of_ne (hl _ (mem_insert_of_mem hu) _ hv h) (h.trans (ht _ hu)).ne

def charge (a : Trace.Test hist hm d q) (e : E ⊕ E) (z : Partition) :=
  ∑ t ∈ z.ticks, bill a e z t

theorem edge (he : e ∈ Q) (hg : ∀ t ∈ z.ticks, Good a e z t) :
    a.Through Q (Sample.vertex hist r (G.src e)) (Sample.vertex hist r (G.dst e)) (charge a e z) := by
  have h₀ : Blend 0 := ⟨le_rfl,zero_le_one⟩
  have h₁ : Blend 1 := ⟨zero_le_one,le_rfl⟩
  let A (_s t u : ℝ) := ∀ ht : Blend t, a.Through Q (point hist r e h₀) (point hist r e ht) u
  have hh : A 0 1 (charge a e z) := by
    apply z.chain A (fun _ => Trace.Test.Through.ident ..)
    intro t ht b h ht'
    exact (h (z.valid _ (z.left ht).1)).add (traverse he (hg t ht) ht _ ht')
  have ha := point_ends hist r e 0 h₀ (Or.inl rfl) i
  have hb := point_ends hist r e 1 h₁ (Or.inr rfl) i
  simp only [one_ne_zero,↓reduceIte] at ha hb
  have hu := (connect (a:=a) (Q:=Q) ha.1.symm ha.2.1.symm ha.2.2.symm).add (hh h₁)
  simpa only [zero_add,add_zero] using hu.add (connect hb.1 hb.2.1 hb.2.2)

variable {Z : E ⊕ E → Partition} {v : V} {B : Finset (E ⊕ E)}

theorem route (h : Routing.Route G.src G.dst r v B) (hQ : B ⊆ Q)
    (hg : ∀ e, ∀ t ∈ (Z e).ticks, Good a e (Z e) t) :
    a.Through Q (Sample.vertex hist r v) (Sample.vertex hist r r)
      (∑ e ∈ B, charge a e (Z e)) := by
  induction h with
  | stop => rw [sum_empty]; exact Trace.Test.Through.ident ..
  | @cons e P tail _ hf ih =>
    have hn : e ∉ P := fun h => hf e h rfl
    let : DecidableEq (E ⊕ E) := Classical.typeDecidableEq _
    erw [sum_insert hn]
    exact (edge (hQ (mem_insert_self ..)) (hg e)).add (ih ((subset_insert ..).trans hQ))

theorem stop (ha : a.Contains) (h : Routing.Route G.src G.dst r i Q)
    (hg : ∀ e, ∀ t ∈ (Z e).ticks, Good a e (Z e) t) :
    ∃ f, a.Ready Q f (∑ e ∈ Q, charge a e (Z e)) ∧ (a.Reached f ∨
      f.last = Sample.vertex hist r r) := by
  have hf : a.Ready Q (Trace.beginAt hist r i) 0 :=
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,by
      simp only [Trace.Test.score,Trace.along_start,Trace.paid_start,mul_zero,add_zero];exact a.pos.le,
      (min_le_left ..).trans (Trace.paid_start ..).le⟩
  simpa only [zero_add] using (route h Subset.rfl hg).2 ha _ _ hf rfl

end ForestBCR.Subdivision
