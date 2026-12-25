import ForestBCR.PolyCoupleStage
import ForestBCR.RayAssembly

/-! # Exact sparse fibres of a finite matching -/
namespace ForestBCR.Poly.Couple.Coding
open Finset Ray Pruning
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] {d : Matching I U}
    {a : Coding d} {A : Finset (U × U)} {x y : U} {s : Nodes} {l : Groups}

theorem run (hl : a.Sound A l) (P : List (U × U)) (hn : P.Nodup)
    (hd : ∀ z ∈ P, z ∉ A)
    (hp : ∀ z ∈ P, 0 < flow d z.1 z.2)
    (ho : P.Pairwise (fun i j => height d j.2 ≤ height d i.2))
    (ha : ∀ z ∈ P, ∀ w ∈ A, height d z.2 ≤ height d w.2)
    (hc : ∀ z, 0 < flow d z.1 z.2 → z ∈ A ∨ z ∈ P) :
    a.Sound (A ∪ P.toFinset) (cascade l (P.map a.step)) := by
  induction P generalizing A l with
  | nil => simpa [cascade]
  | cons z P ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    have hu := hp _ List.mem_cons_self
    have h : Step d A x y := by
      refine ⟨hu,hd _ List.mem_cons_self,ha _ List.mem_cons_self,?_⟩
      intro v hv
      rcases hc (v,x) hv with hz|hz
      · exact hz
      have hh : height d y < height d x :=
        (d.support _ _ (pos_of_mul_pos_right hu (d.amount _))).2.2
      rcases List.mem_cons.mp hz with he|he
      · exact (hh.ne (congrArg (height d ∘ Prod.snd) he.symm)).elim
      exact (hh.not_ge (ho _ he)).elim
    have h' := update h hl
    have hh : A ∪ ((x,y)::P).toFinset = insert (x,y) A ∪ P.toFinset := by
      ext z;simp
    rw [hh]
    refine ih h' hn' ?_ (fun _ hz => hp _ (List.mem_cons_of_mem _ hz)) ho' ?_ ?_
    · intro z hz h
      rcases mem_insert.mp h with rfl|h
      · exact hn hz
      exact hd z (List.mem_cons_of_mem _ hz) h
    · intro z hz w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ho _ hz
      exact ha _ (List.mem_cons_of_mem _ hz) w hw
    intro z hz
    rcases hc z hz with h|h
    · exact Or.inl (mem_insert_of_mem h)
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl (mem_insert_self ..)
    exact Or.inr h

structure Realizes (a : Coding d) (l : Groups) : Prop where
  pos : ∀ g ∈ l, 0 < g.2
  good : ∀ g ∈ l, d.Valid (a.members g.1)
  live : ∀ g ∈ l, ∀ i ∈ g.1, ∃ u, 0 < d.mass u ∧ a.name u = i
  marginal : ∀ u, ∑ i : Fin l.length with u ∈ a.members (l.get i).1,
    a.unit * (l.get i).2 = d.mass u

theorem done (hl : a.Sound A l) (hc : ∀ x y, 0 < flow d x y → (x,y) ∈ A) :
    a.Realizes l := by
  refine ⟨hl.pos,fun g hg => (hl.good _ hg).valid,fun g hg => (hl.good _ hg).live,?_⟩
  intro u
  have he : due d A u = d.mass u := by
    unfold due
    split
    · rfl
    next ht =>
      rw [← d.balance _ ht]
      exact sum_congr rfl fun z _ => by
        rcases (show 0 ≤ flow d z u from mul_nonneg (d.amount z) (d.nn _ _)).eq_or_lt with he|he
        · change part d A z u = flow d z u
          simp [part,← he]
        exact ite_eq_left (hc z u he)
  rw [← he,← hl.one,eval]
  conv_rhs => rhs;arg 1; arg 2; rw [← List.ofFn_get l]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,has,mul_ite,mul_one,mul_zero,
    ← sum_filter,mul_sum]

theorem complete (a : Coding d) (T : List U) (P : List (U × U))
    (ht : ∀ x, x ∈ T ↔ d.terminal x ∧ 0 < d.mass x) (ht' : T.Nodup)
    (hp : ∀ z, z ∈ P ↔ 0 < flow d z.1 z.2) (hn : P.Nodup)
    (ho : P.Pairwise (fun i j => height d j.2 ≤ height d i.2)) :
    a.Realizes (cascade (T.map a.beginGroup) (P.map a.step)) := by
  refine done (run (a.start ht ht') P hn (by simp) (fun z => (hp z).mp) ho (by simp)
    (fun z hz => Or.inr ((hp z).mpr hz))) ?_
  exact fun x y h => mem_union_right _ (List.mem_toFinset.mpr ((hp (x,y)).mpr h))

variable {V E D R T J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype T] [LinearOrder J]
    {H : Run V E D R} {b : Window.Lists H.G H.root H.x}
    {L : List (Network.Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {S : Finset (D × Bool)}

def fibres (p : H.Plan b k L S v I U) {a : Coding p.d} (h : a.Realizes l) :
    p.Fibres (Fin l.length) where
  members i := a.members (l.get i).1
  mass i := a.unit * (l.get i).2
  pos i := mul_pos a.pos (Nat.cast_pos.mpr (h.pos _ (List.get_mem l i)))
  valid i := h.good _ (List.get_mem l i)
  marginal := h.marginal

end
end ForestBCR.Poly.Couple.Coding
