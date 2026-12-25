import ForestBCR.FlowWalk

/-! # The greedy walk is a simple route for every nonzero supply -/
namespace ForestBCR.Flow
open Finset Routing ForestBCR.Poly
open scoped Classical
noncomputable section

section General
variable {V : Type} {E I : Type} [Fintype E] [Fintype I] 
  {a b : E → V} {s : I → V} {r : V} {f : E → ℕ} {d : I → ℕ}
  {π : V → ℤ}

def fed (b : E → V) (s : I → V) (f : E → ℕ) (d : I → ℕ) (v : V) :=
  (∃ i, 0 < d i ∧ s i = v) ∨ ∃ e, 0 < f e ∧ b e = v

theorem Supply.leaves (h : Supply a b r s f d π) {v : V} (hn : v ≠ r) (hv : fed b s f d v) :
    ∃ e, 0 < f e ∧ a e = v := by
  by_contra! hno
  have hh := h.eqn v hn
  have h0 (e : E) (u : e ∈ univ) : (if a e = v then (f e:ℤ) else 0) = 0 := by
    split
    next he => exact (congrArg Int.ofNat (Nat.eq_zero_of_not_pos fun h => hno e h he))
    exact rfl
  rw [sum_eq_zero h0] at hh
  have aux {A : Type} [Fintype A] (g : A → ℕ) (p : A → V) (j : A) :
      (if p j = v then (g j:ℤ) else 0) ≤ ∑ i, if p i = v then (g i:ℤ) else 0 :=
    single_le_sum (f:=fun i => if p i = v then (g i:ℤ) else 0)
      (fun i _ => by split <;> omega) (mem_univ j)
  have nn {A : Type} [Fintype A] (g : A → ℕ) (p : A → V) :
      0 ≤ ∑ i, if p i = v then (g i:ℤ) else 0 := sum_nonneg fun i _ => by split <;> omega
  rcases hv with ⟨i,hi,he⟩|⟨e,hi,he⟩
  · have := nn f b
    have := aux d s i
    rw [ite_eq_left he] at this
    omega
  · have := nn d s
    have := aux f b e
    rw [ite_eq_left he] at this
    omega

end General
variable {n : ℕ} {E I : Type} [Fintype E] [Fintype I] {l : Links} {w : Weights}
  {a b : E → Fin n} {s : I → Fin n} {r : Fin n} {f : E → ℕ} {d : I → ℕ}
  {π : Fin n → ℤ}

def picked (idx : E ≃ Fin l.length) (p : Mask) :=
  univ.filter (fun e => p.getD (idx e).val false = true)

theorem follow (idx : E ≃ Fin l.length)
    (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    (hw : ∀ i, w.getD (idx i).val 0 = f i)
    (h : Supply a b r s f d π) {j : I} (hj : 0 < d j) :
    let P := picked idx (walk n r.val l w (s j).val)
    Route a b r (s j) P ∧ ∀ e ∈ P, 0 < f e := by
  let z : StepIn := ((n,r.val),l,w)
  let above (v : Fin n) := univ.filter (fun u => π v < π u)
  have hg (e) (v : Fin n) :
      good l w v.val (idx e).val = true ↔ a e = v ∧ 0 < f e := by
    simp only [good,hl,hw,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]
  have aux (k : ℕ) (v : Fin n) (p : Mask) (hv : fed b s f d v) (hk : (above v).card < k) :
      ∃ P, Route a b r v P ∧ (∀ e ∈ P, 0 < f e ∧ π v ≤ π (a e)) ∧
        picked idx (((hop z)^[k] (v.val,p)).2) = picked idx p ∪ P := by
    induction k generalizing v p with
    | zero => omega
    | succ k ih =>
      by_cases he : v = r
      · subst v
        have hfix : hop z (r.val,p) = (r.val,p) := by simp [z,hop]
        exact ⟨∅,.stop,by simp,by rw [Function.iterate_fixed hfix,union_empty]⟩
      obtain ⟨u,hu,hu'⟩ := h.leaves he hv
      have hex : ((List.range l.length).find? (good l w v.val)).isSome = true :=
        List.find?_isSome.mpr ⟨_,List.mem_range.mpr (idx u).isLt,(hg u v).mpr ⟨hu',hu⟩⟩
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hex
      let e := idx.symm ⟨t,List.mem_range.mp (List.mem_of_find?_eq_some ht)⟩
      have hi : (idx e).val = t := by simp [e]
      have hgood := List.find?_some ht
      rw [← hi,hg] at hgood
      obtain ⟨ha,hpos⟩ := hgood
      have hlt : π v < π (b e) := ha ▸ h.inc e hpos
      have hh : (above (b e)).card < (above v).card := by
        apply card_lt_card
        refine ⟨fun y hy => mem_filter.mpr ⟨mem_univ _,hlt.trans (mem_filter.mp hy).2⟩,?_⟩
        exact fun hn => (lt_irrefl _ (mem_filter.mp
          (hn (mem_filter.mpr ⟨mem_univ (b e),hlt⟩))).2)
      let y := merge l.length p (seed l.length (idx e).val)
      have hh' : hop z (v.val,p) = ((b e).val,y) := by
        have hn : v.val ≠ r.val := mt Fin.ext he
        have ht' : nextArc l w v.val = (idx e).val := by simp [nextArc,ht,hi]
        simp only [hop,z,ht',hl,decide_eq_true_eq,ite_eq_right hn,Nat.min_eq_right (b e).isLt.le,y]
      have hy : picked idx y = insert e (picked idx p) := by
        ext u
        simp only [picked,mem_insert,mem_filter,mem_univ,true_and,y,merge,seed,
          List.map_range_eq_ofFn,List.getD_ofFn,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,
          Equiv.apply_eq_iff_eq,or_comm]
      obtain ⟨P,hP,hp,heq⟩ := ih (b e) y (.inr ⟨e,hpos,rfl⟩) (by omega)
      refine ⟨insert e P,?_,?_,?_⟩
      · rw [← ha]
        apply Route.cons hP (ha ▸ he)
        intro i hi hne
        have := (hp i hi).2
        rw [hne,ha] at this
        omega
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact ⟨hpos,ha ▸ le_rfl⟩
        · exact ⟨(hp i hi).1,hlt.le.trans (hp i hi).2⟩
      · rw [Function.iterate_succ_apply,hh',heq,hy,insert_union,union_insert]
  have hcard : (above (s j)).card < n := by
    apply lt_of_lt_of_eq _ (show (univ : Finset (Fin n)).card = n by simp)
    exact card_lt_card ⟨filter_subset _ _,fun h' => lt_irrefl _
      (mem_filter.mp (h' (mem_univ (s j)))).2⟩
  obtain ⟨P,hP,hp,heq⟩ := aux n (s j) [] (.inl ⟨j,hj,rfl⟩) hcard
  have hb : picked idx [] = ∅ := by ext;simp [picked]
  rw [hb,empty_union] at heq
  dsimp only [walk]
  rw [show picked idx _ = P from heq]
  exact ⟨hP,fun e he => (hp e he).1⟩

end
end ForestBCR.Flow
