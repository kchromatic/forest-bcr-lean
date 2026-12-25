import ForestBCR.PolyCoupleBalance

/-! # Exact maintenance of atom and transfer marginals -/
namespace ForestBCR.Poly.Couple.Coding
open Finset Ray
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] {d : Matching I U}
    {a : Coding d} {A : Finset (U × U)} {x y : U} {s : Nodes} {l : Groups}

section
variable (h : Step d A x y)
include h

theorem single_change (hs : a.Good A s) (he : allowed (a.rule x y) s) (u : U) :
    a.has u (a.name y::s) = a.has u s + if u = y then 1 else 0 := by
  have hn : y ∉ a.members s := fun hy => (allowed_iff h hs).mp he |>.2 y hy rfl
  by_cases hu : u = y
  · subst u;rw [has,has,a.cons h.child];simp [hn]
  rw [has,has,a.cons h.child];simp [hu]

theorem pair_change (hs : a.Good A s) (he : allowed (a.rule x y) s)
    (v u : U) (hp : 0 < d.take v u) :
    a.both v u (a.name y::s) = a.both v u s + if (v,u) = (x,y) then 1 else 0 := by
  obtain ⟨hx,hf⟩ := (allowed_iff h hs).mp he
  have hn : y ∉ a.members s := fun hy => hf _ hy rfl
  rw [both,both,a.cons h.child]
  by_cases hu : u = y
  · subst u
    have hl := (d.support _ _ hp).2.1.trans (d.support _ _ h.take).2.1.symm
    have hm : v ∈ a.members s ↔ v = x := ⟨fun hv => hs.valid.1 hv hx hl,by rintro rfl;exact hx⟩
    have hv : v ≠ y := fun he => (d.support _ _ hp).2.2.ne (congrArg (d.height ∘ d.label) he.symm)
    simp only [mem_insert,hv,false_or,hm,true_or,hn,and_false,and_true,ite_false,zero_add,Prod.mk.injEq]
  by_cases hv : v = y
  · subst v
    have hn' : u ∉ a.members s := fun h' => by
      obtain ⟨z,hz⟩ := hs.known _ h' (d.support _ _ hp).1
      exact (d.support _ _ hp).2.2.not_ge (h.order _ hz)
    simp only [mem_insert,hu,hn',false_or,and_false,ite_false,Prod.mk.injEq,add_zero]
  simp only [mem_insert,hu,hv,false_or,and_false,ite_false,Prod.mk.injEq,add_zero]

theorem update (hl : a.Sound A l) :
    a.Sound (insert (x,y) A) (transfer l (a.step (x,y))) := by
  have hn := transfer_all (a.quota x y) (P:=a.Good (insert (x,y) A)) (e:=a.rule x y)
    hl.pos (fun g hg => retained (hl.good _ hg)) (fun g hg => extend h (hl.good _ hg))
  refine ⟨fun g hg => (hn g hg).1,fun g hg => (hn g hg).2,?_,?_⟩
  · intro u
    rw [step,transfer_eval (e:=a.rule x y) (b:=if u = y then 1 else 0) _
      (fun g hg he => single_change h (hl.good _ hg) he u),
      min_eq_left (fits h hl),mul_add,hl.one,← mul_assoc,a.amount,h.due_move,mul_comm (flow d x y)]
  intro v u hp
  rw [step,transfer_eval (e:=a.rule x y) (b:=if (v,u) = (x,y) then 1 else 0) _
    (fun g hg he => pair_change h (hl.good _ hg) he v u hp),
    min_eq_left (fits h hl),mul_add,hl.pair v u hp,← mul_assoc,a.amount,h.part_move,mul_comm (flow d x y)]

end

def beginGroup (a : Coding d) (x : U) : Group := ([a.name x],a.seed x)

variable (a) {T : List U}

theorem singleton {v : U} (hv : 0 < d.mass v) : a.members [a.name v] = {v} := by
  rw [a.cons hv,show a.members [] = ∅ by ext;simp,insert_empty_eq]

theorem singleton_eval (f : Nodes → ℝ) :
    eval (T.map a.beginGroup) f = (T.map fun z => (a.seed z:ℝ) * f [a.name z]).sum := by
  rw [eval,List.map_map];rfl

theorem start (ht : ∀ x, x ∈ T ↔ d.terminal x ∧ 0 < d.mass x) (hn : T.Nodup) :
    a.Sound ∅ (T.map a.beginGroup) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    have hp := ((ht x).mp hx).2
    rw [← a.seed_mass] at hp
    exact Nat.cast_pos.mp (pos_of_mul_pos_right hp a.pos.le)
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    obtain ⟨he,hp⟩ := (ht x).mp hx
    refine ⟨?_,?_,?_⟩
    · rw [beginGroup,a.singleton hp]
      exact ⟨by simp,x,mem_singleton_self _,he,by simp⟩
    · intro j hj
      exact ⟨x,hp,(List.mem_singleton.mp hj).symm⟩
    intro u hu hu'
    rw [beginGroup,a.singleton hp] at hu
    exact (hu' ((mem_singleton.mp hu).symm ▸ he)).elim
  · intro u
    rw [a.singleton_eval,← List.sum_toFinset _ hn]
    rw [mul_sum]
    have he (z) (hz : z ∈ T.toFinset) :
        a.unit * (a.seed z * a.has u [a.name z]) = if u = z then d.mass z else 0 := by
      rw [← mul_assoc,a.seed_mass,has,a.singleton ((ht z).mp (List.mem_toFinset.mp hz)).2]
      simp [mul_ite]
    rw [sum_congr rfl he,sum_ite_eq]
    rcases (d.amount u).eq_or_lt with he|he
    · simp [due,part,← he]
    simp [due,part,List.mem_toFinset,ht,he]
  intro v u hp
  rw [a.singleton_eval,← List.sum_toFinset _ hn]
  have hv : u ≠ v := fun h => (d.support _ _ hp).2.2.ne (congrArg (d.height ∘ d.label) h)
  rw [sum_eq_zero]
  · simp [part]
  intro z hz
  rw [both,a.singleton ((ht z).mp (List.mem_toFinset.mp hz)).2]
  by_cases h : u = z
  · subst z;simp [hv.symm]
  simp [h]

end
end ForestBCR.Poly.Couple.Coding
