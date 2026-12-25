import ForestBCR.PolyDelete

/-! # Exact interpretation of the computational deletion checks -/
namespace ForestBCR.Poly.Deletion
open Network Finset Pruning
open scoped Classical
noncomputable section

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

def deleted (d : ℕ) (s : Slot) : Finset (Fin d × Bool) :=
  univ.filter fun u => flagged s (stamp u)

theorem mem_deleted (s : Slot) (u : Fin d × Bool) :
    u ∈ deleted d s ↔ flagged s (stamp u) = true := by simp [deleted]

@[simp] theorem deleted_start : deleted d start.1 = ∅ := by
  ext u
  simp [mem_deleted,flagged,start]

theorem deleted_extend (s r : Step) :
    deleted d (extend (request G c p) s r).1 = deleted d s.1 ∪ deleted d r.1 := by
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  ext u
  obtain ⟨i,b⟩ := u
  cases b <;> simp only [mem_deleted,mem_union,extend,flagged,stamp,len,merge,ite_true,
    Bool.false_eq_true,ite_false,List.map_range_eq_ofFn,List.getD_ofFn,Bool.or_eq_true]

theorem network_extend (s r : Step) :
    edges m (extend (request G c p) s r).2 = edges m s.2 ∪ edges m r.2 := by
  have len : (request G c p).1.2.length = m := by simp [request,config]
  rw [extend,len,edges_merge]
  ext; simp only [mem_union]

theorem mem_labels (t : Tip) : t ∈ labels d ↔ ∃ u : Fin d × Bool, stamp u = t := by
  obtain ⟨i,b⟩ := t
  cases b <;> simp [labels,Prod.exists,stamp,Fin.exists_iff]

theorem exists_labels (P : Tip → Prop) :
    (∃ x ∈ labels d, P x) ↔ ∃ u : Fin d × Bool, P (stamp u) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨u,rfl⟩ := (mem_labels _).mp hx
    exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    exact ⟨_,(mem_labels _).mpr ⟨u,rfl⟩,h⟩

theorem labels_sum (f : Tip → ℚ) :
    (((labels d).map f).sum : ℝ) = ∑ u : Fin d × Bool, (f (stamp u) : ℝ) := by
  simp only [labels,List.map_append,List.map_ofFn,List.sum_append,List.map_range_eq_ofFn,
    List.sum_ofFn,Rat.cast_add,Rat.cast_sum,Fintype.sum_prod_type,Fintype.sum_bool,stamp,
    Function.comp_def,sum_add_distrib]
  rw [add_comm]

theorem life_eq (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L)
    (u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (life (request G c p) (stamp u) : ℝ) = H.lifetime k L u := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  unfold life Run.lifetime
  refine integralSum_correct hw ?_
  intro e he
  obtain ⟨t,ht⟩ := hs.covers _ he
  rw [← ht,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  have hh : primary (request G c p) (mask (H.edges t)) (stamp u) = true ↔
      H.holder (H.edges t) u ∈ H.G.act (H.edges t) ∧ k (H.edges t) (H.holder (H.edges t) u) = u.1 :=
    (primary_eq G c p hg (edges_mask _).symm u (hk t)).trans Run.label_iff
  split <;> split <;> first | rfl | tauto

theorem lost_eq (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L) (s r : Slot) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (lost (request G c p) s r : ℝ) = ∑ u ∈ deleted d r \ deleted d s, H.lifetime k L u := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [lost,len,labels_sum]
  rw [show deleted d r \ deleted d s = univ.filter fun u => u ∈ deleted d r \ deleted d s by ext; simp]
  simp only [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [apply_ite Rat.cast,Rat.cast_zero,life_eq G c p hg hw u hs hk,mem_sdiff,mem_deleted,
    Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,and_comm]

theorem represents_iff (hg : H.G = G) (hlog : history (request G c p) = schedule L)
    (s : Step) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (represents (request G c p) s = true ↔ H.Represents k (deleted d s.1)ᶜ (edges m s.2)) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have at_time (t : ℕ) (u : Fin d × Bool) :
      covered (request G c p) s (mask (H.edges t)) (stamp u) = true ↔
        (H.present k t u → ∃ v ∈ (deleted d s.1)ᶜ, H.present k t v ∧
          H.G.part (edges m s.2) (H.loc v) = H.G.part (edges m s.2) (H.loc u)) := by
    have hu (w : Fin d × Bool) :
        primary (request G c p) (mask (H.edges t)) (stamp w) = true ↔ H.present k t w :=
      (primary_eq G c p hg (edges_mask _).symm w (hk t)).trans Run.label_iff
    simp only [covered,len,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,hu,
      List.any_eq_true,exists_labels,and_assoc,
      Bool.and_eq_true,mem_compl,mem_deleted,address_eq G c p hg,same_eq,hg]
    tauto
  simp only [represents,hlog,schedule,List.all_eq_true,List.mem_map,forall_exists_index,
    and_imp,len,mem_labels]
  constructor
  · intro h t u hu
    rcases hs.only t with ⟨e,he,ht⟩|he
    · apply (at_time t u).mp _ hu
      rw [ht]
      exact h _ _ he rfl _ u rfl
    have hh := H.G.growth_sub _ H.x.total hu.1
    rw [he] at hh
    exact (notMem_empty _ hh).elim
  · rintro h _ e he rfl _ u rfl
    obtain ⟨t,ht⟩ := hs.covers _ he
    simpa only [ht] using (at_time t u).mpr (h t u)

theorem accept_iff (hg : H.G = G) (hlog : history (request G c p) = schedule L)
    (hw : observe (clock (request G c p)) = phases L) (s r : Step) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (accept (request G c p) s r = true ↔
        H.Represents k (deleted d (extend (request G c p) s r).1)ᶜ
          (edges m (extend (request G c p) s r).2) ∧
        price (realWeights c) (edges m r.2) <
          Params.A * ∑ u ∈ deleted d r.1 \ deleted d s.1, H.lifetime k L u) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  rw [accept,Bool.and_eq_true,represents_iff G c p hg hlog _ hs hk,decide_eq_true_eq,
    ← Rat.cast_lt (K:=ℝ),show (request G c p).1.2 = List.ofFn c from rfl,score_price,
    Rat.cast_mul,lost_eq G c p hg hw s.1 r.1 hs hk,Params.A]
  norm_num

end
end ForestBCR.Poly.Deletion
