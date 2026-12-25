import ForestBCR.PolyArcOrder

/-!
# The arc list follows the entire directed route exactly once

The inductive certificate exposes the current vertex, the remaining
mask, and the next arc in matching order. In particular a subdivision
construction can proceed by induction over this certificate.
-/
namespace ForestBCR.Poly.ArcOrder
open Finset Network Routing Flow
open scoped Classical
noncomputable section

section
variable {n : ℕ} {E : Type} [Fintype E] {l : Links} {w : Mask}
  {a b : E → Fin n} {r v : Fin n} {P : Finset E}

inductive Sequence (idx : E ≃ Fin l.length) (a b : E → Fin n) (r : Fin n) :
    Fin n → Finset E → List ℕ → Prop
  | stop : Sequence idx a b r r ∅ []
  | cons {e : E} {P : Finset E} {s : List ℕ}
      (tail : Sequence idx a b r (b e) P s)
      (nr : a e ≠ r) (fresh : ∀ f ∈ P, a f ≠ a e) :
      Sequence idx a b r (a e) (insert e P) ((idx e).val :: s)

variable {idx : E ≃ Fin l.length} {s : List ℕ}

omit [Fintype E] in
theorem Sequence.route (h : Sequence idx a b r v P s) : Route a b r v P := by
  induction h with
  | stop => exact .stop
  | cons _ hn hf ih => exact .cons ih hn hf

omit [Fintype E] in
theorem Sequence.mem (h : Sequence idx a b r v P s) (j : ℕ) :
    j ∈ s ↔ ∃ e ∈ P, (idx e).val = j := by
  induction h with
  | stop => simp
  | cons _ _ _ ih => simp only [List.mem_cons,ih,exists_mem_insert]; tauto

omit [Fintype E] in
theorem Sequence.nodup (h : Sequence idx a b r v P s) : s.Nodup := by
  induction h with
  | stop => simp
  | @cons e U t tail _ fresh ih =>
    rw [List.nodup_cons]
    refine ⟨?_,ih⟩
    intro he
    obtain ⟨f,hf,hfe⟩ := (tail.mem _).mp he
    exact fresh f hf (congrArg a (idx.injective (Fin.ext hfe)))

omit [Fintype E] in
theorem Sequence.length (h : Sequence idx a b r v P s) : s.length = P.card := by
  induction h with
  | stop => simp
  | @cons e U t tail _ fresh ih =>
    rw [List.length_cons,ih,card_insert_of_notMem (fun he => fresh e he rfl)]

omit [Fintype E] in
theorem unique_source (h : Route a b r v P) :
    ∀ i ∈ P, ∀ j ∈ P, a i = a j → i = j := by
  induction h with
  | stop => simp
  | @cons e P tail _ hf ih =>
    intro i hi j hj h
    rcases mem_insert.mp hi with rfl|hi₁
    · rcases mem_insert.mp hj with rfl|hj₁
      · rfl
      exact False.elim (hf _ hj₁ h.symm)
    rcases mem_insert.mp hj with rfl|hj₁
    · exact False.elim (hf _ hi₁ h)
    exact ih _ hi₁ _ hj₁ h

theorem first_eq (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    (h : Route a b r v (picked idx w)) {e : E} (he : e ∈ picked idx w) :
    first l w (a e).val = (idx e).val := by
  have hg (i : E) :
      fromHere l w (a e).val (idx i).val = true ↔ a i = a e ∧ i ∈ picked idx w := by
    simp only [fromHere,hl,picked,mem_filter,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq,
      Fin.val_inj]
  have hex : ((List.range l.length).find? (fromHere l w (a e).val)).isSome = true :=
    List.find?_isSome.mpr ⟨_,List.mem_range.mpr (idx e).isLt,(hg e).mpr ⟨rfl,he⟩⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hex
  obtain ⟨i,hi⟩ := idx.surjective ⟨j,List.mem_range.mp (List.mem_of_find?_eq_some hj)⟩
  have hij : (idx i).val = j := congrArg Fin.val hi
  have hgood := List.find?_some hj
  rw [← hij,hg] at hgood
  have hie := unique_source h i hgood.2 e he hgood.1
  simp only [first,hj,Option.getD_some,← hij,hie]

theorem walk_eq (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    {u : Fin n} (h : Route a b r u (picked idx w))
    (hp : Route a b r v P) (hs : P ⊆ picked idx w)
    (k : ℕ) (hk : P.card ≤ k) (t : List ℕ) :
    ∃ z, Sequence idx a b r v P z ∧
      (step ((n,r.val),l,w))^[k] (v.val,t) = (r.val,z.reverse ++ t) := by
  let y : Args := ((n,r.val),l,w)
  induction hp generalizing k t with
  | stop =>
    have he : step y (r.val,t) = (r.val,t) := by simp [step,y]
    exact ⟨[],.stop,by simpa using Function.iterate_fixed he k⟩
  | @cons e P tail hn hf ih =>
    have hne : e ∉ P := fun he => hf e he rfl
    rw [card_insert_of_notMem hne] at hk
    cases k with
    | zero => omega
    | succ k =>
      have he := first_eq hl h (hs (mem_insert_self ..))
      have ht : step y ((a e).val,t) = ((b e).val,(idx e).val :: t) := by
        have hn' : (a e).val ≠ r.val := mt Fin.ext hn
        simp only [step,y,he,hl,decide_eq_true_eq,ite_eq_right hn',
          Nat.min_eq_right (b e).isLt.le,Nat.min_eq_right (idx e).isLt.le]
      obtain ⟨z,hz,hz'⟩ := ih ((subset_insert ..).trans hs) k (by omega) ((idx e).val::t)
      refine ⟨_,Sequence.cons hz hn hf,?_⟩
      rw [Function.iterate_succ_apply,ht,hz',List.reverse_cons,List.append_assoc,List.singleton_append]

theorem run_correct (hl : ∀ i, l.getD (idx i).val (0,0) = ((a i).val,(b i).val))
    (h : Route a b r v (picked idx w)) :
    Sequence idx a b r v (picked idx w) (run n r.val l w v.val) := by
  have ht : (picked idx w).card ≤ l.length := by
    have hc := card_le_univ (picked idx w)
    rwa [Fintype.card_congr idx,Fintype.card_fin] at hc
  obtain ⟨z,hz,he⟩ := walk_eq hl h h Subset.rfl _ ht []
  rw [run,he,List.append_nil,List.reverse_reverse]
  exact hz

end

theorem arcs_correct {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (r : Fin n) (u : Fin d × Bool) (w : Mask)
    (h : Route G.src G.dst r (source G u) (picked (number G c p) w)) :
    Sequence (number G c p) G.src G.dst r (source G u) (picked (number G c p) w)
      (arcs (request G c p) r.val (stamp u) w) := by
  have he : address (request G c p) (stamp u) = (source G u).val := by
    simp only [address,stamp,endpoint_eq,source]
    split <;> rfl
  rw [arcs,he]
  exact run_correct (oriented_eq G c p) h

end
end ForestBCR.Poly.ArcOrder
