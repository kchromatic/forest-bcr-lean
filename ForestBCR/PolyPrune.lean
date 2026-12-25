import ForestBCR.PolyFlood
import ForestBCR.Growth

/-!
# An executable reverse-deletion machine

The protected mask allows arbitrary free earlier purchases. The deletion
order is an explicit list of edge indices and can include repetitions.
The polynomial bound does not require either a permutation or a feasible
input. The graph theorem requires the initial union to be feasible and all
indices of purchased edges to be visited at least once.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def merge (m : ℕ) (s t : Mask) : Mask :=
  (List.range m).map fun i => s.getD i false || t.getD i false

def eraseTrial (z : Data) (s t : Mask) (i : ℕ) : Mask :=
  let w := t.set i false
  if valid z (merge z.1.2.length s w) then w else t

def prune (z : Data) (s t : Mask) (order : List ℕ) : Mask :=
  order.foldl (eraseTrial z s) t

def reduce (z : Data) (t : Mask) : Mask := prune z [] t (List.range z.1.2.length)

abbrev pruneEnc := encProd dataEnc maskEnc

theorem merge_time {I : Type} {input : I ↪ List Bool} {m : I → ℕ} {s t : I → Mask}
    (hm : ComputableInPolyTime m input encUnary)
    (hs : ComputableInPolyTime s input maskEnc)
    (ht : ComputableInPolyTime t input maskEnc) :
    ComputableInPolyTime (fun x => merge (m x) (s x) (t x)) input maskEnc := by
  let p := fst input encUnary
  let i := snd input encUnary
  have a := listGetDWithInput (hs.comp p) i false
  have b := listGetDWithInput (ht.comp p) i false
  exact listTabulate hm (bool_or.comp (a.prod b))

theorem eraseTrial_time :
    ComputableInPolyTime (fun p : ((Data × Mask) × Mask) × ℕ =>
      eraseTrial p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd pruneEnc maskEnc) encUnary) maskEnc := by
  let p := fst (encProd pruneEnc maskEnc) encUnary
  let i := snd (encProd pruneEnc maskEnc) encUnary
  have w := listSetWithInput encBool p.snd' i (const false)
  have st := merge_time (length_list' p.fst'.fst'.fst'.snd') p.fst'.snd' w
  exact (valid_time.comp (p.fst'.fst'.prod st)).ite w p.snd'

theorem prune_time {I : Type} {input : I ↪ List Bool} {z : I → Data} {s t : I → Mask}
    {order : I → List ℕ}
    (hz : ComputableInPolyTime z input dataEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (ht : ComputableInPolyTime t input maskEnc)
    (ho : ComputableInPolyTime order input (encList encUnary)) :
    ComputableInPolyTime (fun x => prune (z x) (s x) (t x) (order x)) input maskEnc := by
  refine foldlWith_of_bounded_growth (step := fun p : Data × Mask => eraseTrial p.1 p.2)
    (encA := encUnary) (hz.prod hs) ho ht eraseTrial_time (PolyBounded.const 0) ?_
  intro x state a ha
  unfold eraseTrial
  dsimp only
  split <;> simp only [mask_length, List.length_set, Nat.add_zero, le_refl]

theorem reduce_time :
    ComputableInPolyTime (fun p : Data × Mask => reduce p.1 p.2) pruneEnc maskEnc := by
  let p := fst dataEnc maskEnc
  exact prune_time p (const []) (snd _ _) (range.comp (length_list' p.fst'.snd'))

section Correct
open scoped Classical
noncomputable local instance (priority := 5000) klassPrune {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)
open Finset
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (s t : Mask)

theorem edges_merge (r : ℕ) :
    edges r (merge r s t) = edges r s ∪ edges r t := by
  ext i
  simp only [edges, merge, List.map_range_eq_ofFn, mem_filter, mem_univ, true_and,
    List.getD_ofFn, Bool.or_eq_true, mem_union]

@[simp] theorem edges_nil (r : ℕ) : edges r [] = ∅ := by ext; simp [edges]

theorem edges_set (i : Fin m) : edges m (t.set i.val false) = (edges m t).erase i := by
  ext j
  simp only [edges,mem_filter,mem_erase,mem_univ,true_and,List.getD_eq_getElem?_getD,
    List.getElem?_set]
  by_cases h : i = j
  · subst j
    simp; split <;> rfl
  · have ne := Fin.val_ne_of_ne h
    simp [Ne.symm h,ne]

theorem step_spec (i : Fin m) (hf : G.feasible (edges m s ∪ edges m t)) :
    let T := edges m (eraseTrial (encode G) s t i.val)
    T ⊆ edges m t ∧ G.feasible (edges m s ∪ T) ∧
    (i ∈ T → ¬G.feasible (edges m s ∪ T.erase i)) := by
  have len : (encode G).1.2.length = m := by simp [encode,links]
  unfold eraseTrial; dsimp only
  split
  · rename_i h
    rw [len, valid_correct, edges_merge, edges_set] at h
    rw [edges_set]
    exact ⟨erase_subset _ _,h,fun hi => False.elim (notMem_erase i _ hi)⟩
  · rename_i h
    rw [len, valid_correct, edges_merge, edges_set] at h
    exact ⟨Subset.rfl,hf,fun _ => h⟩

theorem prune_invariant (L : List ℕ) (hl : ∀ i ∈ L, i < m)
    (hf : G.feasible (edges m s ∪ edges m t)) :
    let T := edges m (prune (encode G) s t L)
    T ⊆ edges m t ∧ G.feasible (edges m s ∪ T) ∧
    ∀ i ∈ T, i.val ∈ L → ¬G.feasible (edges m s ∪ T.erase i) := by
  induction L generalizing t with
  | nil => exact ⟨Subset.rfl,hf,fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    let j : Fin m := ⟨a,hl a (List.mem_cons_self ..)⟩
    obtain ⟨hsub,hgood,hgone⟩ := step_spec G s t j hf
    obtain ⟨hd,hf',hi⟩ := ih _ (fun i h => hl i (List.mem_cons_of_mem _ h)) hgood
    refine ⟨hd.trans hsub,hf',?_⟩
    intro i hit hil
    rcases List.mem_cons.mp hil with h|h
    · have ij : i = j := Fin.ext h
      subst i
      exact fun yes => hgone (hd hit)
        (yes.mono (union_subset_union Subset.rfl (erase_subset_erase _ hd)))
    · exact hi _ hit h

theorem prune_correct (L : List ℕ) (hl : ∀ i ∈ L, i < m)
    (hall : ∀ i ∈ edges m t, i.val ∈ L)
    (hf : G.feasible (edges m s ∪ edges m t)) :
    let T := edges m (prune (encode G) s t L)
    T ⊆ edges m t ∧ G.feasible (edges m s ∪ T) ∧ G.essential (edges m s) T := by
  obtain ⟨hsub,hf',hcrit⟩ := prune_invariant G s t L hl hf
  refine ⟨hsub,hf',?_⟩
  intro i hi
  have hn := hcrit i hi (hall i (hsub hi))
  unfold Network.feasible at hn
  push Not at hn
  obtain ⟨U,hu,hsep⟩ := hn
  refine ⟨U,hsep,fun e h => hu _ (mem_union_left _ h),?_,?_⟩
  case refine_2 =>
    intro e he
    have he' := (@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp he
    exact hu _ (mem_union_right _ (mem_erase.mpr he'))
  intro heq
  refine hf' U ?_ hsep
  intro e h
  by_cases hh : e = i
  · subst e; exact heq
  · exact hu e ((mem_union.mp h).elim (mem_union_left _) fun he =>
      mem_union_right _ (mem_erase.mpr ⟨hh,he⟩))

theorem reduce_correct (hf : G.feasible (edges m t)) :
    let T := edges m (reduce (encode G) t)
    T ⊆ edges m t ∧ G.feasible T ∧ G.forest T := by
  have len : (encode G).1.2.length = m := by simp [encode,links]
  rw [reduce,len]
  obtain ⟨hs,hg,he⟩ := prune_correct G [] t (List.range m)
    (fun _ h => List.mem_range.mp h) (fun i _ => List.mem_range.mpr i.isLt) (by simpa)
  refine ⟨hs, by simpa using hg, ?_⟩
  intro e h
  obtain ⟨U,_,_,hu,hU⟩ := he e h
  exact ⟨U,hu,hU⟩

end Correct
end ForestBCR.Poly
