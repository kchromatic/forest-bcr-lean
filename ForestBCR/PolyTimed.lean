import ForestBCR.PolyPrune
import ForestBCR.Timed

/-!
# Polynomial-time completion of arbitrary purchases against a common history

The machine reads only the mask of earlier free edges and a singleton mask
for each merger. Durations and active families remain on the proof side.
The binary-time bound applies also to non-singletons and inconsistent schedules.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Slot := Mask × Mask
abbrev Tape := (Data × Mask) × List Slot
abbrev slotEnc := encProd maskEnc maskEnc
abbrev tapeEnc := encProd pruneEnc (encList slotEnc)

def unwind (z : Data) (s t : Mask) (p : Slot) : Mask :=
  let m := z.1.2.length
  prune z (merge m s p.1) (merge m p.2 t) (List.range m)

def replay (z : Data) (s : Mask) (L : List Slot) : Mask :=
  L.reverse.foldl (unwind z s) []

def finish (x : Tape) : Mask :=
  let z := x.1.1
  let s := x.1.2
  reduce z (merge z.1.2.length s (replay z s x.2))

theorem eraseTrial_length (z : Data) (s t : Mask) (i : ℕ) :
    (eraseTrial z s t i).length = t.length := by
  unfold eraseTrial
  dsimp only
  split <;> simp

theorem prune_length (z : Data) (s t : Mask) (L : List ℕ) :
    (prune z s t L).length = t.length := by
  unfold prune
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons,ih,eraseTrial_length]

theorem unwind_length (z : Data) (s t : Mask) (p : Slot) :
    (unwind z s t p).length = z.1.2.length := by
  simp [unwind,prune_length,merge]

theorem unwind_time :
    ComputableInPolyTime (fun x : ((Data × Mask) × Mask) × Slot =>
      unwind x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd pruneEnc maskEnc) slotEnc) maskEnc := by
  let p := fst (encProd pruneEnc maskEnc) slotEnc
  let q := snd (encProd pruneEnc maskEnc) slotEnc
  have hm := length_list' p.fst'.fst'.fst'.snd'
  exact prune_time p.fst'.fst' (merge_time hm p.fst'.snd' q.fst')
    (merge_time hm q.snd' p.snd') (range.comp hm)

theorem replay_time :
    ComputableInPolyTime (fun x : Tape => replay x.1.1 x.1.2 x.2) tapeEnc maskEnc := by
  let p := fst pruneEnc (encList slotEnc)
  have hm := length_list' p.fst'.fst'.snd'
  refine foldlWith_of_bounded_growth (step := fun z : Data × Mask => unwind z.1 z.2)
    (encA := slotEnc) p ((listReverse _).comp (snd _ _)) (const []) unwind_time
    ((PolyBounded.const 3).mul hm.polyBounded) ?_
  intro x state a ha
  rw [mask_length,unwind_length]
  exact Nat.le_add_left _ _

theorem finish_time : ComputableInPolyTime finish tapeEnc maskEnc := by
  let p := fst pruneEnc (encList slotEnc)
  have hm := length_list' p.fst'.fst'.snd'
  exact reduce_time.comp (p.fst'.prod (merge_time hm p.snd' replay_time))

section Correct
open scoped Classical
open Network Finset
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)}

def mask (S : Finset (Fin m)) : Mask := List.ofFn fun e => decide (e ∈ S)
def schedule (L : List (Phase (Fin n) (Fin m))) : List Slot :=
  L.map fun p => (mask p.prior,mask {p.edge})

@[simp] theorem edges_mask (S : Finset (Fin m)) : edges m (mask S) = S := by
  ext i
  simp only [edges,mask,mem_filter,mem_univ,true_and,List.getD_ofFn,decide_eq_true_eq]

@[simp] theorem replay_cons (z : Data) (s : Mask) (a : Slot) (L : List Slot) :
    replay z s (a :: L) = unwind z s (replay z s L) a := by
  simp [replay]

noncomputable local instance (priority := 5000) klassTimed {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem unwind_correct (s t : Mask) (P : Finset (Fin m)) (e : Fin m)
    (hf : G.feasible (edges m s ∪ P ∪ insert e (edges m t))) :
    let T := edges m (unwind (encode G) s t (mask P,mask {e}))
    T ⊆ insert e (edges m t) ∧ G.feasible (edges m s ∪ P ∪ T) ∧ G.essential (edges m s ∪ P) T := by
  have len : (encode G).1.2.length = m := by simp [encode,links]
  have h := prune_correct G (merge m s (mask P)) (merge m (mask {e}) t) (List.range m)
    (fun _ h => List.mem_range.mp h) (fun i _ => List.mem_range.mpr i.isLt)
    (by simpa only [edges_merge,edges_mask,singleton_union] using hf)
  simpa only [unwind,len,edges_merge,edges_mask,singleton_union] using h

variable {P : Finset (Fin m)} {x c : Fin m → ℝ} {L : List (Phase (Fin n) (Fin m))}

theorem replay_correct (h : G.History x P c L) (s : Mask) :
    let T := edges m (replay (encode G) s (schedule L))
    G.feasible (edges m s ∪ P ∪ T) ∧
      price c T ≤ 2 * charged L - 2 * G.savedRank (edges m s) L := by
  induction h with
  | @done P c _ hdone =>
    have hp : G.feasible P := by
      by_contra hn
      obtain ⟨U,hu⟩ := act_exists hn
      have hh := G.growth_sub P x hu
      simp [hdone] at hh
    change G.feasible (_ ∪ _ ∪ edges m []) ∧ price c (edges m []) ≤ _
    rw [edges_nil,union_empty]
    exact ⟨hp.mono subset_union_right,by simp [price,charged,savedRank]⟩
  | @next P c t e L ht _ hz tail ih =>
    let S := edges m s
    let A := G.growing x P
    let B := G.blocks (S ∪ P) A
    let r := replay (encode G) s (schedule L)
    let T := edges m (unwind (encode G) s r (mask P,mask {e}))
    have hsub : P ⊆ S ∪ P := subset_union_right
    have ha : A ⊆ G.parts P := filter_subset _ _
    have hc := tail.cost_nonneg
    obtain ⟨hf,hr⟩ := ih
    obtain ⟨hts,hT,hte⟩ := unwind_correct (G := G) s r P e
      (by simpa only [union_insert,insert_union,r] using hf)
    have hd : price (debit c (G.rate A) t) T ≤ 2 * charged L - 2 * G.savedRank S L := by
      refine (price_mono hc hts).trans ?_
      have b := price_union hc {e} (edges m r)
      rw [singleton_union] at b
      exact b.trans (by simpa only [price,sum_singleton,hz,zero_add,r] using hr)
    rw [price_debit] at hd
    have hq : price (G.rate A) T ≤ 2 * B.card := by
      rcases T.eq_empty_or_nonempty with h0 | hne
      · simp [price,h0]
      have h1 : price (G.rate A) T ≤ price (G.rate B) T :=
        sum_le_sum fun _ hf => block_rate ha hte hf
      have h2 := degree_bound hT hte (G.blocks_parts (S ∪ P) A)
        (block_active hsub (G.growth_sub P x)) hne
      change price (G.rate B) T + 2 ≤ 2 * B.card at h2
      linarith
    simp only [schedule, List.map_cons, replay_cons]
    refine ⟨hT, ?_⟩
    change price c T ≤ _
    have hq' := mul_le_mul_of_nonneg_left hq ht
    simp only [charged,savedRank,chargeBlocks,List.map_cons,List.sum_cons] at hd ⊢
    unfold B A S at *
    linarith only [hd,hq']

/-- The mask returned by the machine has the timed completion guarantee. -/
theorem finish_correct (h : G.History x ∅ c L) (s : Mask) :
    let F := edges m (finish ((encode G,s),schedule L))
    G.feasible F ∧ G.forest F ∧
      price c F ≤ price c (edges m s) + 2 * charged L - 2 * G.savedRank (edges m s) L := by
  obtain ⟨hf,hr⟩ := replay_correct h s
  rw [union_empty] at hf
  let r := replay (encode G) s (schedule L)
  have hc := h.cost_nonneg
  have len : (encode G).1.2.length = m := by simp [encode,links]
  have hvalid : G.feasible (edges m (merge m s r)) := by rw [edges_merge]; exact hf
  obtain ⟨hs,hg,ht⟩ := reduce_correct G _ hvalid
  simp only [finish,len]
  refine ⟨hg,ht,(price_mono hc hs).trans ?_⟩
  rw [edges_merge,add_sub_assoc]
  exact (price_union hc _ _).trans (add_le_add_right hr _)

end Correct
end ForestBCR.Poly
