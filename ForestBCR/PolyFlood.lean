import ForestBCR.Poly

/-!
# Polynomial-time reachability and feasibility

A graph is presented by a unary vertex count and an explicit list of endpoint
pairs. The demand list has the same format as the edge list. All machine
bounds hold on the entire tape domain. The interpretation lemmas apply to
inputs encoded from finite networks.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Links := List (ℕ × ℕ)
abbrev Data := (ℕ × Links) × Links
abbrev linkEnc := encProd encUnary encUnary
abbrev linksEnc := encList linkEnc
abbrev dataEnc := encProd (encProd encUnary linksEnc) linksEnc
abbrev activeEnc := encProd linksEnc maskEnc
abbrev layerEnc := encProd activeEnc maskEnc

def seed (n u : ℕ) : Mask :=
  (List.range n).map (fun i => decide (i = u))

def contact (L : Links) (s A : Mask) (v e : ℕ) : Bool :=
  let ab := L.getD e (0,0)
  s.getD e false &&
    ((decide (ab.2 = v) && A.getD ab.1 false) || (decide (ab.1 = v) && A.getD ab.2 false))

def expand (L : Links) (s A : Mask) : Mask :=
  (List.range A.length).map fun v =>
    A.getD v false || (List.range L.length).any (contact L s A v)

def run (L : Links) (s A : Mask) (k : ℕ) : Mask :=
  (List.range k).foldl (fun b _ => expand L s b) A

def flood (n : ℕ) (L : Links) (s : Mask) (u : ℕ) : Mask := run L s (seed n u) n

def valid (z : Data) (s : Mask) : Bool :=
  z.2.all fun p => (flood z.1.1 z.1.2 s p.1).getD p.2 false

theorem mask_length (s : Mask) : (maskEnc s).length = 3 * s.length := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    unfold maskEnc at *
    rw [encList_cons, List.length_append, length_delimit]
    simp [encBool]
    omega

theorem seed_time : ComputableInPolyTime (fun x : ℕ × ℕ => seed x.1 x.2)
    (encProd encUnary encUnary) maskEnc := by
  exact listTabulate (fst _ _) ((snd _ encUnary).decide_eq' (fst _ _).snd')

theorem contact_time :
    ComputableInPolyTime (fun p : (((Links × Mask) × Mask) × ℕ) × ℕ =>
      contact p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd layerEnc encUnary) encUnary) encBool := by
  let p := fst (encProd layerEnc encUnary) encUnary
  let i := snd (encProd layerEnc encUnary) encUnary
  have ab := listGetDWithInput p.fst'.fst'.fst' i (0,0)
  have a := ab.snd'.decide_eq' p.snd'
  have b := ab.fst'.decide_eq' p.snd'
  have l := bool_and.comp (a.prod (listGetDWithInput p.fst'.snd' ab.fst' false))
  have r := bool_and.comp (b.prod (listGetDWithInput p.fst'.snd' ab.snd' false))
  exact bool_and.comp ((listGetDWithInput p.fst'.fst'.snd' i false).prod (bool_or.comp (l.prod r)))

theorem expand_time :
    ComputableInPolyTime (fun p : (Links × Mask) × Mask => expand p.1.1 p.1.2 p.2)
      layerEnc maskEnc := by
  let p := fst layerEnc encUnary
  let i := snd layerEnc encUnary
  have u := listGetDWithInput p.snd' i false
  have v := anyWithInput (test := fun x j => contact x.1.1.1 x.1.1.2 x.1.2 x.2 j)
    (range.comp (length_list' p.fst'.fst')) contact_time
  exact listTabulate (length_list' (snd activeEnc maskEnc)) (bool_or.comp (u.prod v))

theorem run_time :
    ComputableInPolyTime (fun p : ((Links × Mask) × Mask) × ℕ => run p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd layerEnc encUnary) maskEnc := by
  let p := fst layerEnc encUnary
  let i := snd layerEnc encUnary
  refine foldlWith_of_bounded_growth (encA := encUnary) (step := fun (z : Links × Mask) b (_ : ℕ) => expand z.1 z.2 b)
    p.fst' (range.comp i) p.snd' (expand_time.comp p)
    (PolyBounded.const 0) ?_
  intro x state a ha
  simp only [mask_length,expand, List.length_map,List.length_range,Nat.add_zero, le_refl]

theorem flood_time {I : Type} {input : I ↪ List Bool} {n u : I → ℕ} {L : I → Links} {s : I → Mask}
    (hn : ComputableInPolyTime n input encUnary)
    (hL : ComputableInPolyTime L input linksEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun x => flood (n x) (L x) (s x) (u x)) input maskEnc :=
  run_time.comp (((hL.prod hs).prod (seed_time.comp (hn.prod hu))).prod hn)

theorem valid_time :
    ComputableInPolyTime (fun p : Data × Mask => valid p.1 p.2)
      (encProd dataEnc maskEnc) encBool := by
  let p := fst (encProd dataEnc maskEnc) linkEnc
  let i := snd (encProd dataEnc maskEnc) linkEnc
  have h := flood_time p.fst'.fst'.fst' p.fst'.fst'.snd' p.snd' i.fst'
  exact allWith (listGetDWithInput h i.snd' false) id' (fst dataEnc maskEnc).snd'

section Correct
open Finset
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (s : Mask) (u : Fin n)

def links := List.ofFn fun e => ((G.left e).val, (G.right e).val)
def encode : Data := ((n,links G), List.ofFn fun i => ((G.first i).val, (G.second i).val))

def layer (k : ℕ) := run (links G) s (seed n u.val) k
def reached (k : ℕ) := edges n (layer G s u k)

@[simp] theorem run_zero (L : Links) (b : Mask) : run L s b 0 = b := by simp [run]
@[simp] theorem run_succ (L : Links) (b : Mask) (k : ℕ) :
    run L s b (k+1) = expand L s (run L s b k) := by
  simp [run,List.range_succ]

@[simp] theorem layer_length (k : ℕ) : (layer G s u k).length = n := by
  unfold layer
  induction k with
  | zero => simp [seed]
  | succ k ih =>
    rw [run_succ]
    simp only [expand,List.length_map,List.length_range,ih]

theorem mem_reached (k : ℕ) (v : Fin n) :
    v ∈ reached G s u k ↔ (layer G s u k).getD v.val false = true := by
  simp only [reached,edges,mem_filter,mem_univ,true_and]

@[simp] theorem reached_zero : reached G s u 0 = {u} := by
  ext v
  rw [mem_reached,layer,run_zero,seed,List.map_range_eq_ofFn,List.getD_ofFn]
  simp [Fin.ext_iff]

theorem reached_step (k : ℕ) (v : Fin n) :
    v ∈ reached G s u (k+1) ↔
      v ∈ reached G s u k ∨ ∃ e ∈ edges m s,
        (G.right e = v ∧ G.left e ∈ reached G s u k) ∨
        (G.left e = v ∧ G.right e ∈ reached G s u k) := by
  rw [mem_reached,show layer G s u (k+1) = expand (links G) s (layer G s u k) from
    run_succ _ _ _ _, expand,layer_length,List.map_range_eq_ofFn,List.getD_ofFn,
    Bool.or_eq_true,List.any_eq_true]
  apply or_congr (mem_reached G s u k v).symm
  have hc (e : Fin m) : contact (links G) s (layer G s u k) v.val e.val = true ↔
      e ∈ edges m s ∧ ((G.right e = v ∧ G.left e ∈ reached G s u k) ∨
      (G.left e = v ∧ G.right e ∈ reached G s u k)) := by
    simp only [contact,links,List.getD_ofFn,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Fin.ext_iff,mem_reached,edges,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [List.mem_range,links,List.length_ofFn] at hi
    exact ⟨⟨i,hi⟩,(hc _).mp h⟩
  · rintro ⟨e,he⟩
    exact ⟨e.val,by simp [links],(hc e).mpr he⟩

theorem reached_mono (k : ℕ) : reached G s u k ⊆ reached G s u (k+1) :=
  fun v h => (reached_step G s u k v).mpr (Or.inl h)

theorem reached_self (k : ℕ) : u ∈ reached G s u k := by
  induction k with
  | zero => simp
  | succ k ih => exact reached_mono G s u k ih

theorem reached_sub (k : ℕ) : reached G s u k ⊆ G.part (edges m s) u := by
  induction k with
  | zero => rw [reached_zero,singleton_subset_iff]; exact G.self_part _ _
  | succ k ih =>
    intro v hv
    rcases (reached_step G s u k v).mp hv with h|⟨e,he,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact ih h
    · exact (G.part_closed _ u e he).mp (ih h)
    · exact (G.part_closed _ u e he).mpr (ih h)

theorem reached_progress (k : ℕ) :
    G.part (edges m s) u ⊆ reached G s u k ∨ k < (reached G s u k).card := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    have inc := reached_mono G s u k
    rcases ih with hf | hlt
    · exact Or.inl (hf.trans inc)
    by_cases h : reached G s u (k+1) ⊆ reached G s u k
    · have hcl : G.closed (edges m s) (reached G s u k) := by
        intro e he
        exact ⟨fun a => h ((reached_step G s u k _).mpr
          (Or.inr ⟨e,he,Or.inl ⟨rfl,a⟩⟩)), fun a => h ((reached_step G s u k _).mpr
          (Or.inr ⟨e,he,Or.inr ⟨rfl,a⟩⟩))⟩
      exact Or.inl fun v hv => inc (((Network.mem_part.mp hv).stays _ hcl).mp (reached_self G s u k))
    · exact Or.inr (Nat.lt_of_le_of_lt hlt (card_lt_card ⟨inc,h⟩))

theorem reached_eq : reached G s u n = G.part (edges m s) u := by
  refine Subset.antisymm (reached_sub G s u n) ?_
  rcases reached_progress G s u n with h|h
  · exact h
  · exact False.elim (Nat.not_lt_of_le (by simpa using card_le_univ (reached G s u n)) h)

theorem flood_correct (v : Fin n) :
    (flood n (links G) s u.val).getD v.val false = true ↔ G.Path (edges m s) u v := by
  rw [← Network.mem_part, ← reached_eq, mem_reached]; rfl

theorem valid_correct :
    valid (encode G) s = true ↔ G.feasible (edges m s) := by
  rw [valid,encode,List.all_eq_true,Network.feasible_iff]
  constructor
  · intro h i
    exact (flood_correct G s _ _).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact (flood_correct G s _ _).mpr (h i)

end Correct
end ForestBCR.Poly
