import ForestBCR.PolyBranch
import ForestBCR.PolyPriority

/-! # A binary-time exact three-terminal Steiner tree subroutine

For each candidate center compute three shortest paths independently,
take their union and score the union. Unreachable centers are harmless
because a failing connectivity test replaces the proposed purchase by
the full edge set. This convention also gives a total machine when no
three-terminal connection exists.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

def spoke (a : Request) (x v : ℕ) :=
  shortest (a.1.1.1,[(x,v)]) a.1.2 0

def star (a : Request) (x y z v : ℕ) :=
  merge a.1.2.length (merge a.1.2.length (spoke a x v) (spoke a y v)) (spoke a z v)

def full (a : Request) := (List.range a.1.2.length).map fun _ => true

def spans (a : Request) (s : Mask) (x y z : ℕ) := same a s x y && same a s x z

def offer (a : Request) (x y z v : ℕ) :=
  let s := star a x y z v
  if spans a s x y z then s else full a

def steiner (a : Request) (x y z : ℕ) :=
  champion a.1.2 (full a) ((List.range a.1.1.1.1).map (offer a x y z))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {x y z v : I → ℕ}

theorem spoke_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun i => spoke (a i) (x i) (v i)) input maskEnc :=
  shortest_time (ha.fst'.fst'.fst'.prod ((hx.prod hv).cons' (const []))) ha.fst'.snd' (const 0)

theorem star_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun i => star (a i) (x i) (y i) (z i) (v i)) input maskEnc := by
  have b := length_list' ha.fst'.snd'
  exact merge_time b (merge_time b (spoke_time ha hx hv) (spoke_time ha hy hv))
    (spoke_time ha hz hv)

theorem full_time (ha : ComputableInPolyTime a input requestEnc) :
    ComputableInPolyTime (fun i => full (a i)) input maskEnc :=
  listTabulate (length_list' ha.fst'.snd') (const true)

theorem spans_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary) :
    ComputableInPolyTime (fun i => spans (a i) (s i) (x i) (y i) (z i)) input encBool :=
  bool_and.comp ((same_time ha hs hx hy).prod (same_time ha hs hx hz))

theorem offer_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun i => offer (a i) (x i) (y i) (z i) (v i)) input maskEnc := by
  have b := star_time ha hx hy hz hv
  exact (spans_time ha b hx hy hz).ite b (full_time ha)

theorem steiner_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary) :
    ComputableInPolyTime (fun i => steiner (a i) (x i) (y i) (z i)) input maskEnc := by
  let p := fst input encUnary
  exact champion_time ha.fst'.snd' (full_time ha) (listTabulate ha.fst'.fst'.fst'.fst'
    (offer_time (ha.comp p) (hx.comp p) (hy.comp p) (hz.comp p) (snd input encUnary)))

end Time

section Correct
open scoped Classical
noncomputable local instance (priority := 5000) klassSteiner {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {x y z v : Fin n} {S A B C : Finset (Fin m)}

theorem path_transport {V E D D' : Type} {G : Network V E D} {H : Network V E D'}
    {S : Finset E} {x y : V} (hl : G.left = H.left) (hr : G.right = H.right)
    (h : G.Path S x y) : H.Path S x y := by
  induction h with
  | start => exact .start
  | step he _ ih => rw [hl] at ih; rw [hr]; exact .step he ih
  | back he _ ih => rw [hr] at ih; rw [hl]; exact .back he ih

theorem spoke_correct (hc : ∀ i, 0 ≤ c i) (h : G.part S x = G.part S v) :
    let T := edges m (spoke (request G c p) x.val v.val)
    G.part T x = G.part T v ∧ price (realWeights c) T ≤ price (realWeights c) S := by
  let A : Network (Fin n) (Fin m) (Fin 1) := ⟨G.left,G.right,fun _ => x,fun _ => v⟩
  have hp : A.Path S x v := path_transport (G:=G) rfl rfl (path_iff.mpr h)
  have he : encode A = ((request G c p).1.1.1,[(x.val,v.val)]) := by
    simp only [A,encode,request,config,links,List.ofFn_succ,List.ofFn_zero]
  have hs := shortest_correct A c 0 hc ⟨S,hp⟩
  rw [spoke,← he]
  exact ⟨path_iff.mp (path_transport (G:=A) rfl rfl hs.1),hs.2 _ hp⟩

theorem full_eq : edges m (full (request G c p)) = univ := by
  ext i
  simp only [edges,full,request,config,List.length_ofFn,List.map_range_eq_ofFn,
    mem_filter,mem_univ,List.getD_ofFn,true_and]

theorem spans_eq (s : Mask) (x y z : Fin n) :
    spans (request G c p) s x.val y.val z.val = true ↔
      G.part (edges m s) x = G.part (edges m s) y ∧
        G.part (edges m s) x = G.part (edges m s) z := by
  rw [spans,Bool.and_eq_true,same_eq,same_eq]

theorem offer_correct (hc : ∀ i, 0 ≤ c i)
    (hx : G.part A x = G.part A v) (hy : G.part B y = G.part B v)
    (hz : G.part C z = G.part C v) :
    price (realWeights c) (edges m (offer (request G c p) x.val y.val z.val v.val)) ≤
      price (realWeights c) A + price (realWeights c) B + price (realWeights c) C := by
  let a := request G c p
  let T (u : Fin n) := edges m (spoke a u.val v.val)
  have hw (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
  have hx' := spoke_correct G c p hc hx
  have hy' := spoke_correct G c p hc hy
  have hz' := spoke_correct G c p hc hz
  have hstar : edges m (star a x.val y.val z.val v.val) = T x ∪ T y ∪ T z := by
    rw [star,show a.1.2.length = m by simp [a,request,config],edges_merge,edges_merge]
  have h : spans a (star a x.val y.val z.val v.val) x.val y.val z.val = true := by
    rw [spans_eq,hstar]
    have h₁ : T x ⊆ T x ∪ T y ∪ T z := subset_union_left.trans subset_union_left
    have h₂ : T y ⊆ T x ∪ T y ∪ T z := subset_union_right.trans subset_union_left
    have h₃ : T z ⊆ T x ∪ T y ∪ T z := subset_union_right
    exact ⟨(same_grow hx'.1 h₁).trans (same_grow hy'.1 h₂).symm,
      (same_grow hx'.1 h₁).trans (same_grow hz'.1 h₃).symm⟩
  rw [offer,ite_eq_left h,hstar]
  exact (price_union hw _ _).trans (add_le_add
    ((price_union hw _ _).trans (add_le_add hx'.2 hy'.2)) hz'.2)

theorem steiner_correct (hc : ∀ i, 0 ≤ c i)
    (h : G.part S x = G.part S y) (k : G.part S x = G.part S z) :
    let T := edges m (steiner (request G c p) x.val y.val z.val)
    G.part T x = G.part T y ∧ G.part T x = G.part T z ∧
      price (realWeights c) T ≤ price (realWeights c) S := by
  let a := request G c p
  let F := (List.range n).map (offer a x.val y.val z.val)
  have he : steiner a x.val y.val z.val = champion (List.ofFn c) (full a) F := rfl
  have spec := champion_spec (List.ofFn c) (full a) F
  have hf : spans a (full a) x.val y.val z.val = true := by
    rw [spans_eq,full_eq]
    exact ⟨same_grow h (subset_univ _),same_grow k (subset_univ _)⟩
  have hs : spans a (steiner a x.val y.val z.val) x.val y.val z.val = true := by
    have hm := he.symm ▸ spec.1
    rcases List.mem_cons.mp hm with hh | hh
    · rw [hh]; exact hf
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hh
    rw [← hi,offer]
    dsimp only
    split
    · assumption
    · exact hf
  obtain ⟨v,A,B,C,hx,hy,hz,hbound⟩ := branch_exists (c:=realWeights c)
    (fun i => Rat.cast_nonneg.mpr (hc i)) h k
  obtain ⟨h₁,h₂⟩ := (spans_eq G c p _ _ _ _).mp hs
  refine ⟨h₁,h₂,le_trans ?_ ((offer_correct G c p hc hx hy hz).trans hbound)⟩
  rw [he,← score_price,← score_price,Rat.cast_le]
  exact spec.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩))

end Correct
end ForestBCR.Poly
