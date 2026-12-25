import ForestBCR.PolyShortest

/-!
# The branch-vertex formula for three terminals

Every connected purchase contains the cost of three paths to a common
vertex, counting those paths separately. We prove exactly this inequality
by induction on the edge set. When the deleted edge separates one terminal
from the other two, its entire side of the cut is charged to that terminal
and the induction hypothesis is applied to the other side.
-/
namespace ForestBCR.Poly
open Network Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] {G : Network V E D} {x y z : V}
    {S T : Finset E} {e : E} {c : E → ℝ}

theorem path_iff : G.Path S x y ↔ G.part S x = G.part S y := by
  rw [← mem_part,mem_part_iff_eq (G.mem_parts _ x),eq_comm]

theorem same_grow (h : G.part S x = G.part S y) (hs : S ⊆ T) :
    G.part T x = G.part T y :=
  part_eq (part_grow hs y ((mem_part_iff_eq (G.mem_parts S y) x).mpr h))

theorem path_local {f : E → Prop} [DecidablePred f]
    (h : G.part S x = G.part S y)
    (hs : ∀ i ∈ S, G.left i ∈ G.part S x → f i) :
    G.part (S.filter f) x = G.part (S.filter f) y := by
  have p := path_iff.mpr h
  clear h
  apply path_iff.mp
  induction p with
  | start => exact .start
  | @step i he ht ih => exact .step (mem_filter.mpr ⟨he,hs i he (mem_part.mpr ht)⟩) ih
  | @back i he ht ih => exact .back (mem_filter.mpr
      ⟨he,hs i he (mem_part.mpr (.back he ht))⟩) ih

theorem bridge_contact (h : G.part (insert e S) x = G.part (insert e S) y)
    (hne : G.part S x ≠ G.part S y) :
    ¬ (G.part S (G.left e) = G.part S x ↔ G.part S (G.right e) = G.part S x) := by
  intro heq
  have hh : G.closed (insert e S) (G.part S x) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [mem_part_iff_eq (G.mem_parts _ _),mem_part_iff_eq (G.mem_parts _ _)]
      exact heq
    · exact G.part_closed S x _ hi
  exact hne (part_eq (((path_iff.mpr h).stays _ hh).mp (G.self_part _ _))).symm

theorem bridge_sides (h : G.part (insert e S) x = G.part (insert e S) y)
    (k : G.part (insert e S) x = G.part (insert e S) z)
    (hxy : G.part S x ≠ G.part S y) (hxz : G.part S x ≠ G.part S z) :
    ∃ a b, G.part S x = G.part S a ∧ G.part {e} a = G.part {e} b ∧
      G.part S b = G.part S y ∧ G.part S b = G.part S z := by
  have hx := bridge_contact h hxy
  have hy := bridge_contact h.symm hxy.symm
  have hz := bridge_contact k.symm hxz.symm
  have hed : G.part {e} (G.left e) = G.part {e} (G.right e) :=
    path_iff.mp (.step (mem_singleton_self e) .start)
  by_cases hh : G.part S (G.left e) = G.part S x
  · exact ⟨_,_,hh.symm,hed,by by_contra hn; exact hy (iff_of_false
      (fun he => hxy (hh.symm.trans he)) hn), by by_contra hn; exact hz (iff_of_false
      (fun he => hxz (hh.symm.trans he)) hn)⟩
  · have hh' : G.part S (G.right e) = G.part S x :=
      by by_contra hn; exact hx (iff_of_false hh hn)
    exact ⟨_,_,hh'.symm,hed.symm,by by_contra hn; exact hy (iff_of_false hn
      (fun he => hxy (hh'.symm.trans he))), by by_contra hn; exact hz (iff_of_false hn
      (fun he => hxz (hh'.symm.trans he)))⟩

def Branch (G : Network V E D) (c : E → ℝ) (S : Finset E) (x y z : V) :=
  ∃ (v : V) (A B C : Finset E), G.part A x = G.part A v ∧
    G.part B y = G.part B v ∧ G.part C z = G.part C v ∧
    price c A + price c B + price c C ≤ price c S

theorem Branch.rotate (h : Branch G c S x y z) : Branch G c S y z x := by
  obtain ⟨v,A,B,C,ha,hb,hc,hle⟩ := h
  exact ⟨v,B,C,A,hb,hc,ha,by linarith⟩

theorem branch_side (hc : ∀ i, 0 ≤ c i) (he : e ∉ S)
    (h : G.part (insert e S) x = G.part (insert e S) y)
    (k : G.part (insert e S) x = G.part (insert e S) z)
    (hxy : G.part S x ≠ G.part S y) (hxz : G.part S x ≠ G.part S z)
    (ih : ∀ T ⊆ S, ∀ a b d, G.part T a = G.part T b → G.part T a = G.part T d →
      Branch G c T a b d) : Branch G c (insert e S) x y z := by
  obtain ⟨a,b,ha,hab,hb,hb'⟩ := bridge_sides h k hxy hxz
  let f := fun i => G.left i ∈ G.part S x
  let U := S.filter f
  let T := S.filter (fun i => ¬f i)
  have hua : G.part U x = G.part U a := path_local ha (fun _ _ h' => h')
  have hf (i) (_ : i ∈ S) (hi : G.left i ∈ G.part S b) : ¬ f i := by
    intro hn
    exact hxy ((part_eq hn).symm.trans ((part_eq hi).trans hb))
  obtain ⟨v,A,B,C,hv,hy,hz,hbound⟩ :=
    ih T (filter_subset _ _) b y z (path_local hb hf) (path_local hb' hf)
  refine ⟨v,(insert e U) ∪ A,B,C,?_,hy,hz,?_⟩
  · exact (same_grow hua ((subset_insert e U).trans subset_union_left)).trans
      ((same_grow hab ((singleton_subset_iff.mpr (mem_insert_self _ _)).trans
        subset_union_left)).trans (same_grow hv subset_union_right))
  · have hval : price c (insert e U) + price c T = price c (insert e S) := by
      have he' : e ∉ U := fun hi => he (mem_filter.mp hi).1
      unfold price
      rw [sum_insert he',sum_insert he,add_assoc]
      exact congrArg (c e + ·) (sum_filter_add_sum_filter_not S f c)
    linarith only [hval,hbound,price_union hc (insert e U) A]

theorem branch_exists (hc : ∀ i, 0 ≤ c i) (h : G.part S x = G.part S y)
    (k : G.part S x = G.part S z) : Branch G c S x y z := by
  induction S using Finset.strongInductionOn generalizing x y z with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨x,∅,∅,∅,rfl,h.symm,k.symm,by simp [price]⟩
    obtain ⟨e,he⟩ := hs
    let T := S.erase e
    have hh : ∀ U ⊆ T, ∀ a b d, G.part U a = G.part U b → G.part U a = G.part U d →
        Branch G c U a b d :=
      fun U hu a b d => ih U (lt_of_le_of_lt hu (erase_ssubset he)) (x:=a) (y:=b) (z:=d)
    rw [← insert_erase he] at h k ⊢
    by_cases hxy : G.part T x = G.part T y
    · by_cases hxz : G.part T x = G.part T z
      · obtain ⟨v,A,B,C,ha,hb,hd,hle⟩ := hh _ Subset.rfl _ _ _ hxy hxz
        exact ⟨_,_,_,_,ha,hb,hd,hle.trans (price_mono hc (subset_insert _ _))⟩
      exact (branch_side hc (notMem_erase _ _) k.symm (k.symm.trans h) (Ne.symm hxz)
        (fun heq => hxz (hxy.trans heq.symm)) hh).rotate
    by_cases hxz : G.part T x = G.part T z
    · exact (branch_side hc (notMem_erase _ _) (h.symm.trans k) h.symm
        (fun heq => hxy (hxz.trans heq.symm)) (Ne.symm hxy) hh).rotate.rotate
    exact branch_side hc (notMem_erase _ _) h k hxy hxz hh

end
end ForestBCR.Poly
