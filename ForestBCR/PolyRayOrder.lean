import ForestBCR.PolySort
import ForestBCR.PolyRayFeed
import ForestBCR.ScanProof

/-! # The order of the finite register and its pending masks -/
namespace ForestBCR.Poly.RayIndex
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Flow

def ordered (a : Request) (s : Slot) : List Key :=
  (names a s).insertionSort (fun i j => before a j i ≠ true)

def pendingMask (a : Request) (s : Slot) (j : Key) : Mask :=
  (ordered a s).map fun i => before a i j && decide (i.1 = j.1)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {j : I → Key}

theorem ordered_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun z => ordered (a z) (s z)) input (encList keyEnc) := by
  let p := fst (encProd input keyEnc) keyEnc
  have cmp := before_time (ha.comp p.fst') (snd _ _) p.snd'
  apply insertionSortWithInput (r:=fun z i j => before (a z) j i ≠ true) (names_time ha hs)
  simpa only [Function.comp_def,ne_eq,_root_.decide_not,decide_eq_true_eq,Bool.decide_eq_true]
    using bool_not.comp cmp

theorem pendingMask_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun z => pendingMask (a z) (s z) (j z)) input maskEnc := by
  let p := fst input keyEnc
  let i := snd input keyEnc
  have f := before_time (ha.comp p) i (hj.comp p)
  exact mapWithInput (f:=fun z (i : Key) => before (a z) i (j z) && decide (i.1 = (j z).1))
    (ordered_time ha hs) (bool_and.comp (f.prod (i.fst'.decide_eq' (hj.comp p).fst')))

end Time

theorem ordered_nodup (a : Request) (s : Slot) : (ordered a s).Nodup := by
  have hn (d : ℕ) : (Deletion.labels d).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => congrArg Prod.fst h),
      List.nodup_range.map (fun _ _ h => congrArg Prod.fst h),?_⟩
    simp
  exact (List.perm_insertionSort _ _).nodup_iff.mpr
    ((List.nodup_range.product (hn _)).filter _)

theorem ordered_pairwise (a : Request) (s : Slot) :
    (ordered a s).Pairwise (fun i j => pos a i ≤ pos a j) := by
  let R (i j : Key) := before a j i ≠ true
  have he (i j : Key) : R i j ↔ pos a i ≤ pos a j := by
    rw [← not_lt]
    simp only [R,ne_eq,before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,pos,Prod.Lex.lt_iff]
    rfl
  let : Std.Total R := ⟨fun i j => by rw [he,he];exact le_total _ _⟩
  let : IsTrans Key R := ⟨fun i j k hij hjk =>
    (he i k).mpr (le_trans ((he i j).mp hij) ((he j k).mp hjk))⟩
  exact (List.pairwise_insertionSort (fun i j => before a j i ≠ true) (names a s)).imp
    fun h => (he _ _).mp h

section Rank
variable {J α : Type} [BEq α] [LawfulBEq α] {l : List α} (f : J → α)
    (hi : Function.Injective f) (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ ∃ j, f j = a)

noncomputable def ranks (hi : Function.Injective f) (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ ∃ j, f j = a) :
    J ≃ Fin l.length :=
  let g (j : J) : Fin l.length := ⟨_,List.idxOf_lt_length_iff.mpr ((hm _).mpr ⟨j,rfl⟩)⟩
  have he (j : J) : l.get (g j) = f j := List.idxOf_get _
  Equiv.ofBijective g ⟨fun i j h => hi ((he i).symm.trans ((congrArg l.get h).trans (he j))),
    fun v => by
      obtain ⟨j,hj⟩ := (hm _).mp (List.get_mem l v)
      exact ⟨j,hn.get_inj_iff.mp ((he j).trans hj)⟩⟩

theorem ranks_get (j : J) : l.get (ranks f hi hn hm j) = f j := List.idxOf_get _

theorem ranks_map {β : Type} (j : J) (g : α → β) (d : β) :
    (l.map g).getD (ranks f hi hn hm j).val d = g (f j) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map];exact (ranks f hi hn hm j).isLt),
    List.getElem_map,← List.get_eq_getElem,ranks_get]

end Rank
open scoped Classical
noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  (k : Finset (Fin m) → Finset (Fin n) → Fin d) (L : List (Phase (Fin n) (Fin m))) (s : Slot)
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "reg" => register G c p k L s hord hg hx hr hw hs hk
local notation "tab" => feed G c p reg

theorem label_injective : Function.Injective (label (H:=H) k L s) :=
  fun _ _ h => Subtype.ext (key_injective h)

include hord hg hx hr hw hs hk

theorem mem_ordered (j : Key) :
    j ∈ ordered (request G c p) s ↔ ∃ z : Index H k L s, label k L s z = j := by
  rw [ordered,List.mem_insertionSort]
  exact mem_names G c p k L s hord hg hx hr hw hs hk j

def rank : Index H k L s ≃ Fin (ordered (request G c p) s).length :=
  ranks (label k L s) (label_injective k L s) (ordered_nodup _ _)
    (mem_ordered G c p k L s hord hg hx hr hw hs hk)

local notation "rk" => rank G c p k L s hord hg hx hr hw hs hk

theorem ordered_length : (ordered (request G c p) s).length = Fintype.card (Index H k L s) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr rk).symm

theorem rank_get (i : Index H k L s) :
    (ordered (request G c p) s).get (rk i) = label k L s i := ranks_get _ _ _ _ _

theorem rank_map {β : Type} (i : Index H k L s) (f : Key → β) (y : β) :
    ((ordered (request G c p) s).map f).getD (rk i).val y = f (label k L s i) :=
  ranks_map _ _ _ _ _ _ _

theorem rank_mono (i j : Index H k L s) :
    (rk i).val ≤ (rk j).val ↔ @LE.le _ (order G c p k L s H).toLE i j := by
  let f (z : Index H k L s) := pos (request G c p) (label k L s z)
  have aux (i j : Index H k L s) (h : (rk i).val < (rk j).val) : f i < f j := by
    have hh := List.pairwise_iff_get.mp (ordered_pairwise _ _) (rk i) (rk j) h
    rw [rank_get,rank_get] at hh
    apply lt_of_le_of_ne hh
    intro he
    have hm := (mem_allKeys G c p (label k L s i)).mpr ⟨i.val,rfl⟩
    have eq := (List.idxOf_inj hm).mp (congrArg (fun z => (ofLex z).2) he)
    exact h.ne (congrArg (fun z => (rk z).val) (label_injective k L s eq))
  change _ ↔ f i ≤ f j
  constructor
  · intro h
    obtain h|h := h.lt_or_eq
    · exact (aux i j h).le
    exact le_of_eq (congrArg f ((rk).injective (Fin.ext h)))
  exact fun h => le_of_not_gt (fun h' => h.not_gt (aux _ _ h'))

local instance (priority := 5000) klassRayOrder {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem pending_eq (j : Index H k L s) :
    let _ := order G c p k L s H
    Scan.pending rk (pendingMask (request G c p) s (label k L s j)) ((tab).earlier j).active := by
  let _ := order G c p k L s H
  intro _ i
  rw [pendingMask,rank_map,Bool.and_eq_true,before_eq,decide_eq_true_eq]
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h.1,Fin.ext h.2⟩,
    fun h => ⟨(mem_filter.mp h).2.1,congrArg Fin.val (mem_filter.mp h).2.2⟩⟩

end
end ForestBCR.Poly.RayIndex
