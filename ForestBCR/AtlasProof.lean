import ForestBCR.AtlasRows
noncomputable section
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

open Run.Sheet.Refine (Cell mosaic sheet pool)
open RayIndex (key key_injective mem_allKeys)
open Chart (subsetR mem_subsetR)
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {P : Finset (Fin m)} (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p

attribute [local instance 5000] Deletion.Spine.klassSpine

omit ord in
include hw in
theorem phase_mem (b : Mask) :
    (∃ z, (b,z) ∈ clock A) ↔ ∃ V ∈ L, mask V.prior = b := by
  have he : (clock A).map Prod.fst = L.map (fun v => mask v.prior) := by
    simpa [phases,observe,Function.comp_def] using congrArg (List.map Prod.fst) hw
  rw [← List.mem_map (f:=fun v : Phase (Fin n) (Fin m) => mask v.prior),← he,List.mem_map]
  constructor
  · rintro ⟨z,h⟩;exact ⟨(b,z),h,rfl⟩
  · rintro ⟨⟨b₁,z⟩,h,rfl⟩;exact ⟨z,h⟩

include hord hg hs hk in
theorem active_correct (V : Phase (Fin n) (Fin m)) (hv : V ∈ L) (i : Fin d × Bool) :
    primary A (mask V.prior) (stamp i) = true ↔ i ∈ H.labels k V.prior := by
  obtain ⟨t,ht⟩ := hs.covers _ hv
  subst ord
  rw [← ht]
  exact primary_eq G c p hg (edges_mask _).symm i (hk t)

variable (l : Costs) (B : Finset ℝ) (hb : subsetR l = B)
include hg hw hb in
theorem rational (i : Cell H k L B) :
    ∃ t ∈ points A l (mask i.1.1), (t:ℝ) = i.2.val := by
  rw [← mem_subsetR,points_eq G c p hw,hb,← hg]
  exact (Run.Sheet.Refine.live i).2


include hord hg hw hist hs hk hb
theorem represents :
    ∃ f, Represents (mosaic hist k B) (rowset A l) f := by
  choose t ht hr using (rational G c p (H:=H) (k:=k) hg hw l B hb)
  let f (i : Cell H k L B) :=
    pack (mask i.1.1) (key i.1.2) (points A l (mask i.1.1)) (t i)
  have he (i j : Cell H k L B) (h : f i = f j) : i.1 = j.1 :=
    Prod.ext (mask_eq.mp (congrArg (fun y : Row => y.1.1) h))
      (key_injective (congrArg (fun y : Row => y.1.2) h))
  have hi : Function.Injective f := by
    intro i j h
    have hh := he i j h
    have hu : i.2.val = j.2.val := by
      rw [← hr,← hr,show t i = t j from congrArg (fun y : Row => y.2.2) h]
    cases i; cases j; simp only at hh hu; subst_vars; congr; exact Subtype.ext hu
  refine ⟨f,List.nodup_dedup _,hi,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,hr⟩
  · intro j
    rw [rowset,List.mem_dedup,List.mem_flatMap]
    constructor
    · rintro ⟨⟨b,z⟩,hz,hj⟩
      obtain ⟨V,hV,rfl⟩ := (phase_mem G c p hw b).mp ⟨_,hz⟩
      obtain ⟨a,ha,hy⟩ := List.mem_flatMap.mp hj
      obtain ⟨u,rfl⟩ := (mem_allKeys G c p _).mp ha
      change j ∈ segment A l (mask V.prior) (key u) at hy
      unfold segment at hy
      split at hy
      next h =>
        have hl := (active_correct G c p hord hg hs hk V hV u.2).mp h
        obtain ⟨r,hp,rfl⟩ := List.mem_map.mp hy
        have hpp : (r:ℝ) ∈ pool H k L B (V.prior,u) := by
          simp only [pool,hl,ite_true]
          rw [hg,← hb,← points_eq G c p hw,mem_subsetR]
          exact ⟨_,hp,rfl⟩
        let i : Cell H k L B := ⟨(V.prior,u),r,hpp⟩
        have htr : t i = r := Rat.cast_injective (α:=ℝ) (hr i)
        exact ⟨i,by unfold f;rw [htr]⟩
      contradiction
    rintro ⟨i,rfl⟩
    obtain ⟨V,hV,hVP⟩ := (sheet hist k B).mem i
    change V.prior = i.1.1 at hVP
    obtain ⟨z,hz⟩ := (phase_mem G c p hw (mask i.1.1)).mpr ⟨V,hV,congrArg _ hVP⟩
    refine ⟨_,hz,List.mem_flatMap.mpr ⟨_,(mem_allKeys G c p _).mpr ⟨i.1.2,rfl⟩,?_⟩⟩
    have hc := active_correct G c p hord hg hs hk V hV i.1.2.2
    rw [hVP] at hc
    change f i ∈ segment A l (mask i.1.1) (key i.1.2)
    rw [segment,show (key i.1.2).2 = stamp i.1.2.2 from rfl,ite_eq_left (hc.mpr (Run.Sheet.Refine.live i).1)]
    exact List.mem_map.mpr ⟨_,ht i,rfl⟩
  · intro i
    change (Chart.back (points A l (mask i.1.1)) (t i):ℝ) = Run.Sheet.Refine.left i
    rw [back_real,points_eq G c p hw,hb,hr,← hg]; rfl

