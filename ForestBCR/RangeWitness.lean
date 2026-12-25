import ForestBCR.RangeSetup
import ForestBCR.RangeMenu
import ForestBCR.RangeCover
import ForestBCR.GroupBitEnds

/-!
# An entry in the computed menu witnesses the duration estimate

The analytic proof may select its offset using the integrated loss function.
The machine only needs the guarantee for one entry. It evaluates physical
purchases at all the offsets and compares their actual gains.
-/
namespace ForestBCR.Poly.RangeTrial
open Network Finset Pruning Deletion Deletion.Spine
open scoped Classical

variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n}

attribute [local instance 5000] Deletion.Spine.klassSpine

set_option maxHeartbeats 1300000 in
theorem covered (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    Covered catalog menu G c p hp := by
  intro _ L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  let b := (solve (addStars (tests catalog)) a).1
  let S := survivors d b
  intro _ _ _ _ _ _ k hk h
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho : H.G.Ordered L := priority_ordered G c p hh hlog
  have hw := clock_of_schedule G c p hp hc hh hlog
  obtain ⟨J,instJ,hJ,e,r,hx,u,C,hC,q,μ,f,l,y,z,hu,hf,hz,hreg,hname,hl⟩ :=
    setup hc hp hh hlog b k hk h
  let v := r.tokens h hx
  let ws := Atlas.table a b
  let axis := Atlas.axis (Atlas.allMarks a b ws)
  let off := axis.windows ((u.marks hh hs ho hk μ).loss z)
  have hinv : Run.Sheet.Children.Inventory (u.parents hh hs ho hk μ) S :=
    by
      refine ⟨u.unit,fun t => u.reg.survives (u.name t),?_,fun t _ => u.nn t⟩
      simp only [Run.Traffic.parents,Run.Traffic.row,Run.Traffic.loc,hreg,hname]
      intro i j hj ht
      refine Eq.trans ?_ (e.amount i j hj ht)
      apply sum_congr _ (fun t _ => rfl)
      ext t
      simp only [mem_filter,mem_univ,true_and]
      rfl
  have hj : off.optimum v.fullLength < axis.n := mem_range.mp
    ((range off.n).exists_min_image (off.objective v.fullLength) off.nonempty).choose_spec.1
  obtain ⟨hfit,w,hw',hx',hθ⟩ := choice G c p hu hw rfl rfl hf hh hs ho hk z
  obtain ⟨l',U,hU,F,o,hfail,g,R,henc,hconn,hprice⟩ :=
    GroupBit.fixed hu hw rfl rfl hf hh hs ho hk hc hz hinv hfit hj hx' hθ
  let D := RayChoice.table a (GroupBit.groups a b ws w.1 w.2)
  exact ⟨D,List.mem_map.mpr ⟨w,hw',rfl⟩,J,instJ,hJ,e,r,hx,u,C,hC,q,μ,l,y,z,axis,
    hfit,hl,l',U,hU,F,o,hfail,
    RayChoice.prepared G c p rfl rfl rfl rfl henc hw hs hk hconn hprice⟩

end ForestBCR.Poly.RangeTrial
