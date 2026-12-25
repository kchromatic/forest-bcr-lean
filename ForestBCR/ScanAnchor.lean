import ForestBCR.ScanCoordinates

/-! # Exact frame, mask and locations of the ordered earlier labels -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Subdivision Chart RayIndex
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hc : ∀ e, 0 ≤ c e)
  {r i : Fin n} {u : Anchor} {y : Sample H.G L (H.root r)}
  {J : Type} [LinearOrder J] [Fintype J] {S : Finset (Fin d × Bool)}
  {e : H.Register k L S J} {j : J}
  {l : PathData} {f : Trace H.G (realWeights c) L (H.root (e.row j)) (H.loc (e.label j))}
def name (e : H.Register k L S J) (i : J) := key (e.row i,e.label i)

structure Assignment (a : Request) (e : H.Register k L S J) (keys : List Key)
    (rk : J ≃ Fin keys.length) : Prop where
  mono : ∀ i j, (rk i).val ≤ (rk j).val ↔ i ≤ j
  get : ∀ i, keys.get (rk i) = name e i
  pend : ∀ j, pending rk (keys.map (active a (name e j))) (e.earlier j).active

variable {keys : List Key} {rk : J ≃ Fin keys.length} (b : Bool) (a : Assignment (request G c p) e keys rk)
    (z : Matches l f)
local notation "A" => request G c p
local notation "T" => assemble A b (name e j) keys l
local notation "scan" => Previous.scan (Register.earlier e j) hist hs ho hk f
local notation "sites" => home (Fin.val (Run.loc H (Register.label e j))) :: l.map Prod.snd

include hg
omit [Fintype J] in
lemma location (e : H.Register k L S J) (i : J) :
    address A (name e i).2 = (H.loc (e.label i)).val := address_eq G c p hg _

omit hg
include a
lemma assigned {α : Type} (i : J) (F : Key → α) (x : α) :
    (keys.map F).getD (rk i).val x = F (name e i) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map];exact (rk i).isLt),
    List.getElem_map,← List.get_eq_getElem,a.get]

lemma active_eq (i j : J) :
    active A (name e j) (name e i) = true ↔ i ∈ (e.earlier j).active := by
  have hh := a.pend j i
  rw [assigned G c p a] at hh
  exact hh

include hg
lemma assembled_row (i : J) :
    frame (T).1.2 (rk i).val = rowData A (name e j) (sites) (name e i) := by
  simp only [frame,assemble,assigned G c p a,location G c p hg]

include z
lemma placed :
    Placement rk (T).2.2 (fun t => (f.p t).paint) (fun i => H.loc (e.label i)) f.n := by
  refine ⟨by simp [assemble,z.cells],?_,?_⟩
  · intro t ht
    simp only [anchor,assemble,location G c p hg]
    exact anchor_paints (z.samples t ht)
  · intro i
    simp only [assemble,assigned G c p a,location G c p hg]

include hord hx hr hw hist hs ho hk
omit z in
lemma duration (i : J) : ((frame (T).1.2 (rk i).val).1 : ℝ) = (scan).dur i := by
  rw [assembled_row G c p hg b a]
  change ((rowData _ _ _ _).1 : ℝ) = Trace.time ((e.earlier j).prior hist hs ho hk) i
  by_cases hi : i ∈ (e.earlier j).active
  · simp only [Trace.time,Previous.prior,hi,ite_true,rowData,ite_eq_left ((active_eq G c p a i j).mpr hi)]
    exact age G c p k L hord hg hx hr hw hs hk (e.row j,e.label i)
  simp only [Trace.time,Previous.prior,hi,ite_false,rowData,ite_eq_right (mt (active_eq G c p a i j).mp hi)]
  exact Rat.cast_one


include hc
lemma assembled_contact (i : J) {t : ℕ} (ht : t ≤ f.n) :
    Coordinates (sample (frame (T).1.2 (rk i).val) t) ((scan).c i t) := by
  have hh : t < (sites).length := by simp [z.cells,ht]
  have hx' := point_anchor G c p hord hg hx hr hw hist hs hk hc (z.samples t ht)
  rw [assembled_row G c p hg b a]
  change Coordinates _ ((Trace.frame f hist Previous.cap_pos ((e.earlier j).prior hist hs ho hk) i).2 t)
  generalize he : Trace.frame f hist Previous.cap_pos ((e.earlier j).prior hist hs ho hk) i = yy
  by_cases hi : i ∈ (e.earlier j).active
  · have hh' := hx' (H.loc (e.label i))
    simp only [Trace.frame,Previous.prior,hi,ite_true] at he
    subst yy
    simp only [sample,rowData,ite_eq_left ((active_eq G c p a i j).mpr hi),
      location G c p hg,sample_get _ _ (0,0,0) _ hh]
    exact ⟨hh'.1,hh'.2.1,hh'.2.2⟩
  have hh' := hx' (H.loc (e.label j))
  simp only [Trace.frame,Previous.prior,hi,ite_false] at he
  subst yy
  simp only [sample,rowData,ite_eq_right (mt (active_eq G c p a i j).mp hi),
    location G c p hg,sample_get _ _ (0,0,0) _ hh]
  refine ⟨?_,hh'.2.1,?_⟩
  · exact (Rat.cast_add _ _).trans (congrArg₂ (· + ·) hh'.1 Rat.cast_one)
  simp only [unused,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Trace.unused]
  exact congrArg (· + 2) (congrArg₂ (· + ·) (congrArg (· + 1) hh'.1) hh'.2.1)

theorem described :
    DescribesProfile rk (T).1.2 (scan) := by
  refine ⟨a.mono,by simp [assemble],by simp [assemble,z.cells,Previous.scan,Trace.profile],?_,?_,
    duration G c p hord hg hx hr hw hist hs ho hk b a,
    fun i _ ht => assembled_contact G c p hord hg hx hr hw hist hs ho hk hc b a z i ht⟩
  · intro t ht
    change t < f.n at ht
    have hh : t < l.length := z.cells.symm ▸ ht
    simp only [assemble,sample_get _ _ (0,(0,0,0)) _ hh]
    exact z.payment t ht
  · intro t ht
    change t ≤ f.n at ht
    have hh : t < (sites).length := by simp [z.cells,ht]
    simp only [assemble,location G c p hg,sample_get _ _ (0,0,0) _ hh]
    exact level_anchor G c p hg hr hw (z.samples t ht)

end ForestBCR.Poly.Scan
end
