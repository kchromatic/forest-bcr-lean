import ForestBCR.ScanMargin
import ForestBCR.ChartEdge

/-!
# Enumerating the finite shortcut tests on a raw path

On each ordered path the tests include the entire prefix at every
cell boundary and the two possible interior positions, where the
stopping score or the charge reaches its threshold. Positions later
than the true stopping time need no separate decision rule.
-/

namespace ForestBCR.Poly.Scan
open Chart RayIndex Turing.MultiTapeTM ComputableInPolyTime

def cutoff (b : Bool) : ℚ := if b then 1 else 84525995664/314184177125
def clipGap (a : Request) (b : Bool) (j : Key) (keys : List Key) (l : PathData) :=
  let v := assemble a b j keys l
  charge b v.1.2 v.2.1 - cutoff b * rayAge a j.1 j.2

def crossed (x : ℕ) (g : PathData → ℚ) (w : PathData) :=
  (options x g [] w).map Prod.snd

def borders (w : PathData) := (List.range (w.length+1)).map fun i => w.take i

def menu (a : Request) (b : Bool) (j : Key) (keys : List Key) (w : PathData) :=
  let x := address a j.2
  let g := margin a b j keys
  let h := clipGap a b j keys
  (pass x g [] w :: borders w) ++ (crossed x g w ++ crossed x h w)

def offer (a : Request) (b : Bool) (keys : List Key) (t : PathKey) :=
  let w := uncropped a t.1.1 keys.length (RayIndex.travel a t)
  (menu a b t.1 keys w).map (assemble a b t.1 keys)

def paths : Builder :=
  fun x => (tags x.1 x.2).flatMap fun t =>
    offer x.1 true (ordered x.1 x.2) t ++ offer x.1 false (ordered x.1 x.2) t

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Bool}
    {j : I → Key} {keys : I → List Key} {l w : I → PathData}
    {x : I → ℕ} {g : I → PathData → ℚ} {t : I → PathKey}

theorem clipGap_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hj : ComputableInPolyTime j input keyEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hl : ComputableInPolyTime l input pathEnc) :
    ComputableInPolyTime (fun z => clipGap (a z) (b z) (j z) (keys z) (l z)) input encRat := by
  have t := assemble_time ha hb hj hk hl
  have u := charge_time hb t.fst'.snd' t.snd'.fst'
  have r : ComputableInPolyTime (fun z => cutoff (b z)) input encRat :=
    hb.ite (const 1) (const (84525995664/314184177125))
  exact rat_sub' u (rat_mul' r (rayAge_time ha hj.fst' hj.snd'))

theorem crossed_time (hx : ComputableInPolyTime x input encUnary)
    (hg : ComputableInPolyTime (fun z : I × PathData => g z.1 z.2) (encProd input pathEnc) encRat)
    (hw : ComputableInPolyTime w input pathEnc) :
    ComputableInPolyTime (fun z => crossed (x z) (g z) (w z)) input (encList pathEnc) := by
  let p := fst input encUnary
  let q := snd input encUnary
  let r := fst (encProd input encUnary) pathEnc
  have f := test_time (g:=fun z : I × ℕ => g z.1) (hx.comp p)
    (hg.comp (r.fst'.prod (snd _ _))) (listAppend' (const []) (listTakeWithInput (hw.comp p) q))
    (listGetDWithInput (hw.comp p) q (0,0,0,0))
  have a : ComputableInPolyTime (fun z => options (x z) (g z) [] (w z)) input
      (encList (encProd encBool pathEnc)) :=
    listTabulate (g:=fun z i => test (x z) (g z) ([] ++ (w z).take i) ((w z).getD i (0,0,0,0)))
      (length_list' hw) f
  exact (map (snd encBool pathEnc)).comp a

theorem borders_time (hw : ComputableInPolyTime w input pathEnc) :
    ComputableInPolyTime (fun z => borders (w z)) input (encList pathEnc) :=
  listTabulate (g:=fun z i => (w z).take i) (unary_add' (length_list' hw) (const 1))
    (listTakeWithInput (hw.comp (fst _ _)) (snd _ _))

theorem menu_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hj : ComputableInPolyTime j input keyEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hw : ComputableInPolyTime w input pathEnc) :
    ComputableInPolyTime (fun z => menu (a z) (b z) (j z) (keys z) (w z)) input (encList pathEnc) := by
  let p := fst input pathEnc
  let q := snd input pathEnc
  have x := address_time ha hj.snd'
  have g := margin_time (ha.comp p) (hb.comp p) (hj.comp p) (hk.comp p) q
  have h := clipGap_time (ha.comp p) (hb.comp p) (hj.comp p) (hk.comp p) q
  let f := fun z => margin (a z) (b z) (j z) (keys z)
  let r := fun z => clipGap (a z) (b z) (j z) (keys z)
  exact listAppend' ((pass_time (g:=f) x g (const []) hw).cons' (borders_time hw))
    (listAppend' (crossed_time (g:=f) x g hw) (crossed_time (g:=r) x h hw))

theorem offer_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => offer (a z) (b z) (keys z) (t z)) input (encList traceEnc) := by
  let p := fst input pathEnc
  have w := uncropped_time ha ht.fst'.fst' (length_list' hk) (RayIndex.travel_time ha ht)
  exact mapWithInput (f:=fun z => assemble (a z) (b z) (t z).1 (keys z)) (menu_time ha hb ht.fst' hk w)
    (assemble_time (ha.comp p) (hb.comp p) (ht.comp p).fst' (hk.comp p) (snd _ _))

theorem paths_time : Fast paths := by
  let p := fst requestEnc slotEnc
  let q := snd requestEnc slotEnc
  let r := fst (encProd requestEnc slotEnc) pathKeyEnc
  let t := snd (encProd requestEnc slotEnc) pathKeyEnc
  have h := (ordered_time p q).comp r
  exact flatMapWithInput (f:=fun (x : Request × Slot) t =>
    offer x.1 true (ordered x.1 x.2) t ++ offer x.1 false (ordered x.1 x.2) t)
    (tags_time p q) (listAppend' (offer_time r.fst' (const true) h t)
      (offer_time r.fst' (const false) h t))

end Time

theorem mem_crossed (x : ℕ) (g : PathData → ℚ) (l : PathData) (v : Piece) (s : PathData) :
    (test x g l v).2 ∈ crossed x g (l ++ v::s) := by
  refine List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨l.length,List.mem_range.mpr (by simp),?_⟩,rfl⟩
  simp

theorem mem_borders (l s : PathData) : l ∈ borders (l ++ s) := by
  exact List.mem_map.mpr ⟨l.length,List.mem_range.mpr (by simp),by simp⟩

end ForestBCR.Poly.Scan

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
variable {keys : List Key} {rk : J ≃ Fin keys.length} (b : Bool) (a : Assignment (request G c p) e keys rk)
    (z : Matches l f)
local notation "A" => request G c p
local notation "T" => assemble A b (name e j) keys l
local notation "scan" => Previous.scan (Register.earlier e j) hist hs ho hk f
local notation "sites" => home (Fin.val (Run.loc H (Register.label e j))) :: l.map Prod.snd

lemma cutoff_eq (b : Bool) : (cutoff b : ℝ) = if b then 1 else Params.dstar := by
  cases b <;> norm_num [cutoff,Params.dstar,Params.U,Params.ζ_eq,Params.Λ_eq,Params.y,
    Params.cstar_eq,Params.B']

include hord hg hx hr hw hist hs ho hk hc a z
theorem clipGap_eq :
    (clipGap A b (name e j) keys l : ℝ) =
    (scan).discounted (rule b (Fintype.card J)) (e.earlier j).active -
      (if b then 1 else Params.dstar) * H.rayTime k L (e.row j) (e.label j) := by
  have ha : (rayAge A (name e j).1 (name e j).2 : ℝ) = H.rayTime k L (e.row j) (e.label j) :=
    age G c p k L hord hg hx hr hw hs hk (e.row j,e.label j)
  rw [clipGap,Rat.cast_sub,Rat.cast_mul,cutoff_eq,ha,
    charge_assembled G c p hord hg hx hr hw hist hs ho hk hc b a z]

end ForestBCR.Poly.Scan
end
