import ForestBCR.ScanOrder
import ForestBCR.ChartAlong

/-! # Exact binary stopping score of each partial and full path prefix -/

namespace ForestBCR.Poly.Scan
open Chart RayIndex Turing.MultiTapeTM ComputableInPolyTime

def margin (a : Request) (b : Bool) (j : Key) (keys : List Key) (l : PathData) : ℚ :=
  let v := address a j.2
  let x := (readPoint a j.1 v (readAt v l l.length)).1
  let w := rayAge a j.1 j.2
  let t := assemble a b j keys l
  if b then x + charge b t.1.2 t.2.1 - w else x - 1188/1000 * w

theorem margin_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Bool}
    {j : I → Key} {keys : I → List Key} {l : I → PathData}
    (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hj : ComputableInPolyTime j input keyEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hl : ComputableInPolyTime l input pathEnc) :
    ComputableInPolyTime (fun z => margin (a z) (b z) (j z) (keys z) (l z)) input encRat := by
  have v := address_time ha hj.snd'
  have x := (readPoint_time ha hj.fst' v (readAt_time v hl (length_list' hl))).fst'
  have w := rayAge_time ha hj.fst' hj.snd'
  have t := assemble_time ha hb hj hk hl
  have h := charge_time hb t.fst'.snd' t.snd'.fst'
  exact hb.ite (rat_sub' (rat_add' x h) w) (rat_sub' x (rat_mul' (const (1188/1000)) w))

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

include hord hg hx hr hw hist hs hk hc z
omit [Fintype J] in
lemma progress_last :
    ((readPoint A (name e j).1 (address A (name e j).2)
      (readAt (address A (name e j).2) l l.length)).1 : ℝ) = f.progress f.n := by
  rw [location G c p hg,z.cells]
  exact (point_anchor G c p hord hg hx hr hw hist hs hk hc (z.samples _ le_rfl) _).1

include a ho
theorem margin_eq :
    (margin A b (name e j) keys l : ℝ) =
      f.progress f.n + (if b then 1 else 0) *
        (scan).discounted (rule b (Fintype.card J)) (e.earlier j).active -
        (if b then 1 else Params.a) * H.rayTime k L (e.row j) (e.label j) := by
  have hv := charge_assembled G c p hord hg hx hr hw hist hs ho hk hc b a z
  have hn := progress_last G c p hord hg hx hr hw hist hs hk hc z
  have ha : (rayAge A (name e j).1 (name e j).2 : ℝ) = H.rayTime k L (e.row j) (e.label j) :=
    age G c p k L hord hg hx hr hw hs hk (e.row j,e.label j)
  cases b <;> norm_num [margin,hn,hv,ha,Params.a,Params.ε]

omit z
theorem evaluates {t : Trace.Test hist Previous.cap_pos ((e.earlier j).prior hist hs ho hk)
      (rule b (Fintype.card J))}
    (h₁ : t.scale = if b then 1 else 0)
    (h₂ : t.target = (if b then 1 else Params.a) * H.rayTime k L (e.row j) (e.label j)) :
    Evaluates t (margin A b (name e j) keys) := by
  intro l f z
  rw [margin_eq G c p hord hg hx hr hw hist hs ho hk hc b a z,Trace.Test.score,h₁,h₂]
  rfl

end ForestBCR.Poly.Scan
end
