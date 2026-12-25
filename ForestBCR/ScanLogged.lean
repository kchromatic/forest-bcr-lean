import ForestBCR.ScanPassage

/-! # Exact first-passage reports on the two restored traces -/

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
variable {B : Finset (Fin m ⊕ Fin m)}
    (hb : Routing.Route H.G.src H.G.dst (H.root (e.row j)) (H.loc (e.label j)) B)
local notation "tag" => (name e j,pack (Flow.number G c p) B)
local notation "D" => Register.earlier e j
local notation "N" => Fintype.card J
local notation "startAt" => H.root (e.row j)
local notation "pt" => H.loc (e.label j)


include hord hg hx hr hw hist hs ho hk hc a z hb
theorem logged_scan (hf : f.followsPath hist B) :
    ∃ u : Crossing H.G (realWeights c) L (startAt) (pt) B (f.p 0) f.last
      ((scan).cost (rule b N) (D).active) ((scan).lost (rule b N) (D).active),
      Reports H.G c p (log A b (tag) keys l) u := by
  have hd := described G c p hord hg hx hr hw hist hs ho hk hc b a z
  have he : (T).1.2.2.2.length = N := hd.rows.trans (by simpa using (Fintype.card_congr rk).symm)
  have he' := compile_correct hd b
  have hu := compile_run (s:=(T).2.1) hd b (a.pend j)
  rw [he] at he' hu
  have hq : Trace.bounded (rule b N) := by
    cases b
    · exact Trace.bounded_second
    exact Trace.bounded_first _
  have hx' : (name e j).1 = (startAt).val := by rw [hr];rfl
  subst G
  unfold log
  dsimp only
  rw [hu,hx',location H.G c p (H:=H) rfl]
  exact reports_scan H.G c p hist hw hb Previous.cap_pos ((D).prior hist hs ho hk) (rule b N)
    f hf hq z he' (((scan).data _).legal_run (D).active) (Nat.zero_le _)

end ForestBCR.Poly.Scan
end
