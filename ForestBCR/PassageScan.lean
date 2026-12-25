import ForestBCR.PassageJoin
import ForestBCR.RestoreAll

/-! # The crossings and misses of both deterministic scans -/
noncomputable section
namespace ForestBCR.Segments
open Network Finset Restoration Shortcut
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {M : ℝ} {Q : Finset (E ⊕ E)}

omit [Fintype E] in
theorem link.nn {u v : ℝ → V} {b : ℝ} (h : link G c b u v) (hc : ∀ e, 0 ≤ c e) : 0 ≤ b := by
  obtain ⟨_,_,_,N,hn,_⟩ := funds.choose h
  exact (sum_nonneg fun e _ => hc e).trans hn

omit [Fintype E] in
theorem link.same (f : ℝ → V) : link G c 0 f f :=
  funds.base ∅ (by simp [price]) (fun _ _ _ => rfl)

omit [Fintype E] in
theorem link.up {u v : ℝ → V} {b b' : ℝ} (h : link G c b u v) (hb : b ≤ b') :
    link G c b' u v := funds.modify h hb (fun _ _ h => h)

namespace Trace
variable (f : Trace G c L r i) (hist : G.History x P c L) (hm : 0 ≤ M)
    (d : Earlier G L r i J M) (q : Rule)

include hist in
theorem initial : f.progress 0 = 0 := by
  have hh : link G c 0 (site i) (f.p 0).paint := by rw [f.start]; exact link.same _
  let y := Sample.contact hist (show (0:ℝ) ≤ 0 from le_rfl) (f.p 0) i i
  have hd : y.dist ≤ 0 := Sample.minimum hist _ _ _ _ hh
  change y.proj = 0
  linarith only [hd,y.proj_nn,y.off_nn,y.metric]

theorem jump_lip (j : J) (t u : ℕ) :
    (f.p t).pt.z - (f.p u).pt.z ≤
      ((f.profile hist hm d).c j t).dist + ((f.profile hist hm d).c j u).dist := by
  let p := f.profile hist hm d
  change p.height t - p.height u ≤ (p.c j t).dist + (p.c j u).dist
  rw [← p.height_diff j t u]
  unfold Contact.drop
  let h₁ := p.c j t
  let h₂ := p.c j u
  linarith only [h₁.metric,h₁.proj_nn,h₂.metric,h₂.off_nn]

variable [LinearOrder J]
theorem paths (hf : f.followsPath hist Q) (hq : bounded q)
    {A : Finset J} {j : ℕ} {es : List (Action J)}
    (h : ((f.profile hist hm d).data q).Legal j A es) (hj : j ≤ f.n) :
    Nonempty (Crossing G c L r i Q (f.p j) f.last
      (es.map ((f.profile hist hm d).geom q).cost).sum
      (es.map ((f.profile hist hm d).geom q).lost).sum) := by
  let p := f.profile hist hm d
  let g := p.geom q
  have hp := f.physical hist hm d q hq
  induction h with
  | finish ht =>
    rw [le_antisymm hj ht,List.map_nil,List.sum_nil,List.map_nil,List.sum_nil]
    exact ⟨Crossing.jump (link.same _) (by simp [last]) (by simp [last])⟩
  | @keep j A es ht _ _ ih =>
    obtain ⟨v⟩ := ih ht
    obtain ⟨u⟩ := Crossing.keep hist (f.steps _ ht) (f.lip _ ht) (hf _ ht)
    exact ⟨u.join v hist.cost_nonneg⟩
  | @jump j A es b _ hb _ ih =>
    obtain ⟨v⟩ := ih ((p.data q).later b _ hb).2
    have hu := hp.2 b j hb
    let u : Crossing G c L r i Q (f.p j) (f.p ((p.data q).last b))
        (g.cost (.jump b j)) (g.lost (.jump b j)) :=
      Crossing.jump (link.trans hist.cost_nonneg hu.1 hu.2) (f.jump_lip hist hm d b j _) le_rfl
    exact ⟨u.join v hist.cost_nonneg⟩
  | @reject j A es b _ _ _ ih =>
    obtain ⟨v⟩ := ih hj
    simpa only [List.map_cons,List.sum_cons,Shortcut.Data.Geometry.cost,
      Shortcut.Data.Geometry.lost,zero_add] using (Nonempty.intro v)

def passage (hf : f.followsPath hist Q) (hq : bounded q) :
    Crossing G c L r i Q (f.p 0) f.last
      ((f.profile hist hm d).cost q d.active) ((f.profile hist hm d).lost q d.active) :=
  Classical.choice (f.paths hist hm d q hf hq
    (((f.profile hist hm d).data q).legal_run d.active) (Nat.zero_le _))

end Trace
end ForestBCR.Segments
