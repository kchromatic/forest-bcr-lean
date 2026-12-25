import ForestBCR.PolyCatalog

/-! # Exact score of supported paired-center outcomes -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section

variable {n m d : ℕ} {X : Type} [Fintype X] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {l : Catalog} {f : Fin d → X → Fin l.length} {D : H.Original X}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}

def translated (f : Fin d → X → Fin l.length) (s : Fin d → Option X) :=
  rowMap (fun i => Option.map (f i)) s

def result [LinearOrder (Fin d)] (D : H.Original X)
    (k : Finset (Fin m) → Finset (Fin n) → Fin d)
    (L : List (Phase (Fin n) (Fin m))) (c : Fin m → ℝ) :=
  Centers.score (D.trial k L c).centerScore (D.trial k L c).attach (D.trial k L c).gain

theorem scores_eq (hg : H.G = G) (hc : ∀ i, 0 ≤ c i) (hn : Names D l f)
    (hw : observe (clock (request G c p)) = phases L)
    (s : Fin d → Option X) (hpos : ∀ i, 0 < D.centers.choose.wt i (s i)) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      catalogScore (request G c p) l (translated f s) = result D k L (realWeights c) s := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  let a := request G c p
  let g (u : Fin d × Bool) (_ : Fin d) (j) := (gain a (stamp u) (entry l j) : ℝ)
  let tr := D.trial k L (realWeights c)
  have he (u) (i) :
      Attach.value (g u) i (translated f s i) = Attach.value (tr.gain u) i (s i) := by
    cases h : s i with
    | none => simp [translated,rowMap,h,Attach.value]
    | some x =>
      obtain ⟨hi,_,hB⟩ := hn i x (h ▸ hpos i)
      have hh := (gain_exact G c p i u (entry l (f i x)) hg hi hc hw hs hk).1
      rw [hB] at hh
      simp only [translated,rowMap,h,Option.map_some,Attach.value,g,a,hh]
      rfl
  have hb (u : Fin d × Bool) :
      Attach.best u.1 (g u) (translated f s) = Attach.best (tr.attach u) (tr.gain u) s := by
    unfold Attach.best
    simp only [he]
    simp only [translated,rowMap,Option.map_eq_none_iff]
    rfl
  have hf (i) :
      Centers.fixed (fun _ j => (fixed a (entry l j) : ℝ)) i (translated f s i) =
        Centers.fixed tr.centerScore i (s i) := by
    cases h : s i with
    | none => simp [translated,rowMap,h,Centers.fixed]
    | some x =>
      obtain ⟨hi,hv,hB⟩ := hn i x (h ▸ hpos i)
      have hh := fixed_eq G c p i (H.root (D.row x)) (entry l (f i x)) hg hw hi hv
      rw [hB] at hh
      simp only [translated,rowMap,h,Option.map_some,Centers.fixed,a,hh]
      rfl
  change (∑ i, Centers.fixed (fun _ j => (fixed a (entry l j) : ℝ)) i (translated f s i)) +
      (∑ i, Attach.best i (g (i,false)) (translated f s)) +
      (∑ i, Attach.best i (g (i,true)) (translated f s)) =
      (∑ i, Centers.fixed tr.centerScore i (s i)) +
        ∑ u, Attach.best (tr.attach u) (tr.gain u) s
  rw [add_assoc,Fintype.sum_prod_type (fun u => Attach.best (tr.attach u) (tr.gain u) s)]
  simp only [Fintype.sum_bool,sum_add_distrib,hf]
  rw [add_comm (∑ i, Attach.best i (g (i,false)) (translated f s))]
  exact congrArg (_ + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => hb (i,true))
    (sum_congr rfl fun i _ => hb (i,false)))

end
end ForestBCR.Poly.Paired
