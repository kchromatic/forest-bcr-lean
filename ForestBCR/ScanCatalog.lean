import ForestBCR.ScanRealize

/-!
# Supplying the deletion machine with all shortcut masks

An independent producer may extend the trace masks by any extra
networks. In particular overlap tests may be appended after scanning.
No values of the branch cost, the shortcut potential or the network
price are requested from either producer.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Spine

abbrev Builder := Request × Slot → List TraceData
def Fast (P : Builder) :=
  ComputableInPolyTime P (encProd requestEnc slotEnc) (encList traceEnc)

def catalog (P : Builder) (Q : Catalog) : Catalog :=
  fun z => ((P z).flatMap (masks z.1)) ++ Q z

theorem catalog_time {P : Builder} {Q : Catalog} (hP : Fast P) (hQ : Efficient Q) :
    Efficient (catalog P Q) := by
  let p := fst (encProd requestEnc slotEnc) traceEnc
  have x := flatMapWithInput (f:=fun (z : Request × Slot) v => masks z.1 v) hP
    (masks_time p.fst' (snd _ _))
  exact listAppend' x hQ

theorem fast_tests {P : Builder} {Q : Catalog} (hP : Fast P) (hQ : Efficient Q) :
    Deletion.FastTests (tests (catalog P Q)) :=
  tests_time (catalog_time hP hQ)

noncomputable section
open Network Finset Pruning Pruning.Run Restoration Segments
open scoped Classical
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
    (w : RatPoint m k n)
    {P : Builder} {Q : Catalog} {s : Slot}
    {J : Type} [LinearOrder J] [Fintype J] {I : Finset J} {d : Shortcut.Data J}
    {p : ℕ → ℝ → Fin n} {loc : J → Fin n}

def ListedTrace (pool : List TraceData) (p : ℕ → ℝ → Fin n) (loc : J → Fin n)
    (I : Finset J) (f : Prefix J) (q : Rule) :=
  ∃ (v : TraceData) (_ : v ∈ pool) (r : J ≃ Fin v.1.2.2.2.length),
    q = rule v.1.1 v.1.2.2.2.length ∧ DescribesProfile r v.1.2 f ∧
    pending r v.2.1 I ∧ Placement r v.2.2 p loc f.n

theorem listed {f : Prefix J} {q : Rule}
    (h : ListedTrace (P (request G c w,s)) p loc I f q)
    (hc : ∀ i, 0 ≤ c i) (hf : (f.geom q).physical p loc G (realWeights c))
    {u : Fin n} (hu : p 0 = site u) :
    let es := (f.data q).run I
    ∃ B ∈ index (catalog P Q) m (request G c w) s,
      View G (realWeights c) u loc (Shortcut.Data.labels es)
        ((es.map (f.geom q).cost).sum + (es.map (f.geom q).link).sum) B := by
  obtain ⟨v,hv,r,rfl,ha,hs,hl⟩ := h
  obtain ⟨b,hb,h'⟩ := enumerated G c w ha hs hl hc hf hu
  exact ⟨edges m b,mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨v,hv,hb⟩))),h'⟩

variable [LinearOrder (Fin k)]
    {H : Run (Fin n) (Fin m) (Fin k) (Fin n)}
    {K : Finset (Fin m) → Finset (Fin n) → Fin k}
    {L : List (Phase (Fin n) (Fin m))} {S : Finset (Fin k × Bool)} {F : Finset (Fin m)}
    {r : Fin n} {u : Fin k × Bool} {b : H.Previous K L r S u J}
    {hist : H.G.History H.x.total F (realWeights c) L} {hs : H.Sync L} {ho : H.G.Ordered L}
    {hk : ∀ j, H.Primary j (K (H.edges j))}
    {f : Trace H.G (realWeights c) L (H.root r) (H.loc u)}

theorem inspected {q : Rule} (hg : H.G = G) (hc : ∀ i, 0 ≤ c i) (hq : Trace.bounded q)
    (h : ListedTrace (P (request G c w,s)) (fun t => (f.p t).paint)
      (fun i => H.loc (b.label i)) b.active (b.scan hist hs ho hk f) q) :
    Inspected b hist hs ho hk f q (index (catalog P Q) m (request G c w) s) := by
  subst G
  exact listed H.G c w (Q:=Q) h hc
    (f.physical hist Previous.cap_pos (b.prior hist hs ho hk) q hq) f.start


variable {e : H.Register K L S J}

def BatchData (u : e.Batch hist hs ho hk) (pool : List TraceData) :=
  ∀ t : e.Tag,
    let d := e.earlier t.1
    let pair := u.pair t
    ListedTrace pool (fun t => (pair.f.p t).paint) (fun i => H.loc (d.label i)) d.active
      (d.scan hist hs ho hk pair.f) (firstRule (Fintype.card J)) ∧
    ListedTrace pool (fun t => (pair.g.p t).paint) (fun i => H.loc (d.label i)) d.active
      (d.scan hist hs ho hk pair.g) secondRule

theorem batch (u : e.Batch hist hs ho hk) (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (h : BatchData c u (P (request G c w,s))) :
    u.Listed (index (catalog P Q) m (request G c w) s) := by
  intro t
  exact ⟨inspected G c w hg hc (Trace.bounded_first _) (h t).1,
    inspected G c w hg hc Trace.bounded_second (h t).2⟩

end
end ForestBCR.Poly.Scan
