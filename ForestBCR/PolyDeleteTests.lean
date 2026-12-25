import ForestBCR.PolyDeleteLoop

/-!
# Running lists of tests chosen adaptively from the surviving labels

A test specifies the set of labels to connect and the network used to do
so. The routine tries every possible representative and checks the full
lifetime inequality. Hence a successful final pass implies the packing
inequality for every listed test and for all truncated lifetime vectors
simultaneously. The lists may be recomputed after every deletion.
-/
namespace ForestBCR.Poly.Deletion
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning

abbrev Tests := Request × Slot → List Step
def FastTests (T : Tests) :=
  ComputableInPolyTime T (encProd requestEnc slotEnc) (encList stepEnc)

def spare (r : Step) (u : Tip) : Step :=
  if u.2 then ((r.1.1,r.1.2.set u.1 false),r.2)
  else ((r.1.1.set u.1 false,r.1.2),r.2)

def options (T : Tests) (a : Request) (s : Step) : List Step :=
  (T (a,s.1)).flatMap fun r => (labels a.1.1.2.length).map (spare r)

def scan (T : Tests) : Producer :=
  fun z => ((options T z.1 z.2).filter (accept z.1 z.2)).getD 0 start

def solve (T : Tests) := finalState (scan T)
def purchase (T : Tests) (a : Request) := (solve T a).2

section Time
variable {T : Tests}

theorem spare_time : ComputableInPolyTime (fun z : Step × Tip => spare z.1 z.2)
    (encProd stepEnc tipEnc) stepEnc := by
  let r := fst stepEnc tipEnc
  let u := snd stepEnc tipEnc
  have x := listSetWithInput encBool r.fst'.fst' u.fst' (const false)
  have y := listSetWithInput encBool r.fst'.snd' u.fst' (const false)
  exact u.snd'.ite ((r.fst'.fst'.prod y).prod r.snd') ((x.prod r.fst'.snd').prod r.snd')

theorem options_time (ht : FastTests T) :
    ComputableInPolyTime (fun z : Request × Step => options T z.1 z.2)
      producerEnc (encList stepEnc) := by
  let p := fst producerEnc stepEnc
  let q := fst (encProd producerEnc stepEnc) tipEnc
  have l := labels_time.comp (length_list' p.fst'.fst'.fst'.snd')
  have v := mapWithInput (f := fun z : (Request × Step) × Step => spare z.2) l (spare_time.comp (q.snd'.prod (snd _ _)))
  exact flatMapWithInput (f:=fun (z : Request × Step) r => (labels z.1.1.1.2.length).map (spare r))
    (ComputableInPolyTime.comp ht ((fst _ _).prod (snd _ _).fst')) v

theorem scan_time (ht : FastTests T) : Fast (scan T) := by
  let p := fst producerEnc stepEnc
  have test := accept_time p.fst' p.snd' (snd _ _)
  have l := filterWithInput (test:=fun z : Request × Step => accept z.1 z.2) (options_time ht) test
  exact listGetDWithInput l (const 0) start

theorem solve_time (ht : FastTests T) : ComputableInPolyTime (solve T) requestEnc stepEnc :=
  finalState_time (scan_time ht)

theorem purchase_time (ht : FastTests T) : ComputableInPolyTime (purchase T) requestEnc maskEnc :=
  (solve_time ht).snd'

theorem purchase_bits (ht : FastTests T) : BitTime (purchase T ∘ unpack) binaryRequest :=
  bit_time ((purchase_time ht).comp unpack_time)

end Time

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

theorem spare_eq (r : Step) (u : Fin d × Bool) :
    deleted d (spare r (stamp u)).1 = (deleted d r.1).erase u ∧
      (spare r (stamp u)).2 = r.2 := by
  obtain ⟨i,b⟩ := u
  have he (m : Mask) (j : Fin d) : (m.set i.val false).getD j.val false = true ↔
      j ≠ i ∧ m.getD j.val false = true := by
    have hh := edges_set (t:=m) i
    simpa only [edges,mem_filter,mem_erase,mem_univ,true_and] using
      (show j ∈ edges d (m.set i.val false) ↔ j ∈ (edges d m).erase i by rw [hh]; simp only [mem_erase])
  constructor
  · ext v
    obtain ⟨j,a⟩ := v
    cases b <;> cases a <;> simp only [mem_erase,mem_deleted,stamp,spare,flagged,Bool.false_eq_true,ite_true,ite_false,he] <;> simp
  · cases b <;> rfl

theorem scan_stops {T : Tests} {s : Step}
    (ht : accept (request G c p) s (scan T (request G c p,s)) ≠ true)
    {r : Step} (hr : r ∈ T (request G c p,s.1)) (u : Fin d × Bool) :
    accept (request G c p) s (spare r (stamp u)) ≠ true := by
  intro hh
  let a := request G c p
  have len : a.1.1.2.length = d := by simp [a,request,config,encode]
  have hv : spare r (stamp u) ∈ (options T a s).filter (accept a s) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,?_⟩,hh⟩
    rw [len]
    exact List.mem_map.mpr ⟨stamp u,(mem_labels _).mpr ⟨u,rfl⟩,rfl⟩
  apply ht
  apply (List.mem_filter.mp (show scan T (a,s) ∈
      (options T a s).filter (accept a s) from ?_)).2
  change ((options T a s).filter (accept a s)).getD 0 start ∈ _
  cases he : (options T a s).filter (accept a s) with
  | nil => simp [he] at hv
  | cons => simp

end Correct
end ForestBCR.Poly.Deletion
