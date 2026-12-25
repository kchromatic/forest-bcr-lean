import ForestBCR.PolyShortest

/-!
# An implementable common priority

Earlier demands have fewer phases after meeting. Equal counts are broken
by the given demand index. This requires neither event durations nor an
enumeration of arbitrary finite sets.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

def endpoint (a : Request) (i : ℕ) := a.1.1.2.getD i (0,0)
def same (a : Request) (s : Mask) (u v : ℕ) :=
  (flood a.1.1.1.1 a.1.1.1.2 s u).getD v false
def met (a : Request) (i : ℕ) (s : Mask) :=
  same a s (endpoint a i).1 (endpoint a i).2
def ticket (a : Request) (i : ℕ) :=
  (history a).countP fun p => met a i p.1
def earlier (a : Request) (j i : ℕ) :=
  decide (ticket a j < ticket a i) ||
    (decide (ticket a j = ticket a i) && decide (j < i))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {i j : I → ℕ}

theorem endpoint_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => endpoint (a z) (i z)) input linkEnc :=
  listGetDWithInput ha.fst'.fst'.snd' hi (0,0)

theorem same_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => same (a z) (s z) (i z) (j z)) input encBool :=
  listGetDWithInput (flood_time ha.fst'.fst'.fst'.fst' ha.fst'.fst'.fst'.snd' hs hi) hj false

theorem met_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun z => met (a z) (i z) (s z)) input encBool :=
  same_time ha hs (endpoint_time ha hi).fst' (endpoint_time ha hi).snd'

theorem ticket_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => ticket (a z) (i z)) input encUnary := by
  let p := fst input slotEnc
  exact countPWithInput (test := fun x j => met (a x) (i x) j.1)
    (history_time.comp ha) (met_time (ha.comp p) (hi.comp p) (snd input slotEnc).fst')

theorem earlier_time (ha : ComputableInPolyTime a input requestEnc)
    (hj : ComputableInPolyTime j input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => earlier (a z) (j z) (i z)) input encBool := by
  have x := ticket_time ha hj
  have y := ticket_time ha hi
  exact bool_or.comp ((unary_lt' x y).prod
    (bool_and.comp ((x.decide_eq' y).prod (unary_lt' hj hi))))

end Time

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n)

theorem endpoint_eq (i : Fin d) :
    endpoint (request G c p) i.val = ((G.first i).val,(G.second i).val) :=
  List.getD_ofFn _ _ _

theorem same_eq (s : Mask) (u v : Fin n) :
    same (request G c p) s u.val v.val = true ↔ G.part (edges m s) u = G.part (edges m s) v := by
  change (flood n (links G) s u.val).getD v.val false = true ↔ _
  rw [flood_correct,← Network.mem_part,mem_part_iff_eq (G.mem_parts _ u),eq_comm]

theorem met_eq (s : Mask) (i : Fin d) :
    met (request G c p) i.val s = true ↔ i ∉ G.separated (edges m s) := by
  rw [met,endpoint_eq,same_eq]
  simp [Network.separated]

@[instance_reducible]
def priorityOrder (a : Request) (d : ℕ) : LinearOrder (Fin d) :=
  LinearOrder.lift' (fun i => toLex (ticket a i.val,i.val))
    (fun _ _ h => Fin.ext (congrArg (fun z => (ofLex z).2) h))

theorem earlier_eq (a : Request) (i j : Fin d) :
    earlier a j.val i.val = true ↔ @LT.lt _ (priorityOrder a d).toLT j i := by
  change earlier a j.val i.val = true ↔ toLex (ticket a j.val,j.val) < toLex (ticket a i.val,i.val)
  simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Prod.Lex.lt_iff]
  rfl

theorem count_strict {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a → g a) (hh : ∃ a ∈ l, f a = false ∧ g a = true) :
    l.countP f < l.countP g := by
  induction l with
  | nil => simp at hh
  | cons a l ih =>
    have hm : ∀ x ∈ l, f x → g x := fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have h₀ := h a (List.mem_cons_self ..)
    rw [List.countP_cons,List.countP_cons]
    obtain ⟨b,hb,hf,hg⟩ := hh
    rcases List.mem_cons.mp hb with rfl|hb
    · have hle := List.countP_mono_left hm
      rw [hf,hg]
      simp; omega
    · have hb' := ih hm ⟨b,hb,hf,hg⟩
      cases hfa : f a <;> cases hga : g a <;> simp [hfa,hga] at h₀ ⊢ <;> omega

theorem priority_ordered {L : List (Phase (Fin n) (Fin m))}
    (hh : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) :
    letI := priorityOrder (request G c p) d
    G.Ordered L := by
  let a := request G c p
  let := priorityOrder a d
  intro b hb i hi j hj
  by_contra hn
  have ht : ticket a i.val < ticket a j.val := by
    unfold ticket a
    rw [hlog]
    apply count_strict
    · intro q hq h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      simp only [met_eq,edges_mask] at h ⊢
      intro hjs
      rcases hh.chain hb hr with hs|hs
      · exact hn (separated_anti hs hjs)
      · exact h (separated_anti hs hi)
    · refine ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
      simp only [← Bool.not_eq_true,met_eq,edges_mask,not_not]
      exact ⟨hi,hn⟩
  have hij : toLex (ticket a i.val,i.val) < toLex (ticket a j.val,j.val) := Prod.Lex.left _ _ ht
  change toLex (ticket a j.val,j.val) < toLex (ticket a i.val,i.val) at hj
  exact (not_lt_of_ge hij.le) hj

end Correct
end ForestBCR.Poly
