import ForestBCR.PolyGreedy

/-!
# Correctness of the greedy machine

The code is related to the abstract greedy recursion by membership in the
current list. This permits any ordering of the enumeration and even repeated
list entries. Equal scores are broken by a fixed lexicographic order.
-/
namespace ForestBCR.Poly
open Triples Pruning.Run Finset
open scoped Classical

section Generic
variable {U D : Type} [LinearOrder U] {d : Trial U D}
  {w : U → Test} {a : Request} {S : Finset U} {s r : List Test}

def Represents (w : U → Test) (s : List Test) (S : Finset U) :=
  ∀ u, u ∈ s ↔ ∃ v ∈ S, w v = u

def Values (w : U → Test) (a : Request) (d : Trial U D) (S : Finset U) :=
  ∀ t ∈ S, (profit a (w t) : ℝ) = d.score t

theorem top_le_of_tie {x : U} (h : S.Nonempty) (hx : x ∈ S)
    (he : d.score x = d.score (d.top S h)) : d.top S h ≤ x := by
  let v := (S.image d.score).max' (h.image d.score)
  let M := S.filter fun t => d.score t = v
  have hh : d.top S h ∈ M := min'_mem _ _
  exact min'_le M x (mem_filter.mpr ⟨hx,he.trans (mem_filter.mp hh).2⟩)

theorem greedy_stable (d : Trial U D) (S : Finset U) (n k : ℕ)
    (hn : S.card ≤ n) (hk : S.card ≤ k) : d.greedy n S = d.greedy k S := by
  induction n generalizing S k with
  | zero =>
    have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    cases k <;> simp [h,Trial.greedy]
  | succ n ih =>
    cases k with
    | zero =>
      have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      simp [h,Trial.greedy]
    | succ k =>
      rw [Trial.greedy,Trial.greedy]
      by_cases h : S.Nonempty
      · rw [dite_eq_left h,dite_eq_left h]
        have hs : d.remaining S (d.top S h) ⊂ S :=
          (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨_,(d.top_spec S h).1,d.excluded _ _⟩
        have := card_lt_card hs
        simp only [ih _ k (by omega : (d.remaining S (d.top S h)).card ≤ n) (by omega)]
      · simp [h]

theorem defeats_eq (ho : ∀ i j, before (w i) (w j) = true ↔ i < j)
    (hv : Values w a d S) {i j : U} (hi : i ∈ S) (hj : j ∈ S) :
    defeats a (w i) (w j) = true ↔
      d.score j < d.score i ∨ (d.score j = d.score i ∧ i ≤ j) := by
  simp only [defeats,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,ho,not_lt,← hv i hi,← hv j hj,
    Rat.cast_lt,Rat.cast_inj]

theorem firstWin_eq (ho : ∀ i j, before (w i) (w j) = true ↔ i < j)
    (hv : Values w a d S) (hs : Represents w s S) (h : S.Nonempty) :
    0 < (winners a s).length ∧ firstWin a s = w (d.top S h) := by
  let e := d.top S h
  obtain ⟨he,hmax⟩ := d.top_spec S h
  have htop : w e ∈ winners a s := by
    refine List.mem_filter.mpr ⟨(hs _).mpr ⟨e,he,rfl⟩,List.all_eq_true.mpr ?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (hs _).mp hx
    rw [defeats_eq ho hv he hj]
    rcases (hmax _ hj).lt_or_eq with h'|h'
    · exact .inl h'
    · exact .inr ⟨h',top_le_of_tie h hj h'⟩
  have hl := List.length_pos_of_mem htop
  obtain ⟨hm,hc⟩ := List.mem_filter.mp (firstWin_mem a _ hl)
  obtain ⟨i,hi,hi'⟩ := (hs _).mp hm
  rw [← hi'] at hc
  have hh := List.all_eq_true.mp hc _ ((hs _).mpr ⟨e,he,rfl⟩)
  rw [defeats_eq ho hv hi he] at hh
  have ht := hh.resolve_left (not_lt.mpr (hmax i hi))
  exact ⟨hl,hi'.symm.trans (congrArg w (ht.2.antisymm (top_le_of_tie h hi ht.1.symm)))⟩

omit [LinearOrder U] in
theorem available_cons (hcl : ∀ i j, overlap (w i) (w j) = true ↔ d.clashes i j)
    (hs : Represents w (available a r) S) (e : U) :
    Represents w (available a (w e :: r)) (d.remaining S e) := by
  intro u
  have hf : u ∈ available a (w e :: r) ↔
      u ∈ available a r ∧ ¬ overlap (w e) u = true := by
    simp only [available,List.mem_filter,List.all_cons,Bool.and_eq_true,
      Bool.not_eq_true',← Bool.not_eq_true]
    tauto
  rw [hf,hs]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    exact ⟨t,mem_filter.mpr ⟨ht,mt (hcl _ _).mpr hn⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,(mem_filter.mp ht).1,rfl⟩,mt (hcl _ _).mp (mem_filter.mp ht).2⟩

theorem iterate_members (ho : ∀ i j, before (w i) (w j) = true ↔ i < j)
    (hcl : ∀ i j, overlap (w i) (w j) = true ↔ d.clashes i j)
    (n : ℕ) (hv : Values w a d S) (hs : Represents w (available a r) S) (x : Test) :
    x ∈ (takeOne a)^[n] r ↔ x ∈ r ∨ ∃ t ∈ d.greedy n S, w t = x := by
  induction n generalizing r S with
  | zero => simp [Trial.greedy]
  | succ n ih =>
    rw [Trial.greedy,Function.iterate_succ_apply]
    by_cases h : S.Nonempty
    · rw [dite_eq_left h]
      let e := d.top S h
      have he := (d.top_spec S h).1
      obtain ⟨hpos,hw⟩ := firstWin_eq ho hv hs h
      have hp : 0 < profit a (w e) ↔ 0 < d.score e := by
        rw [← hv e he,Rat.cast_pos]
      by_cases hh : 0 < d.score e
      · have ht : takeOne a r = w e :: r := by
          simp only [takeOne,hw,show d.top S h = e from rfl,Bool.and_eq_true,decide_eq_true_eq,hpos,hp.mpr hh,and_self,
            ite_true]
        have hv' : Values w a d (d.remaining S e) :=
          fun i hi => hv _ (mem_filter.mp hi).1
        rw [ht,ih hv' (available_cons hcl hs e)]
        simp only [show d.top S h = e from rfl,hh,ite_true,List.mem_cons,mem_insert]
        constructor
        · rintro ((rfl|hr)|⟨t,ht,rfl⟩)
          · exact .inr ⟨e,Or.inl rfl,rfl⟩
          · exact .inl hr
          · exact .inr ⟨t,Or.inr ht,rfl⟩
        · rintro (hr|⟨t,ht,rfl⟩)
          · exact .inl (Or.inr hr)
          rcases ht with rfl|ht
          · exact .inl (Or.inl rfl)
          · exact .inr ⟨t,ht,rfl⟩
      · have ht : takeOne a r = r := by
          simp only [takeOne,hw,show d.top S h = e from rfl,Bool.and_eq_true,decide_eq_true_eq,hpos,mt hp.mp hh,and_false,
            ite_false]
        rw [ht,Function.iterate_fixed ht]
        simp [show d.top S h = e from rfl,hh]
    · have hnil : available a r = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        obtain ⟨t,ht,_⟩ := (hs u).mp hu
        exact h ⟨t,ht⟩
      have ht : takeOne a r = r := by simp [takeOne,hnil,winners]
      rw [ht,Function.iterate_fixed ht]
      simp [h]

theorem chosen_rep (hw : Function.Injective w)
    (ho : ∀ i j, before (w i) (w j) = true ↔ i < j)
    (hcl : ∀ i j, overlap (w i) (w j) = true ↔ d.clashes i j)
    (hv : Values w a d S) (hs : Represents w (candidates a) S) :
    Represents w (chosen a) (d.greedy S.card S) := by
  have he : (candidates a).toFinset = S.image w := by
    ext x; rw [List.mem_toFinset,mem_image,hs]
  have hlen := List.toFinset_card_le (candidates a)
  rw [he,card_image_of_injective S hw] at hlen
  have ha : Represents w (available a []) S := by simpa [available] using hs
  intro x
  rw [chosen,iterate_members ho hcl _ hv ha,greedy_stable d S _ _ hlen le_rfl]
  simp

end Generic

@[instance_reducible]
def lexTriples (d : ℕ) : LinearOrder (Triple (Fin d)) :=
  LinearOrder.lift' (fun u => toLex (u.1.val,toLex (u.2.1.val,u.2.2)))
    (by
      intro i j h
      apply code_injective
      exact congrArg (fun u => ((ofLex u).1,ofLex (ofLex u).2)) h)

theorem before_eq {d : ℕ} (u v : Triple (Fin d)) :
    before (code u) (code v) = true ↔ @LT.lt _ (lexTriples d).toLT u v := by
  change _ ↔ toLex (u.1.val,toLex (u.2.1.val,u.2.2)) <
    toLex (v.1.val,toLex (v.2.1.val,v.2.2))
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp [code,stamp,Prod.Lex.lt_iff,Bool.lt_iff]

end ForestBCR.Poly
