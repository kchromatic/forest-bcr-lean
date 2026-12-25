import ForestBCR.PolySteiner
import ForestBCR.PolyLabels

/-! # Exact triple tests, purchases and scores -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Run

abbrev Test := ℕ × Tip
abbrev testEnc := encProd encUnary tipEnc
abbrev testsEnc := encList testEnc

def labels3 (u : Test) : List Tip := [(u.1,false),(u.1,true),u.2]
def triplePath (a : Request) (u : Test) :=
  steiner a (endpoint a u.1).1 (endpoint a u.1).2 (address a u.2)
def profit (a : Request) (u : Test) :=
  credit a (labels3 u) - score a.1.2 (triplePath a u)
def eligible (a : Request) (u : Test) :=
  !decide (u.1 = u.2.1) &&
    spans a (full a) (endpoint a u.1).1 (endpoint a u.1).2 (address a u.2)
def allTriples (d : ℕ) : List Test :=
  (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
    [(i,j,false),(i,j,true)]
def candidates (a : Request) := (allTriples a.1.1.2.length).filter (eligible a)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {u : I → Test}

theorem labels3_time (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => labels3 (u z)) input (encList tipEnc) :=
  (hu.fst'.prod (const false)).cons' ((hu.fst'.prod (const true)).cons' (hu.snd'.cons' (const [])))

theorem triplePath_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => triplePath (a z) (u z)) input maskEnc := by
  have e := endpoint_time ha hu.fst'
  exact steiner_time ha e.fst' e.snd' (address_time ha hu.snd')

theorem profit_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => profit (a z) (u z)) input encRat :=
  rat_sub' (credit_time ha (labels3_time hu)) (score_time.comp (ha.fst'.snd'.prod
    (triplePath_time ha hu)))

theorem eligible_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input testEnc) :
    ComputableInPolyTime (fun z => eligible (a z) (u z)) input encBool := by
  have e := endpoint_time ha hu.fst'
  have test := spans_time ha (full_time ha) e.fst' e.snd' (address_time ha hu.snd')
  exact bool_and.comp ((bool_not.comp (hu.fst'.decide_eq' hu.snd'.fst')).prod test)

theorem allTriples_time : ComputableInPolyTime allTriples encUnary testsEnc := by
  let p := fst (encProd encUnary encUnary) encUnary
  let i := p.snd'
  let j := snd (encProd encUnary encUnary) encUnary
  have b := (i.prod (j.prod (const false (encOut := encBool)))).cons'
    ((i.prod (j.prod (const true))).cons' (const []))
  exact flatMapWithInput (f := fun d i => (List.range d).flatMap fun j =>
    [(i,j,false),(i,j,true)]) range (flatMapWithInput (f := fun p j =>
      [(p.2,j,false),(p.2,j,true)]) (range.comp (fst _ _)) b)

theorem candidates_time : ComputableInPolyTime candidates requestEnc testsEnc := by
  let a := id' (encIn := requestEnc)
  exact filterWithInput (test := eligible) (allTriples_time.comp (length_list' a.fst'.fst'.snd'))
    (eligible_time (fst _ _) (snd _ _))

end Time

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

def code (u : Triple (Fin d)) : Test := (u.1.val,stamp u.2)

theorem code_injective : Function.Injective (code (d:=d)) := by
  rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ h
  simp only [code,stamp,Prod.mk.injEq,Fin.val_inj] at h
  simp [h]

theorem allTriples_iff (u : Test) :
    u ∈ allTriples d ↔ ∃ v : Triple (Fin d), code v = u := by
  rcases u with ⟨i,j,b⟩
  simp only [allTriples,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i',hi,j',hj,h⟩
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨(⟨_,hi⟩,⟨_,hj⟩,false),rfl⟩
    · exact ⟨(⟨_,hi⟩,⟨_,hj⟩,true),rfl⟩
  · rintro ⟨⟨i',j',b'⟩,h⟩
    simp only [code,stamp,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨_,i'.isLt,_,j'.isLt,?_⟩
    cases b' <;> simp

theorem connects_iff [ord : LinearOrder (Fin d)] (u : Triple (Fin d)) (S : Finset (Fin m)) :
    H.connects S (triple u) ↔
      H.G.part S (H.G.first u.1) = H.G.part S (H.G.second u.1) ∧
      H.G.part S (H.G.first u.1) = H.G.part S (H.loc u.2) := by
  constructor
  · intro h
    exact ⟨h (u.1,false) (by simp [triple]) (u.1,true) (by simp [triple]),
      h (u.1,false) (by simp [triple]) u.2 (by simp [triple])⟩
  · rintro ⟨ha,hb⟩
    have hh : ∀ v ∈ triple u, H.G.part S (H.G.first u.1) = H.holder S v := by
      intro v hv
      simp only [triple,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · rfl
      · exact ha
      · exact hb
    exact fun i hi j hj => (hh _ hi).symm.trans (hh _ hj)

theorem eligible_eq [ord : LinearOrder (Fin d)] (hg : H.G = G) (u : Triple (Fin d)) :
    eligible (request G c p) (code u) = true ↔ u ∈ H.tests := by
  have ep : endpoint (request G c p) u.1.val = ((H.G.first u.1).val,(H.G.second u.1).val) :=
    by rw [hg,endpoint_eq]
  simp only [eligible,code,ep,address_eq G c p hg,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,decide_eq_true_eq,show (stamp u.2).1 = u.2.1.val from rfl,Fin.val_inj,spans_eq,full_eq,tests,mem_filter,
    mem_univ,true_and]
  rw [← hg]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    exact ⟨_,(connects_iff u _).mpr h⟩
  · rintro ⟨S,h⟩
    obtain ⟨ha,hb⟩ := (connects_iff u S).mp h
    exact ⟨same_grow ha (subset_univ _),same_grow hb (subset_univ _)⟩

theorem candidates_eq [ord : LinearOrder (Fin d)] (hg : H.G = G) (u : Test) :
    u ∈ candidates (request G c p) ↔ ∃ t ∈ H.tests, code t = u := by
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [candidates,len,List.mem_filter,allTriples_iff]
  constructor
  · rintro ⟨⟨t,rfl⟩,h⟩
    exact ⟨t,(eligible_eq G c p hg t).mp h,rfl⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨⟨_,rfl⟩,(eligible_eq G c p hg t).mpr h⟩

def network3 (u : Triple (Fin d)) := edges m (triplePath (request G c p) (code u))

theorem network3_eq [ord : LinearOrder (Fin d)] (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    {u : Triple (Fin d)} (hu : u ∈ H.tests) :
    H.connects (network3 G c p u) (triple u) ∧
      price (realWeights c) (network3 G c p u) =
      price (realWeights c) (H.connection (realWeights c) u) := by
  have h := connection_optimal (realWeights c) hu
  obtain ⟨ha,hb⟩ := (connects_iff _ _).mp h.1
  have ep : endpoint (request G c p) u.1.val = ((H.G.first u.1).val,(H.G.second u.1).val) :=
    by rw [hg,endpoint_eq]
  rw [hg] at ha hb
  obtain ⟨h₁,h₂,hle⟩ := steiner_correct G c p hc ha hb
  unfold network3 triplePath code
  rw [ep,address_eq G c p hg]
  have hc' := (connects_iff (H:=H) u _).mpr (by rw [hg]; exact ⟨h₁,h₂⟩)
  rw [hg]
  exact ⟨hc',hle.antisymm (h.2 _ hc')⟩

theorem profit_eq (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L) {u : Triple (Fin d)} :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) → u ∈ H.tests →
      (profit (request G c p) (code u) : ℝ) = (H.tripleTrial k L (realWeights c)).score u := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk hu
  have hne : u.1 ≠ u.2.1 := by
    have hh := (eligible_eq G c p hg u).mpr hu
    simp only [eligible,code,stamp,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      decide_eq_true_eq,Fin.val_inj] at hh
    exact hh.1
  let l := [(u.1,false),(u.1,true),u.2]
  have hl : l.Nodup := by
    have ht (b) : (u.1,b) ≠ u.2 := fun h => hne (congrArg Prod.fst h)
    simp [l,ht]
  have ht := credit_eq G c p hg hw hl hs hk
  have h₃ : l.toFinset = triple u := by ext; simp [l,triple]
  rw [h₃] at ht
  rw [profit,Rat.cast_sub,show labels3 (code u) = l.map stamp from rfl,ht,
    show (request G c p).1.2 = List.ofFn c from rfl,score_price]
  exact congrArg (_ - ·) (network3_eq G c p hg hc hu).2

end Correct
end ForestBCR.Poly
