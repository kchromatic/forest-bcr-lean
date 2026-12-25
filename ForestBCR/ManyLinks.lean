import ForestBCR.Visits

/-! # Buying all retained contacts in any portion of a restored walk -/
noncomputable section
namespace ForestBCR.Segments
open Network Finset
open scoped Classical
variable {V E D I : Type} [Fintype V] {G : Network V E D} {c : E → ℝ}
    {l h : ℝ} {a b : ℝ → V} {A : Finset I}

structure OrderedLinks (G : Network V E D) (c : E → ℝ) (A : Finset I)
    (time : I → ℝ) (point : I → ℝ → V) : Prop where
  joins : ∀ i ∈ A, ∀ j ∈ A, time i ≤ time j →
    link G c (time j - time i) (point i) (point j)

namespace OrderedLinks
variable {time : I → ℝ} {point : I → ℝ → V} (p : OrderedLinks G c A time point)
    (hc : ∀ e, 0 ≤ c e)

include p hc
theorem portion (pre : ∀ i ∈ A, link G c (time i - l) a (point i))
    (endpt : ∀ i ∈ A, link G c (h - time i) (point i) b)
    (base : link G c (h-l) a b) :
    funds c (h-l) (fun u N => G.part N (a u) = G.part N (b u) ∧
      ∀ i ∈ A, G.part N (point i u) = G.part N (b u)) := by
  induction A using Finset.strongInductionOn generalizing h b with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h₀|hna
    · exact funds.modify base le_rfl (fun u N hu => ⟨hu,by simp [h₀]⟩)
    obtain ⟨i,hi,hh⟩ := A.exists_max_image time hna
    have hu := ih (A.erase i) (erase_ssubset hi)
      ⟨fun j hj k hk => p.joins j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)⟩
      (fun j hj => pre j (mem_of_mem_erase hj))
      (fun j hj => p.joins j (mem_of_mem_erase hj) i hi (hh j (mem_of_mem_erase hj)))
      (pre i hi)
    refine funds.join hc hu (endpt i hi) (by linarith) ?_
    intro u N M hn hm
    have hm' := enlarge hm (subset_union_right (s₁:=N))
    refine ⟨(enlarge hn.1 subset_union_left).trans hm',fun j hj => ?_⟩
    by_cases he : j = i
    · subst j;exact hm'
    exact (enlarge (hn.2 _ (mem_erase.mpr ⟨he,hj⟩)) subset_union_left).trans hm'

theorem suffix (hne : A.Nonempty) (start : ∀ i ∈ A, l ≤ time i)
    (endpt : ∀ i ∈ A, time i ≤ h) :
    funds c (h-l) (fun u N => ∀ i ∈ A, ∀ j ∈ A, G.part N (point i u) = G.part N (point j u)) := by
  obtain ⟨i,hi,hl⟩ := A.exists_min_image time hne
  obtain ⟨j,hj,hh⟩ := A.exists_max_image time hne
  have hu := p.portion hc (fun k hk => p.joins i hi k hk (hl k hk))
    (fun k hk => p.joins k hk j hj (hh k hk)) (p.joins i hi j hj (hl j hj))
  exact hu.modify (sub_le_sub (endpt _ hj) (start _ hi)) fun u N hn k hk t ht =>
    (hn.2 k hk).trans (hn.2 t ht).symm

theorem whole (pre : ∀ i ∈ A, link G c (time i) a (point i))
    (endpt : ∀ i ∈ A, time i ≤ h) (hn : 0 ≤ h) :
    funds c h (fun u N => ∀ i ∈ A, G.part N (a u) = G.part N (point i u)) := by
  rcases A.eq_empty_or_nonempty with he|hne
  · exact funds.base ∅ (by simpa [price] using hn) (by simp [he])
  obtain ⟨j,hj,hh⟩ := A.exists_max_image time hne
  have hu := p.portion hc (l:=0) (a:=a) (by simpa using pre)
    (fun k hk => p.joins k hk j hj (hh k hk)) (by simpa using pre j hj)
  exact hu.modify (by simpa using endpt j hj) fun u N hn k hk => hn.1.trans (hn.2 k hk).symm

end OrderedLinks
end ForestBCR.Segments
