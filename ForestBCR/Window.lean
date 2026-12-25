import ForestBCR.Suffix

/-!
# Last-window estimate as a telescoping inequality

Only one witness is needed for each demand in each row. It is enough
to use the largest comparison value at a phase boundary. This avoids
selecting a joint distribution on continuous sample positions.
-/

noncomputable section
namespace ForestBCR.Window
open Finset Network
open scoped Classical

def area (m C k z : ℝ) := max (z - k) 0 * (m * (z + k) / 2 - C)

theorem step {m C k y z d b : ℝ} (hm : 0 ≤ m) (hy : y ≤ z)
    (hb : 0 ≤ b) (hd : z*m ≤ C + b) (he : z-y ≤ d) (hd' : 0 ≤ d) :
    area m C k z - area m C k y ≤ d * b := by
  by_cases hk : z ≤ k
  · rw [area,area,max_eq_right (sub_nonpos.mpr hk),max_eq_right (sub_nonpos.mpr (hy.trans hk))]
    simpa using mul_nonneg hd' hb
  have hk' := le_of_not_ge hk
  unfold area
  rw [max_eq_left (sub_nonneg.mpr hk')]
  rcases le_total k y with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hy)
    have h₂ := mul_le_mul_of_nonneg_right he hb
    have h₃ := mul_nonneg hm (sq_nonneg (z-y))
    linarith
  rw [max_eq_right (sub_nonpos.mpr h)]
  have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk')
  have h₂ := mul_le_mul_of_nonneg_right (show z-k ≤ d by linarith) hb
  linarith [mul_nonneg hm (sq_nonneg (z-k))]

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {x c : E → ℝ} {L : List (Phase V E)}
    {P : Finset E} {i : D} {r : V}

def len (G : Network V E D) (L : List (Phase V E)) (i : D) (r : V) :=
  integrate L (fun Q => G.third Q i r)

theorem len_nn (hist : G.History x P c L) (i : D) (r : V) : 0 ≤ len G L i r := by
  induction hist with
  | done => simp [len,integrate]
  | next ht _ _ _ ih => exact add_nonneg (mul_nonneg ht (by dsimp only [third]; split <;> simp)) ih

def allowance (G : Network V E D) (i : D) (r : V) (Q : Finset E) :=
  i ∈ G.separated Q ∧ G.part Q r ∈ G.act Q ∧ G.part Q r ≠ G.part Q (G.first i)
     ∧ G.part Q r ≠ G.part Q (G.second i)

omit [LinearOrder D] [Fintype D] in
theorem phi_nn (hist : G.History x P c L) (r v) : 0 ≤ G.phi L r v := by
  induction hist with
  | done => simp [phi,integrate]
  | next hs _ _ _ ih => exact add_nonneg (mul_nonneg hs (G.cut_nn _ _ _)) ih

theorem accum (hist : G.History x P c L)
    {m C N : ℝ} {f : Finset E → ℝ} (hn : 0 ≤ N) (hm : 0 ≤ m) (k y : ℝ)
    (hy : y + len G L i r ≤ N) (φ : V → ℝ)
    (hφ : ∀ a ∈ L, ∀ v ∉ G.part a.prior r, y + G.phi L r v ≤ φ v)
    (hf : ∀ a ∈ L, 0 ≤ f a.prior)
    (hb : ∀ a ∈ L, allowance G i r a.prior →
      ∀ z, z ≤ N → (∀ v ∉ G.part a.prior r, z ≤ φ v) → z * m ≤ C + N * f a.prior) :
    area m C k (y + len G L i r) - area m C k y ≤ N * integrate L f := by
  induction hist generalizing y with
  | done => simp [len,integrate]
  | @next P c t e L ht _ _ tail ih =>
    let p : Phase V E := ⟨P,G.growing x P,t,e⟩
    let z := y + t * G.third P i r
    have hfac (v) (hv : v ∉ G.part P r) : G.third P i r ≤ G.cutDist P r v := by
      have hh : G.part P r ≠ G.part P v :=
        fun he => hv (he.symm ▸ G.self_part P v)
      rw [cutDist_eq _ _ _ _ hh]
      unfold third
      split
      next h => rw [ite_eq_left h.2.1];split <;> norm_num
      split <;> split <;> norm_num
    have hp : p ∈ p :: L := List.mem_cons_self ..
    have hall (v) (hv : v ∉ G.part P r) : z + G.phi L r v ≤ φ v := by
      have hh := hφ p hp v hv
      simp only [phi,integrate,List.map_cons,List.sum_cons] at hh
      unfold z phi integrate
      linarith [mul_le_mul_of_nonneg_left (hfac v hv) ht]
    have hy' : z + len G L i r ≤ N := by
      unfold z
      rw [add_assoc]
      exact hy
    have hi := ih z hy' (fun a ha v hv =>
      hall v (fun hv' => hv (part_grow ((subset_insert e P).trans (tail.prefix ha)) _ hv')))
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))
      (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    have hh : area m C k z - area m C k y ≤ t * (N * f P) := by
      have hnn := mul_nonneg hn (show 0 ≤ f P from hf p hp)
      by_cases h : allowance G i r P
      · have hz : z = y + t := by unfold allowance at h;unfold z third;rw [ite_eq_left h,mul_one]
        have hh := hb p hp h z (by linarith only [hy',len_nn tail i r]) (fun v hv => by
          have h₁ := phi_nn tail r v
          exact le_trans (le_add_of_nonneg_right h₁) (hall v hv))
        exact step hm (by linarith only [ht,hz]) hnn hh (by linarith only [hz]) ht
      · have hz : z = y := by unfold allowance at h;unfold z third;rw [ite_eq_right h];ring
        rw [hz,sub_self];exact mul_nonneg ht hnn
    change area m C k (y + (t * G.third P i r + len G L i r)) - _ ≤
      N * (t * f P + integrate L f)
    rw [← add_assoc]
    change area m C k (z + len G L i r) - _ ≤ _
    linarith only [hi,hh]

theorem bound (hist : G.History x P c L)
    {m C : ℝ} {f : Finset E → ℝ} (hm : 0 ≤ m) (hc : 0 ≤ C)
    (hf : ∀ a ∈ L, 0 ≤ f a.prior)
    (hb : ∀ a ∈ L, allowance G i r a.prior →
      ∀ z, z ≤ len G L i r → (∀ v ∉ G.part a.prior r, z ≤ G.phi L r v) →
        z * m ≤ C + len G L i r * f a.prior) :
    (1 - Params.h/2) * len G L i r * m ≤ C + integrate L f / Params.h := by
  let N := len G L i r
  have hn : 0 ≤ N := len_nn hist i r
  have ht := accum (i:=i) (r:=r) hist hn hm ((1-Params.h)*N) 0 (by rw [zero_add]) (G.phi L r)
    (fun _ _ _ _ => by simp) hf hb
  change (1 - Params.h / 2) * N * m ≤ _
  rcases hn.eq_or_lt with he|hp
  · have hi : 0 ≤ integrate L f := by
      clear ht hb hc hm hn he N
      induction hist with
      | done => simp [integrate]
      | next h _ _ _ ih =>
        exact add_nonneg (mul_nonneg h (hf _ (List.mem_cons_self ..)))
          (ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
    rw [← he,mul_zero,zero_mul]
    exact add_nonneg hc (div_nonneg hi (by norm_num [Params.h]))
  rw [zero_add,area,area] at ht
  change max (N - _) _ * _ - _ ≤ _ at ht
  rw [max_eq_left (by unfold Params.h;linarith),max_eq_right (by unfold Params.h;linarith)] at ht
  apply le_of_mul_le_mul_left _ hp
  unfold Params.h at *
  unfold N at *
  linarith only [ht]
end ForestBCR.Window

