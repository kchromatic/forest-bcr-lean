import ForestBCR.ChartAlong
/-! # Exact first contact in an interpolated step -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Restoration
open Scan (Anchor anchorEnc)
open scoped Classical
noncomputable section
variable {n m k : ℕ} {J : Type}
  {G : Network (Fin n) (Fin m) (Fin k)} {L : List (Phase (Fin n) (Fin m))}
  {c x : Fin m → ℝ} {i r : Fin n} {P : Finset (Fin m)}
  {hist : G.History x P c L} {M : ℝ} {hm : 0 ≤ M} {d : Trace.Earlier G L r i J M} {q : Rule}
  {a : Trace.Test hist hm d q} {Q : Finset (Fin m ⊕ Fin m)} {l w : PathData}
  {f : Trace G c L r i} {y z u : Sample G L r} {s b v B : ℝ} {g : PathData → ℚ}

def Entry (a : Trace.Test hist hm d q) (Q : Finset (Fin m ⊕ Fin m)) (y z : Sample G L r)
    (rate v : ℝ) (x : Piece) :=
  ∀ (f : Trace G c L r i), f.followsPath hist Q → f.last = y →
    ∀ l, Matches l f → ∀ t : ℚ, 0 < t → (t : ℝ) ≤ 1 →
    ∃ h, h.followsPath hist Q ∧
      Matches (l ++ [shorten (readAt i.val l l.length) x t]) h ∧
      h.last.pt.along i = mix t (y.pt.along i) (z.pt.along i) ∧
      (t = 1 → h.last = z) ∧
      h.paid hist hm d q = f.paid hist hm d q + t*rate ∧
      (Trace.mem (i:=i) hist hm q y i a.l → Trace.mem (i:=i) hist hm q h.last i a.l → rate ≤ v)

theorem crossing {p q : ℚ} {u v c : ℝ} (hp : (p:ℝ) = u-c) (hq : (q:ℝ) = v-c)
    (h : u ≤ c) (h' : c < v) :
    Blend (fraction p q : ℝ) ∧ mix (fraction p q) u v = c := by
  have hh : 0 < v-u := sub_pos.mpr (h.trans_lt h')
  have he : (fraction p q : ℝ) = (c-u)/(v-u) := by
    rw [fraction,Rat.cast_div,Rat.cast_sub,Rat.cast_zero,Rat.cast_sub,hp,hq]
    ring_nf
  rw [he]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr h) hh.le,(div_le_one hh).mpr (by linarith)⟩,?_⟩
  unfold mix
  linarith only [div_mul_cancel₀ (c-u) hh.ne']

theorem move {rate : ℝ} {w : Piece} (he : Evaluates a g)
    (hn : 0 ≤ v) (hr : 0 ≤ rate) 
    (hc : Entry a Q y z rate v w) :
    Along a Q g y z v [w] := by
  refine ⟨hn,fun l tail f b hf hy h hcheck => ?_⟩
  let j := a.score f
  let k := z.pt.along i + a.scale * (f.paid hist hm d q + rate)
  have hj : j ≤ a.target := hf.2.1
  have step (t : ℚ) (ht : 0 < t) (ht' : (t:ℝ) ≤ 1) :
      ∃ u, u.followsPath hist Q ∧
        Matches (l ++ [shorten (readAt i.val l l.length) w t]) u ∧
        a.score u = mix t j k ∧ (t = 1 → u.last = z) ∧
        u.paid hist hm d q = f.paid hist hm d q + t*rate ∧
        (Trace.mem (i:=i) hist hm q y i a.l → Trace.mem (i:=i) hist hm q u.last i a.l → rate ≤ v) := by
    obtain ⟨u,hu,hm,hp,ht,hw,hmark⟩ := hc f hf.1 hy l h t ht ht'
    refine ⟨u,hu,hm,?_,ht,hw,hmark⟩
    unfold Trace.Test.score
    rw [hp,hw]; unfold j k Trace.Test.score; rw [hy]; unfold mix; ring
  obtain ⟨u,hu,hm',hp,ht,hw,_⟩ := step 1 zero_lt_one (by simp)
  have hw' : ∀ a : Anchor, shorten a w 1 = w := by intro a; simp [shorten]
  simp only [hw',Rat.cast_one,mix,one_mul,sub_self,zero_mul,zero_add] at hm' hp
  obtain ⟨clip,hclip,hborder,hinter⟩ := hcheck
  have ha := hborder l (w::tail) rfl
  have hb := hborder (l++[w]) tail (by simp)
  have hc' := hinter l w tail rfl
  have bound (t : ℚ) (ht₀ : 0 < t) (ht₁ : (t:ℝ) ≤ 1) (hs : mix t j k ≤ a.target)
      (hz : Fits a (l ++ [shorten (readAt i.val l l.length) w t])) :
      min (f.paid hist hm d q + t*rate) a.clip ≤ b+v := by
    rcases le_or_gt a.clip (f.paid hist hm d q) with hl|hl
    · exact (min_le_right ..).trans ((min_eq_right hl ▸ hf.2.2 : a.clip ≤ b).trans
        (le_add_of_nonneg_right hn))
    have hb' : f.paid hist hm d q ≤ b := by simpa [min_eq_left hl.le] using hf.2.2
    have hu : ∃ t' : ℚ, 0 < t' ∧ (t':ℝ) ≤ t ∧
        Fits a (l ++ [shorten (readAt i.val l l.length) w t']) ∧
        f.paid hist hm d q + t'*rate ≤ a.clip := by
      rcases le_or_gt (f.paid hist hm d q + t*rate) a.clip with h'|h'
      · exact ⟨t,ht₀,le_rfl,hz,h'⟩
      have hh := hclip _ _ hm'
      rw [hw,Rat.cast_one,one_mul] at hh
      have hr' : 0 < rate := lt_of_le_of_ne hr (by rintro he; rw [← he,mul_zero] at h';linarith)
      let s := fraction (clip l) (clip (l++[w]))
      have he : (s:ℝ) = (a.clip-f.paid hist hm d q)/rate := by
        unfold s fraction
        rw [Rat.cast_div,Rat.cast_sub,Rat.cast_zero,Rat.cast_sub,hclip l _ h,hh]
        ring_nf
      have hpos : 0 < s := Rat.cast_pos (K:=ℝ) |>.mp (he.symm ▸ div_pos (sub_pos.mpr hl) hr')
      refine ⟨s,hpos,?_,?_,?_⟩
      · rw [he,div_le_iff₀ hr']; linarith
      · have hv := hc'.2
        change Fits a (if decide (s = 0) then l else l ++ [shorten (readAt i.val l l.length) w s]) at hv
        simpa [hpos.ne'] using hv
      · rw [he,div_mul_cancel₀ _ hr'.ne']; linarith
    obtain ⟨s,hs₀,hst,hfit,hpay⟩ := hu
    obtain ⟨u',_,hm'',hp',_,hw'',hmark⟩ := step s hs₀ (hst.trans ht₁)
    have hl' : a.score u' ≤ a.target := by
      rw [hp']
      unfold mix at hs ⊢
      rcases le_total j k with h'|h'
      · linarith only [hs,mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h')]
      · linarith only [hj,mul_nonneg (Rat.cast_pos (K:=ℝ) |>.mpr hs₀).le (sub_nonneg.mpr h')]
    have hmark' := hmark (hy ▸ ha f h hj hl.le) (hfit _ hm'' hl' (hw''.le.trans hpay))
    exact (min_le_left ..).trans (add_le_add hb' ((mul_le_of_le_one_left hr ht₁).trans hmark'))

  rw [List.singleton_append,pass_cons]
  have hg := he _ _ hm'
  rw [hp] at hg
  by_cases hk : k ≤ a.target
  · have hn' : ¬ 0 < g (l++[w]) := by rw [he.opened hm',hp];exact not_lt.mpr hk
    refine ⟨u,⟨hu,hp.le.trans hk,?_⟩,Or.inr ⟨ht rfl,hm',ite_eq_right hn'⟩⟩
    rw [hw]
    exact bound 1 zero_lt_one (by simp) (by simpa [mix] using hk) (by simpa [hw'] using hb)
  have hk' : a.target < k := lt_of_not_ge hk
  have hpos : 0 < g (l++[w]) := (he.opened hm').mpr (hp.symm ▸ hk')
  have hor : a.scale ≠ 0 ∨ a.target < G.phi L r i := by
    by_cases hz : a.scale = 0
    · have h' : a.target < z.pt.along i := by simpa [k,hz] using hk'
      exact Or.inr (h'.trans_le (Trace.along_le hist _))
    exact Or.inl hz
  rw [ite_eq_left hpos]
  let t := fraction (g l) (g (l++[w]))
  obtain ⟨hst,hend⟩ := crossing (he _ _ h) hg hj hk'
  change mix t j k = a.target at hend
  change Blend (t:ℝ) at hst
  change ∃ v', _ ∧ ((a.Reached v' ∧ Matches (if decide (t = 0) then l else
    l ++ [shorten (readAt i.val l l.length) w t]) v') ∨ _)
  rcases (Rat.cast_nonneg.mp hst.1).eq_or_lt with ht0|ht0
  · have hh : a.score f = a.target := by rw [← ht0] at hend;simpa [mix] using hend
    exact ⟨f,⟨hf.1,hf.2.1,hf.2.2.trans (le_add_of_nonneg_right hn)⟩,
      Or.inl ⟨⟨hh,hor⟩,by simpa [← ht0] using h⟩⟩
  obtain ⟨u',hu',hm'',hp',_,hw'',_⟩ := step t ht0 hst.2
  refine ⟨u',⟨hu',hp'.le.trans hend.le,?_⟩,Or.inl ⟨⟨hp'.trans hend,hor⟩,?_⟩⟩
  · rw [hw'']
    apply bound t ht0 hst.2 hend.le
    have hfit := hc'.1
    change Fits a (if decide (t = 0) then l else l ++ [shorten (readAt i.val l l.length) w t]) at hfit
    simpa [ht0.ne'] using hfit
  simpa [ht0.ne'] using hm''

end
end ForestBCR.Poly.Chart
