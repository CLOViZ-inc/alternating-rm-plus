import TwoDiverge
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology Finset
lemma capEarly {z : SeqR} {K : ℝ} (h : ∀ᶠ n in atTop, z n ≤ K) :
    ∃ C : ℝ, ∀ n, z n ≤ C := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  have b : ∀ m : ℕ, ∃ c : ℝ, ∀ t ≤ m, z t ≤ c := by
    intro m
    induction m with
    | zero => exact ⟨z 0,fun t ht => by rw [Nat.eq_zero_of_le_zero ht]⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨max c (z (m+1)),fun t ht => ?_⟩
      rcases eq_or_lt_of_le ht with e|e
      · exact e.symm ▸ le_max_right _ _
      · exact le_max_of_le_left (hc t (Nat.le_of_lt_succ e))
  obtain ⟨c,hc⟩ := b n
  exact ⟨max c K,fun t => (le_total t n).elim (fun x => le_max_of_le_left (hc _ x))
    (fun x => le_max_of_le_right (hn _ x))⟩

lemma sideBound {a : ℝ} (ha : 0 < a ∧ a < 1) {z : SeqR} {C : ℝ}
    (h : ∀ᶠ n in atTop, side a (z n) ≤ C) : ∃ B : ℝ, ∀ n, |z n| ≤ B := by
  apply capEarly (K:=max (C/a) (C/(1-a)))
  filter_upwards [h] with n hn
  rw [abs_le,neg_le]
  exact ⟨le_max_of_le_left ((le_div_iff₀ ha.1).mpr (by linarith only [(max_le_iff.mp hn).2])),
    le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr ha.2)).mpr
      (by linarith only [(max_le_iff.mp hn).1]))⟩

lemma prefixBound {a b : ℝ} (h : OpenPair a b) {C : ℝ}
    (hg : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)*Gap (normal a b) false n ≤ C) :
    (∃ B : ℝ, ∀ t, |partialSum (U a b) t| ≤ B) ∧ (∃ B : ℝ, ∀ t, |partialSum (V a b) t| ≤ B) := by
  have hp : ∀ᶠ n in atTop, phi a b (partialSum (U a b) n) (partialSum (V a b) n) ≤ C := by
    filter_upwards [hg,(admissible false).2.2,eventually_gt_atTop (0:ℕ)] with n hn hw ht
    rw [normalGap a b false _ hw.1,← phiHom _ _ _ _ _ (Nat.cast_nonneg _)] at hn
    have e (z : SeqR) : n*Mean false z n = partialSum z n := by
      simp [Mean,wt,weight,partialSum,mul_div_cancel₀,ht.ne']
    rwa [e,e] at hn
  obtain ⟨ha,hA,hb,hB,_⟩ := h
  obtain ⟨B,h'⟩ := sideBound ⟨hb,hB⟩ (z:=fun n => -partialSum (U a b) n)
    (hp.mono fun _ e => (le_add_of_nonneg_left (sideNonneg _ _ ⟨ha,hA⟩)).trans e)
  exact ⟨⟨B,fun t => by simpa only [abs_neg] using h' t⟩,sideBound ⟨ha,hA⟩
    (hp.mono fun _ e => (le_add_of_nonneg_right (sideNonneg _ _ ⟨hb,hB⟩)).trans e)⟩

lemma boundedRatio {u z : SeqR} {B : ℝ} (h : ∀ t, |u t| ≤ B)
    (hz : Tendsto z atTop atTop) : Tendsto (fun t => u t / z t) atTop (𝓝 0) := by
  have hl := hz.inv_tendsto_atTop.const_mul (-B)
  have hu := hz.inv_tendsto_atTop.const_mul B
  rw [mul_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t ht
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_le.mp (h t)).1 (inv_nonneg.mpr ht.le)
  · filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t ht
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_le.mp (h t)).2 (inv_nonneg.mpr ht.le)

lemma center {a : ℝ} {x : SeqR} {B : ℝ}
    (h : ∀ t, |partialSum (dev x a) t| ≤ B) (hx : Tendsto x atTop (𝓝 (1/2))) : a = 1/2 := by
  have he := boundedRatio h (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := stolz (partialSum (dev x a)) (fun n => (n:ℝ)) (1/2-a)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by simp)
    (by simp only [partialSum,sum_range_succ,Nat.cast_succ,add_sub_cancel_left,div_one];exact hx.sub_const a)
  linarith only [tendsto_nhds_unique hl he]

lemma readHalf (p : ℕ → Vec) (w z : SeqR) (hp : ∀ t i, 0 ≤ p t i) (h0 : ∀ i, p 0 i = 0)
    (hs : ∀ t, p (t+1) = upd (p t) (w t)) (hz : ∀ t, z (t+1) = z t + w t)
    {B : ℝ} (hb : ∀ n, |z n| ≤ B) (ht : Tendsto (fun t => len (p t)) atTop atTop) :
    Tendsto (fun t => mix (p t) true) atTop (𝓝 (1/2)) := by
  have b (n : ℕ) : |diff (p n)| ≤ 2*B :=
    Links.clipSpan (fun t => p t true) (fun t => p t false)
      (fun t => (1-mix (p t) true)*w t) (fun t => (0-mix (p t) true)*w t) z
      (h0 true) (h0 false) (fun t => by dsimp only;rw [hs];rfl) (fun t => by dsimp only;rw [hs];rfl)
      (fun t => by rw [hz];ring) B n (fun t _ => hb t)
  have h := boundedRatio b (tendsto_atTop_mono (fun t => len_le _ (hp t)) ht)
  have g := (h.add_const 1).div_const 2
  rw [zero_add] at g
  apply g.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t ht'
  have hpos := ht'.trans_le (len_le _ (hp t))
  field_simp
  unfold diff
  linarith only [(decomp _ (hp t)).1]
end Two
