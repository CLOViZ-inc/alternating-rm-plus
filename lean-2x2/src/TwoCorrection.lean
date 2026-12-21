import TwoStrict
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit

def small (z : ℕ → ℝ) (n : ℕ) := z n ^ (-(1/4:ℝ))
def logStep (z : ℕ → ℝ) (n : ℕ) := log (z (n+1))-log (z n)
def logFlux (z : ℕ → ℝ) (p : ℝ) (n : ℕ) := log (flux z p n)

/-- Remaining local estimates for an explicit correction. They must be proved
for each normalized game of interest, not postulated as new axioms. -/
structure Estimate (z : ℕ → ℝ) (p : ℝ) (ψ : ℕ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ᶠ t in atTop, |ψ t| ≤ C
  residual : ∀ᶠ t in atTop,
    |(logFlux z p (t+1)-ψ (t+1))-(logFlux z p t-ψ t)| ≤ C*small z t*logStep z t
  limit : Tendsto z atTop atTop → ∃ q, Tendsto ψ atTop (𝓝 q)

lemma estimateTop {a b p C : ℝ} {ψ : ℕ → ℝ} (h : OpenPair a b)
    (he : Estimate (L a b) p ψ C) : Tendsto (L a b) atTop atTop := by
  let z := L a b
  have hm : Monotone z := Lmono _ _
  have h1 : 0 < z 1 := (Lnonneg _ _ 0).trans_lt (strictL h 0)
  let D := C * small z 1
  have hd : 0 ≤ D := mul_nonneg he.nonneg (Real.rpow_pos_of_pos h1 _).le
  have hf : ∃ k : ℝ, ∀ᶠ t in atTop,
      k ≤ logFlux z p t - ψ t + D*log (z t) := by
    apply increments (fun t => logFlux z p t-ψ t+D*log (z t))
    filter_upwards [he.residual,eventually_ge_atTop 1] with t ht hn
    have lo : 0 < z t := h1.trans_le (hm hn)
    have hg : 0 ≤ logStep z t := sub_nonneg.mpr (Real.log_le_log lo (hm (Nat.le_succ _)))
    have hu : C * small z t ≤ D := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h1 (hm hn) (by norm_num : -(1/4:ℝ) ≤ 0)) he.nonneg
    have hh := (abs_le.mp (ht.trans (mul_le_mul_of_nonneg_right hu hg))).1
    unfold logStep at hh
    change _ ≤ (logFlux z p (t+1)-ψ (t+1)+D*log (z (t+1)))
    dsimp [z] at *
    linarith only [hh]
  obtain ⟨k,hk⟩ := hf
  by_contra bad
  have hb : BddAbove (Set.range z) := by
    by_contra h'
    apply bad
    apply hm.tendsto_atTop_atTop
    intro B
    by_contra! hn
    exact h' ⟨B,by rintro _ ⟨i,rfl⟩;exact (hn i).le⟩
  have hlim := tendsto_atTop_ciSup hm hb
  have hu : ∀ n, z n ≤ ⨆ i, z i := fun n => le_ciSup hb n
  have hp := h1.trans_le (hu 1)
  have hi := ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).mul (powCont hlim hp (p-1))
  rw [sub_self,zero_mul] at hi
  let K := k-C-D*log (⨆ i, z i)
  obtain ⟨t,ht,hk',hb',hl⟩ :=
    ((eventually_ge_atTop (1:ℕ)).and (hk.and (he.bound.and
      ((tendsto_order.1 hi).2 _ (exp_pos K))))).exists
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log (h1.trans_le (hm ht)) (hu t)) hd
  have hlow : K ≤ logFlux z p t := by
    unfold K
    linarith only [hk',(abs_le.mp hb').1,hlog]
  have hhigh : exp K ≤ flux z p t :=
    (exp_le_exp.mpr hlow).trans_eq (exp_log (fluxPositive h p t ht))
  exact not_lt_of_ge hhigh hl

lemma smallLimit {z : ℕ → ℝ} (h : Tendsto z atTop atTop) :
    Tendsto (small z) atTop (𝓝 0) := by
  have hx : Tendsto (fun t => z t ^ ((1:ℝ)/4)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually (eventually_ge_atTop 0),
      h.eventually (eventually_ge_atTop ((max b 0)^(((1:ℝ)/4)⁻¹)))] with t hn he
    exact (le_max_left b 0).trans ((Real.rpow_inv_le_iff_of_pos
       (le_max_right _ _) hn (by norm_num : (0:ℝ) < 1/4)).mp he)
  apply hx.inv_tendsto_atTop.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with n hn
  exact (Real.rpow_neg hn _).symm

lemma logStepEq {z : ℕ → ℝ} {n : ℕ} (h : 0 < z n) (h' : 0 < z (n+1)) :
    logStep z n = 4*log (small z n / small z (n+1)) := by
  unfold logStep small
  rw [Real.log_div (Real.rpow_pos_of_pos h _).ne' (Real.rpow_pos_of_pos h' _).ne',
      Real.log_rpow h,Real.log_rpow h']
  ring

lemma smallRatio {a b : ℝ} (h : OpenPair a b) (n : ℕ) (hn : 1 ≤ L a b n) :
    small (L a b) n ≤ 2*small (L a b) (n+1) := by
  let z := L a b
  have hx : 0 < z n := zero_lt_one.trans_le hn
  have hy := hx.trans (strictL h n)
  have hb : z (n+1) ≤ 2^4*z n := by
    have ht : z (n+1)-z n ≤ 8 := stepCap a b h n
    change 1 ≤ z n at hn
    linarith
  have ht := Real.rpow_le_rpow hy.le hb (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by norm_num) hx.le,← Real.rpow_natCast_mul (by norm_num)] at ht
  norm_num at ht
  change z n ^ (-(1/4:ℝ)) ≤ 2 * z (n+1) ^ (-(1/4:ℝ))
  rw [Real.rpow_neg hx.le,Real.rpow_neg hy.le,← one_div,← one_div,
     ← mul_div_assoc,div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)]
  simpa using ht

theorem driftOfEstimate {a b p C : ℝ} {ψ : ℕ → ℝ} (h : OpenPair a b)
    (he : Estimate (L a b) p ψ C) : Drift (L a b) p := by
  have ht := estimateTop h he
  obtain ⟨q,hq⟩ := he.limit ht
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((ht.eventually (eventually_ge_atTop 1)).and he.residual)
  let z := L a b
  have hh (n : ℕ) := hm (n+m) (Nat.le_add_left _ _)
  have hp (n : ℕ) : 0 < z (n+m) := zero_lt_one.trans_le (hh n).1
  have hs : Tendsto (fun n => ψ (n+m)-q) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat m).mpr hq).sub_const q
  have estimate := Bridge.positive_from_drift
    (fun n => logFlux z p (n+m)) (fun n => ψ (n+m)-q)
    (fun n => small z (n+m)) (fun n => logStep z (n+m)) C he.nonneg
    (fun n => Real.rpow_pos_of_pos (hp n) _) ((tendsto_add_atTop_iff_nat m).mpr (smallLimit ht)) hs
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m]; exact logStepEq (hp n) ((hp n).trans (strictL h _)))
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m];exact smallRatio h _ (hh n).1)
    (fun n => by
      dsimp only; rw [Nat.add_right_comm n 1 m,show logFlux z p (n+m+1)-(ψ (n+m+1)-q)-
          (logFlux z p (n+m)-(ψ (n+m)-q)) =
          logFlux z p (n+m+1)-ψ (n+m+1)-(logFlux z p (n+m)-ψ (n+m)) by ring]
      exact (hh n).2)
  obtain ⟨K,hK,hl⟩ := estimate
  refine ⟨K,hK,(tendsto_add_atTop_iff_nat m).mp (hl.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact exp_log (fluxPositive h p _ (Nat.add_pos_left hn m))
end Two
#print axioms Two.estimateTop
#print axioms Two.driftOfEstimate
