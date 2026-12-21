import Check
import Global
noncomputable section
namespace Bridge
open Filter Topology Real Finset

-- Lemmas 1 & 4: measured growth, telescoping and local entry.
theorem balance (R S f a b : ℕ → ℝ) (C M : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, |f t| ≤ M)
    (he : ∀ t, f (t+1) - f t = a t - b t)
    (hr : ∀ t, R (t+1) - R t ≤ C * a t)
    (hs : ∀ t, b t ≤ C * (S (t+1) - S t)) (n : ℕ) :
    R n - R 0 ≤ C^2*(S n - S 0) + 2*C*M := by
  have h : R n - R 0 ≤ C^2*(S n-S 0) + C*(f n-f 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      nlinarith only [ih,hr n,mul_le_mul_of_nonneg_left (hs n) hC,
        congrArg (fun r : ℝ => C*r) (he n)]
  nlinarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp (hf n)).2 hC,
    mul_le_mul_of_nonneg_left (abs_le.mp (hf 0)).1 hC]

theorem logEnvelope (L H E : ℕ → ℝ) (c C K : ℝ) (hc : 0 < c)
    (hL : ∀ n, 1 ≤ L n) (hC : 0 ≤ C)
    (hl : ∀ n, c*L n*E n ≤ H n + K)
    (hd : ∀ n, H (n+1)-H n ≤ C*(log (L (n+1))-log (L n))) :
    ∃ A : ℝ, ∀ n, L n * E n ≤ A * (1+log (L n)) := by
  refine ⟨(C+|H 0+K|)/c,fun n => ?_⟩
  have h : H n - H 0 ≤ C*(log (L n)-log (L 0)) := by
    induction n with
    | zero => simp
    | succ n ih => linarith [hd n]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith only [hl n,h,le_abs_self (H 0+K),hC,
    mul_nonneg hC (log_nonneg (hL 0)),
    mul_nonneg (abs_nonneg (H 0+K)) (log_nonneg (hL n))]

-- Connect the local barrier lemma to actual growth of length, given a lower
-- bound on increments in terms of the local coordinate energy.
theorem polynomial (L F : ℕ → ℝ) (K c : ℝ)
    (hK : 0 ≤ K) (hc : 0 < c) (hl : ∀ t, 0 < L t) (hm : Monotone L)
    (h₀ : c ≤ F 0 * (L 0)^K)
    (h : ∀ t, c ≤ F (t+1) * (L (t+1))^K ∨
      (0 < L t ∧ 0 < L (t+1) ∧ 0 < F t ∧ 0 < F (t+1) ∧
      log (F t) - log (F (t+1)) ≤ K * (log (L (t+1)) - log (L t))))
    (hf : ∀ t, F t ≤ (L (t+1)-L t)*L t^2) :
    Tendsto L atTop atTop := by
  have lb := AltRM.barrier F L K c h₀ h
  have hp := AltRM.growth L K c hK hl hm (by
    intro t
    rw [Real.rpow_add (hl t), Real.rpow_two]
    nlinarith only [lb t,mul_le_mul_of_nonneg_right (hf t) (Real.rpow_pos_of_pos (hl t) K).le])
  apply tendsto_atTop.2
  intro b
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  filter_upwards [hlim.eventually (eventually_gt_atTop ((max b 0)^(K+3)))] with n hn
  by_contra! hx
  exact (not_lt_of_ge (hp n)) (lt_of_le_of_lt
    (Real.rpow_le_rpow (hl n).le (hx.le.trans (le_max_left b 0)) (by linarith)) hn)

-- Reparametrize the final error by U = L^(-1/4).
theorem positive_from_drift (Y Ψ U D : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hu : ∀ n, 0 < U n) (hlim : Tendsto U atTop (𝓝 0))
    (hp : Tendsto Ψ atTop (𝓝 0))
    (hd : ∀ n, D n = 4*log (U n/U (n+1)))
    (hr : ∀ n, U n ≤ 2*U (n+1))
    (h : ∀ n, |(Y (n+1)-Ψ (n+1))-(Y n-Ψ n)| ≤ C*U n*D n) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n => exp (Y n)) atTop (𝓝 K) := by
  apply GlobalRM.positive_limit Y Ψ (fun n => (8*C)*U n) _ hp
  · intro n
    apply le_trans (h n)
    have pos : 0 ≤ C*U n := mul_nonneg hc (hu n).le
    by_cases p : C = 0
    · simp [p]
    have hpos := mul_pos (lt_of_le_of_ne hc (Ne.symm p)) (hu n)
    have hn : 0 ≤ D n := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h n)) hpos
    have hh := Real.log_le_sub_one_of_pos (div_pos (hu n) (hu (n+1)))
    have hs : D n/4+1 ≤ U n/U (n+1) := by linarith [hd n]
    have hh' := (le_div_iff₀ (hu (n+1))).mp hs
    nlinarith only [mul_le_mul_of_nonneg_left (hr n) (mul_nonneg hc hn),
      mul_le_mul_of_nonneg_left hh' hc]
  · simpa using hlim.const_mul (8*C)

-- Theorem 3: directly link a shifted bound in the bounded branch to the endpoint.
theorem endpoint (G : ℕ → ℝ) (h : (∃ (W w : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ n in atTop, 0 ≤ G n ∧ W n*G n ≤ w n*C ∧ 0 < W n ∧ (n:ℝ)*w n ≤ 2*W n) ∨
    (∃ a b : ℝ, (a ≠ 1/2 ∨ b ≠ 1/2) ∧ GlobalRM.PowerBound G (GlobalRM.beta a b))) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * G n) atTop (𝓝 0) := by
  apply GlobalRM.all_fixed
  rcases h with ⟨W,w,C,hc,hb⟩ | ha
  · exact Or.inl (GlobalRM.bounded_average G W w C hc hb)
  · exact Or.inr ha

end Bridge
end
#print axioms Bridge.balance
#print axioms Bridge.logEnvelope
#print axioms Bridge.polynomial
#print axioms Bridge.positive_from_drift
#print axioms Bridge.endpoint
