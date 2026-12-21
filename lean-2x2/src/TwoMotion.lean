import TwoExact
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM Finset
theorem flatStolz (F G : ℕ → ℝ) (a : ℝ) (hg : Tendsto G atTop atTop)
    (l u : SeqR) (hl : Tendsto l atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 a))
    (bound : ∀ᶠ n in atTop, 0 ≤ inc G n ∧ l n * inc G n ≤ inc F n ∧ inc F n ≤ u n * inc G n) :
    Tendsto (fun n => F n/G n) atTop (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c,hbc,hca⟩ := exists_between hb
    obtain ⟨k,hk⟩ := increments (fun n => F n - c*G n) (by
      filter_upwards [bound,(tendsto_order.1 hl).1 c hca] with n hn h
      have e := (mul_le_mul_of_nonneg_right h.le hn.1).trans hn.2.1
      unfold inc at e;linarith only [e])
    have hlim := (hg.inv_tendsto_atTop.const_mul k).const_add c
    rw [mul_zero,add_zero] at hlim
    filter_upwards [hk,(tendsto_order.1 hlim).1 b hbc,hg.eventually (eventually_gt_atTop 0)] with n h hb' hg'
    apply lt_of_lt_of_le hb'
    dsimp at *
    rw [← div_eq_mul_inv,add_div' _ _ _ hg'.ne',div_le_div_iff_of_pos_right hg']
    linarith
  · intro b hb
    obtain ⟨c,hac,hcb⟩ := exists_between hb
    obtain ⟨k,hk⟩ := increments (fun n => c*G n - F n) (by
      filter_upwards [bound,(tendsto_order.1 hu).2 c hac] with n hn h
      have e := hn.2.2.trans (mul_le_mul_of_nonneg_right h.le hn.1)
      unfold inc at e;linarith only [e])
    have hlim := (hg.inv_tendsto_atTop.const_mul (-k)).const_add c
    rw [mul_zero,add_zero] at hlim
    filter_upwards [hk,(tendsto_order.1 hlim).2 b hcb,hg.eventually (eventually_gt_atTop 0)] with n h hb' hg'
    apply lt_of_le_of_lt _ hb'
    dsimp at *
    rw [← div_eq_mul_inv,add_div' _ _ _ hg'.ne',div_le_div_iff_of_pos_right hg']
    linarith

lemma logsOrder {R : SeqR} {d r : ℝ} (lr : Scaled R d r) (hr : 0 < r)
    (ht : Tendsto R atTop atTop) :
    Tendsto (fun n : ℕ => log (R n)/log n) atTop (𝓝 d) := by
  have z := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (((Real.continuousAt_log hr.ne').tendsto.comp lr).mul z.inv_tendsto_atTop).add_const d
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually (eventually_gt_atTop 0)] with n hn hR
  have u : 1 < (n:ℝ) := by exact_mod_cast hn
  have t : 0 < (n:ℝ) := by linarith
  change log (R n/(n:ℝ)^d)*(log n)⁻¹+d = _
  rw [Real.log_div hR.ne' (rpow_pos_of_pos t d).ne',Real.log_rpow t]
  have hl := Real.log_pos u
  field_simp

def motion (x : SeqR) := partialSum (fun t => inc x t ^ 2)
def mc (x R : SeqR) (n : ℕ) :=
  AltRM.f (x n)*AltRM.f (x (n+1))*(1+R n/R (n+1))

lemma motionBound {x R : SeqR} {n : ℕ} (h : 0 < R n) (hm : R n ≤ R (n+1))
    (w : ℝ) (hg : (R (n+1)+R n)*inc R n = AltRM.f (x n)*w^2)
    (hj : inc x n = jumpCoef x R n*w) :
    0 ≤ logStep R n ∧ mc x R n*(R n/R (n+1))*logStep R n ≤ inc (motion x) n ∧
    inc (motion x) n ≤ mc x R n*logStep R n := by
  have hp := h.trans_le hm
  have e : inc (motion x) n = mc x R n*(1-R n/R (n+1)) := by
    have k : inc (motion x) n = inc x n ^ 2 := by simp [inc,motion,partialSum,sum_range_succ]
    rw [k,hj,jumpCoef,mc,mul_pow,div_pow,mul_pow,radsq]
    unfold inc at hg
    field_simp
    linear_combination -(AltRM.f (x n)*AltRM.f (x (n+1)) * R (n+1)^2) * hg
  have cp : 0 < mc x R n := mul_pos (mul_pos (fpos _) (fpos _)) (by positivity)
  have l := Real.log_le_sub_one_of_pos (div_pos h hp)
  have u := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div h.ne' hp.ne'] at l
  rw [log_div hp.ne' h.ne'] at u
  rw [e,logStep,mul_assoc (mc x R n)]
  refine ⟨sub_nonneg.mpr (Real.log_le_log h hm),mul_le_mul_of_nonneg_left ?_ cp.le,
    mul_le_mul_of_nonneg_left (by linarith only [l]) cp.le⟩
  apply (mul_le_mul_of_nonneg_left u (div_pos h hp).le).trans
  apply le_of_eq; field_simp; all_goals ring

lemma movement {x R : SeqR} {a r d : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (lr : Scaled R d r) (hr : 0 < r) (ht : Tendsto R atTop atTop) (hm : Monotone R)
    (hs : Tendsto (fun n => R n/R (n+1)) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∃ w : ℝ, (R (n+1)+R n)*inc R n = AltRM.f (x n)*w^2 ∧
      inc x n = jumpCoef x R n*w) :
    Tendsto (fun n : ℕ => motion x n/log n) atTop (𝓝 (2*AltRM.f a^2*d)) := by
  have cu : Tendsto (mc x R) atTop (𝓝 (2*AltRM.f a^2)) := by
    rw [show 2*AltRM.f a^2 = AltRM.f a*AltRM.f a*(1+1) by ring]
    exact ((flim hx).mul (flim (hx.comp (tendsto_add_atTop_nat 1)))).mul (hs.const_add 1)
  have cl := cu.mul hs
  rw [mul_one] at cl
  have g : Tendsto (fun n => log (R n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have lim := flatStolz (motion x) _ _ g _ _ cl cu (by
    filter_upwards [h,ht.eventually (eventually_gt_atTop 0)] with n hn hn'
    obtain ⟨w,hg,hj⟩ := hn
    exact motionBound hn' (hm (Nat.le_succ n)) w hg hj)
  apply (lim.mul (logsOrder lr hr ht)).congr'
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem Far.movementLaw {a b : ℝ} (h : Far a b) :
    Tendsto (fun n : ℕ => motion (X (normal a b)) n/log n) atTop (𝓝 (2*AltRM.f a^2*delta a b)) ∧
    Tendsto (fun n : ℕ => motion (Y (normal a b)) n/log n) atTop (𝓝 (2*AltRM.f b^2*delta a b)) := by
  obtain ⟨hx,hy,r,s,hr,hs,lr,ls⟩ := h.regime
  have bnd := stops h.op h.en hx hy
  let A := normal a b
  constructor
  · apply movement hx lr hr h.hr (monoR _) h.slow.1
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h.valid,bnd] with t hu hb
    exact ⟨_,stepExact _ _ _ (posP A t) (posP A (t+1)) hu.1 hb.1⟩
  · apply movement hy ls hs h.hs (monoS _) h.slow.2
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h.valid,bnd] with t hu hb
    exact ⟨_,stepExact _ _ _ (posQ A t) (posQ A (t+1)) hu.2.1 hb.2⟩
end Two
#print axioms Two.Far.movementLaw
