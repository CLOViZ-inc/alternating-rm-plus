import Orbit
noncomputable section
namespace Two
open Real Filter Topology Finset GlobalRM

lemma increments (F : ℕ → ℝ) (h : ∀ᶠ t in atTop, F t ≤ F (t+1)) :
    ∃ c, ∀ᶠ t in atTop, c ≤ F t := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  refine ⟨F n,eventually_atTop.2 ⟨n,?_⟩⟩
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact ih.trans (hn t ht)

/-- Stolz with eventual growth; no monotonicity requirement on the numerator. -/
theorem stolz (F G : ℕ → ℝ) (a : ℝ) (hg : Tendsto G atTop atTop)
    (hm : ∀ᶠ n in atTop, G n < G (n+1))
    (hd : Tendsto (fun n => (F (n+1)-F n)/(G (n+1)-G n)) atTop (𝓝 a)) :
    Tendsto (fun n => F n/G n) atTop (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c,hbc,hca⟩ := exists_between hb
    obtain ⟨k,hk⟩ := increments (fun n => F n - c*G n) (by
      filter_upwards [hm,(tendsto_order.1 hd).1 c hca] with n hn h
      linarith only [(lt_div_iff₀ (sub_pos.mpr hn)).mp h])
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
      filter_upwards [hm,(tendsto_order.1 hd).2 c hac] with n hn h
      linarith only [(div_lt_iff₀ (sub_pos.mpr hn)).mp h])
    have hlim := (hg.inv_tendsto_atTop.const_mul (-k)).const_add c
    rw [mul_zero,add_zero] at hlim
    filter_upwards [hk,(tendsto_order.1 hlim).2 b hcb,hg.eventually (eventually_gt_atTop 0)] with n h hb' hg'
    apply lt_of_le_of_lt _ hb'
    dsimp at *
    rw [← div_eq_mul_inv,add_div' _ _ _ hg'.ne',div_le_div_iff_of_pos_right hg']
    linarith

lemma powCont {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun n => (f n)^p) atTop (𝓝 (a^p)) := by
  rw [Real.rpow_def_of_pos ha]
  apply (((Real.continuousAt_log ha.ne').tendsto.comp h).mul_const p).rexp.congr'
  filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
  exact (Real.rpow_def_of_pos hn _).symm

lemma powInc (x y p : ℝ) (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    p*((y-x)/y) ≤ (y^p-x^p)/x^p ∧ (y^p-x^p)/y^p ≤ p*((y-x)/x) := by
  have logBound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      log u - log v ≤ (u-v)/v := by
    rw [sub_div,div_self hv.ne',← Real.log_div hu.ne' hv.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hv)
  have lx := logBound (x^p) (y^p) (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)
  have ly := logBound (y^p) (x^p) (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)
  rw [log_rpow hx,log_rpow hy] at lx ly
  have hx' := mul_le_mul_of_nonneg_left (logBound x y hx hy) hp.le
  have hy' := mul_le_mul_of_nonneg_left (logBound y x hy hx) hp.le
  rw [← neg_sub y x, neg_div] at hx'
  rw [← neg_sub (y^p) (x^p),neg_div] at lx
  constructor <;> linarith only [hx',hy',lx,ly]

lemma powDiff (d : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (((n:ℝ)+1)^(d+1)-(n:ℝ)^(d+1))/(n:ℝ)^d)
      atTop (𝓝 (d+1)) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 (1:ℝ)) := by
    have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have x : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [add_div,div_self x.ne',one_div];rfl
  have lo := h.inv₀ one_ne_zero
  have up := powCont h zero_lt_one (d+1)
  rw [inv_one] at lo
  rw [Real.one_rpow] at up
  have lo' := lo.const_mul (d+1)
  have up' := up.const_mul (d+1)
  rw [mul_one] at lo' up'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo' up'
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have x : 0 < (n:ℝ) := by exact_mod_cast hn
    have y : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨l,u⟩ := powInc _ _ _ x y (show 0 < d+1 by positivity)
    rw [add_sub_cancel_left,Real.rpow_add x,Real.rpow_one] at l u
    have hnd := rpow_pos_of_pos x d
    have hny := rpow_pos_of_pos y (d+1)
    try dsimp
  · rw [inv_div,Real.rpow_add x,Real.rpow_one]
    rw [← mul_div_assoc,div_le_div_iff₀ y (mul_pos hnd x)] at l
    rw [← mul_div_assoc,div_le_div_iff₀ y hnd]
    linarith only [l]
  · rw [Real.div_rpow y.le x.le, Real.rpow_add x,Real.rpow_one]
    rw [← mul_div_assoc,div_le_div_iff₀ hny x] at u
    rw [← mul_div_assoc,div_le_div_iff₀ hnd (mul_pos hnd x)]
    linarith only [mul_le_mul_of_nonneg_right u hnd.le]

def partialSum (u : ℕ → ℝ) (n : ℕ) := ∑ t ∈ range n, u t
lemma sumAsymptotic (u : ℕ → ℝ) {d a : ℝ} (hd : 0 < d)
    (h : Tendsto (fun n : ℕ => u n/(n:ℝ)^d) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => partialSum u n/(n:ℝ)^(d+1)) atTop (𝓝 (a/(d+1))) := by
  have hp : 0 < d+1 := by positivity
  apply stolz _ _ _ (powInfinity _ hp)
  · exact Eventually.of_forall fun n => rpow_lt_rpow (by positivity) (by norm_num) hp
  apply (h.div (powDiff d hd) hp.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have x : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Pi.div_apply,partialSum,sum_range_succ,add_sub_cancel_left,Nat.cast_succ]
  exact div_div_div_cancel_right₀ (rpow_pos_of_pos x d).ne' _ _
end Two
