import TwoSplit
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit
lemma valueZero {a b : ℝ} (h : Tendsto (X (normal a b)) atTop (𝓝 a))
    (g : Tendsto (Y (normal a b)) atTop (𝓝 b)) :
    Tendsto (value (normal a b)) atTop (𝓝 0) := by
  have e := (h.sub_const a).mul (g.sub_const b)
  simp only [sub_self,mul_zero] at e
  apply e.congr'
  filter_upwards with n
  simp only [value,pay,dot,Fintype.sum_bool,xf,yf,normal,index,if_true,if_false,Bool.false_eq_true,X,Y]
  ring
lemma eventuallyIn {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a))
    (ha : 0 < a) (hb : a < 1) :
    ∀ᶠ t in atTop, 0 < f (t+1) ∧ f (t+1) < 1 :=
  (tendsto_add_atTop_nat 1).eventually (((tendsto_order.1 h).1 0 ha).and ((tendsto_order.1 h).2 1 hb))

theorem ratioFromDrift {a b p : ℝ} (hab : OpenPair a b) (hp : 2 < p)
    (h : Drift (L a b) p) :
    Tendsto (fun t => R (normal a b) t / total (normal a b) t) atTop
      (𝓝 (2*radial b/(2*radial a+2*radial b))) := by
  let A := normal a b
  obtain ⟨hx,hy⟩ := lastLimit hab p hp h
  obtain ⟨hr,hs⟩ := divergent A (driftTop hab (by linarith) h)
  have ht : Tendsto (total A) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (lenNN _)) hr
  obtain ⟨C,hC,lim⟩ := h
  have hdt := (smallTotal hab hp ⟨C,hC,lim⟩).2
  have ht' := eventuallyPositive (Lnonneg _ _) (show 1 < p by linarith) hC lim
  have hstrict : ∀ᶠ t in atTop, total A t < total A (t+1) := by
    filter_upwards [ht'] with t ht
    exact sub_pos.mp ((sub_pos.mpr ht.2).trans_le (compareInc _ _ hab t).2)
  have lr := ratioSucc (R A) (total A) hr (monoR _) (fun t => by
    unfold inc total;linarith only [(Sp A t).1]) hdt
  have ls := ratioSucc (S A) (total A) hs (monoS _) (fun t => by
    unfold inc total;linarith only [(Rp A t).1]) hdt
  refine splitLimit (R A) (S A) (value A) _ _ (mul_pos (by norm_num) (radpos _))
    (mul_pos (by norm_num) (radpos _)) _ _ (facLim _ _ hx lr) (facLim _ _ hy ls)
    (monoR A) (monoS A) ht (valueZero hx hy) hstrict ?_
  filter_upwards [eventuallyIn hx hab.1 hab.2.1,eventuallyIn hy hab.2.2.1 hab.2.2.2.1,
    (tendsto_add_atTop_nat 1).eventually (hr.eventually (eventually_gt_atTop 0)),
    (tendsto_add_atTop_nat 1).eventually (hs.eventually (eventually_gt_atTop 0))] with n ix iy rp sp
  have a1 : dx A n = fac (R A) (X A) n * inc (R A) n :=
    coefficient _ _ _ (posP A n) (posP A (n+1)) (p_step A n) rp ix.1 ix.2
  have b1 : dy A n = fac (S A) (Y A) n * inc (S A) n :=
    coefficient _ _ _ (posQ A n) (posQ A (n+1)) (q_step A n) sp iy.1 iy.2
  exact (exchange A n).trans (by rw [a1,b1])

theorem regimeFromDrift {a b p : ℝ} (hab : OpenPair a b) (hp : 2 < p)
    (h : Drift (L a b) p) :
    Regime a b (1/p) := by
  let A := normal a b
  obtain ⟨hx,hy⟩ := lastLimit hab p hp h
  have hr := (divergent A (driftTop hab (by linarith) h)).1
  have ht : Tendsto (total A) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (lenNN _)) hr
  obtain ⟨D,dp,ld⟩ := driftLimit _ (Lnonneg _ _) (Ltop (by linarith) h) p hp h
  have hrat := ratioFromDrift hab hp h
  let r := 2*radial b/(2*radial a+2*radial b)
  have hp1 := radpos a
  have hp2 := radpos b
  have rp : 0 < r := by unfold r;positivity
  have rq : 0 < 1-r := sub_pos.mpr ((div_lt_one (by positivity :
    0 < 2*radial a+2*radial b)).mpr (by linarith))
  let u := radial a*r + radial b*(1-r)
  have up : 0 < u := add_pos (mul_pos hp1 rp) (mul_pos hp2 rq)
  have ul : Tendsto (fun n => L a b n / total A n) atTop (𝓝 u) := by
    apply ((hrat.const_mul (radial a)).add
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hrat).const_mul (radial b))).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have e : 1 - R A n / total A n = S A n / total A n := by
      apply (eq_div_iff hn.ne').mpr
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',total,add_sub_cancel_left]
    change radial a * (R A n / total A n) + radial b * (1-R A n / total A n) = _
    rw [e,← mul_div_assoc,← mul_div_assoc,← add_div]
    rfl
  let C := D/u
  have cp := div_pos dp up
  have lc : Scaled (total A) (1/p) C := by
    unfold Scaled at *
    apply (ld.div ul up.ne').congr'
    filter_upwards [(Ltop (by linarith) h).eventually (eventually_gt_atTop 0)] with n hn
    change L a b n / (n:ℝ)^(1/p) / (L a b n / total A n) = _
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
  refine ⟨hx,hy,r*C,(1-r)*C,mul_pos rp cp,mul_pos rq cp,?_,?_⟩
  · unfold Scaled at *
    apply (hrat.mul lc).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change R A n / total A n * (total A n / _) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  · unfold Scaled at *
    apply (((tendsto_const_nhds (x:=(1:ℝ))).sub hrat).mul lc).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change (1-R A n / total A n) * (total A n / _) = _
    rw [← mul_div_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',total,add_sub_cancel_left]

theorem fromDrift (h : DriftLaw) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw :=
  fromAnalytic fun a b hab hn =>
    regimeFromDrift hab (by linarith [powerLower a b]) (h a b hab hn)

theorem counterFromDrift (h : Drift (L (1/4) (1/4)) 4) : QuarterLaw := by
  have op : OpenPair (1/4) (1/4) := by norm_num [OpenPair]
  obtain ⟨C,hc,lim⟩ := readout op (by norm_num : (0:ℝ) < 1/4)
    (regimeFromDrift op (by norm_num : (2:ℝ) < 4) h)
  have e : (1:ℝ)-1/4 = 3/4 := by norm_num
  refine ⟨C,hc,?_,?_⟩
  · simpa only [e,factor,if_false,Bool.false_eq_true,one_mul] using lim false
  · have e' : factor true (1/4) = 2/5 := by norm_num [factor]
    simpa only [e,e'] using lim true
end Two
#print axioms Two.regimeFromDrift
#print axioms Two.fromDrift
#print axioms Two.counterFromDrift
