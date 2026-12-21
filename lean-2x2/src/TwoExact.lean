import TwoOpen
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM Finset
def gamma (a b : ℝ) := alpha a + alpha b
def lastExp (a b : ℝ) := delta a b*(1+gamma a b)/2
def lastGap (A : Game) (t : ℕ) :=
  univ.sup' univ_nonempty (reward A (x A t) (y A t))

namespace Far
variable {a b : ℝ}
theorem regime (h : Far a b) : Regime a b (delta a b) :=
  regimeFromDrift h.op (by linarith [powerLower a b]) (h.driftOfSigned h.signed)

theorem radiusLimit (h : Far a b) : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun t : ℕ => (t:ℝ)^(delta a b * gamma a b) * radius2 a b t) atTop (𝓝 C) := by
  obtain ⟨_,_,r,s,hr,hs,lr,ls⟩ := h.regime
  obtain ⟨z,hz⟩ := h.limitZ h.signed
  have den := (h.actual.relativeJ.mul (powCont lr hr (alpha a))).mul (powCont ls hs (alpha b))
  have hp : 0 < (1/2:ℝ)*r^alpha a*s^alpha b := by positivity
  refine ⟨_,div_pos (exp_pos z) hp,?_⟩
  apply ((h.productOfZ hz).div den hp.ne').congr'
  filter_upwards [h.valid,h.jpositive,eventually_gt_atTop (0:ℕ)] with t ht hj hn
  have x : 0 < (t:ℝ) := by exact_mod_cast hn
  have d := rpow_pos_of_pos x (delta a b)
  have r1 := rpow_pos_of_pos ht.1 (alpha a)
  have s1 := rpow_pos_of_pos ht.2.1 (alpha b)
  have er := ht.2.2.2.2.1
  simp only [Pi.div_apply]
  rw [Real.div_rpow ht.1.le d.le,Real.div_rpow ht.2.1.le d.le,
    gamma,Real.rpow_mul x.le,Real.rpow_add d]
  field_simp;ring
end Far

lemma sideTwo (a v m : ℝ) (ha : 0 < a ∧ a < 1) (hm : m ≤ a) (hn : m ≤ 1-a) :
    m*|v| ≤ side a v ∧ side a v ≤ |v| := by
  unfold side
  rcases le_total 0 v with l|l
  · rw [abs_of_nonneg l]
    exact ⟨le_max_of_le_left (mul_le_mul_of_nonneg_right hn l),
      max_le (by nlinarith [ha.1]) (by nlinarith [ha.1])⟩
  · rw [abs_of_nonpos l]
    exact ⟨le_max_of_le_right (by nlinarith), max_le (by nlinarith [ha.2]) (by nlinarith [ha.2])⟩

lemma lastBounds {x y r s a b m M c₁ c₂ : ℝ} (h : OpenPair a b)
    (hm : 0 < m) (hM : 0 < M) (ha : m ≤ a) (ha' : m ≤ 1-a) (hb : m ≤ b) (hb' : m ≤ 1-b)
    (hr : m ≤ r ∧ r ≤ M) (hs : m ≤ s ∧ s ≤ M)
    (hl : c₁ ≤ r*x^2+s*y^2) (hu : r*x^2+s*y^2 ≤ c₂) :
    m * √(c₁/M) ≤ phi a b x y ∧ phi a b x y ≤ √(2*c₂/m) := by
  obtain ⟨ly,uy⟩ := sideTwo a y m ⟨h.1,h.2.1⟩ ha ha'
  obtain ⟨lx,ux⟩ := sideTwo b (-x) m ⟨h.2.2.1,h.2.2.2.1⟩ hb hb'
  rw [abs_neg] at lx ux
  unfold phi
  constructor
  · apply le_trans _ (add_le_add ly lx)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hm.le
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ hM).mpr ?_⟩
    have e : x^2+y^2 ≤ (|y|+|x|)^2 := by
      nlinarith [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg y) (abs_nonneg x)]
    linarith only [hl,mul_le_mul_of_nonneg_right hr.2 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hs.2 (sq_nonneg y),mul_le_mul_of_nonneg_right e hM.le]
  · apply le_trans (add_le_add uy ux)
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hm).mpr
    have e : (|y|+|x|)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_abs x,sq_abs y,sq_nonneg (|x|-|y|)]
    linarith only [hu,mul_le_mul_of_nonneg_right hr.1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hs.1 (sq_nonneg y),mul_le_mul_of_nonneg_right e hm.le]

lemma normalizeLast {t : ℕ} {d g U u R a : ℝ} (ht : 0 < (t:ℝ)) (e : c a*u^2 = R*U^2) :
    R/(t:ℝ)^d/c a * ((t:ℝ)^(d*(1+g)/2)*U)^2 = (t:ℝ)^(d*g)*u^2 := by
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,show (d*(1+g)/2)*((2:ℕ):ℝ) = d+d*g by push_cast;ring,
    Real.rpow_add ht]
  have hc := cpos a
  field_simp
  all_goals linear_combination - ((t:ℝ)^d * (t:ℝ)^(d*g)) * e

theorem Far.lastRate {a b : ℝ} (h : Far a b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ t : ℕ in atTop,
      c₁ ≤ (t:ℝ)^lastExp a b * lastGap (normal a b) t ∧
      (t:ℝ)^lastExp a b * lastGap (normal a b) t ≤ c₂ := by
  obtain ⟨_,_,r,s,hr,hs,lr,ls⟩ := h.regime
  obtain ⟨z,hz,lz⟩ := h.radiusLimit
  have pr := div_pos hr (cpos a)
  have ps := div_pos hs (cpos b)
  let m := min (min (min a (1-a)) (min b (1-b))) (min (r/c a/2) (s/c b/2))
  let M := max (2*(r/c a)) (2*(s/c b))
  obtain ⟨ha,ha',hb,hb',_⟩ := h.op
  have hm : 0 < m := by
    unfold m
    simp only [lt_min_iff];exact ⟨⟨⟨ha,sub_pos.mpr ha'⟩,⟨hb,sub_pos.mpr hb'⟩⟩,half_pos pr,half_pos ps⟩
  have hM : 0 < M := lt_max_of_lt_left (by linarith)
  have hma : m ≤ a ∧ m ≤ 1-a ∧ m ≤ b ∧ m ≤ 1-b ∧ m ≤ r/c a/2 ∧ m ≤ s/c b/2 := by
    have wh : m ≤ min (min (min a (1-a)) (min b (1-b))) (min (r/c a/2) (s/c b/2)) := le_refl m
    simp only [le_min_iff] at wh
    exact ⟨wh.1.1.1,wh.1.1.2,wh.1.2.1,wh.1.2.2,wh.2⟩
  obtain ⟨ma,ma',mb,mb',mr,ms⟩ := hma
  unfold Scaled at lr ls
  have lr' := tendsto_order.1 (lr.div_const (c a))
  have ls' := tendsto_order.1 (ls.div_const (c b))
  have lz' := tendsto_order.1 lz
  refine ⟨m * √(z/2/M),√(2*(2*z)/m),by positivity,by positivity,?_⟩
  filter_upwards [h.valid,eventually_gt_atTop (0:ℕ),
    lr'.1 m (mr.trans_lt (half_lt_self pr)), ls'.1 m (ms.trans_lt (half_lt_self ps)),
    lr'.2 M (lt_max_of_lt_left (by linarith)),ls'.2 M (lt_max_of_lt_right (by linarith)),
    lz'.1 _ (half_lt_self hz), lz'.2 (2*z) (by linarith)] with t ht ht' r₁ s₁ r₂ s₂ l u'
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht'
  rw [lastGap,bestGap _ _ _ _ (stateX _ _) (stateY _ _),← phiHom _ _ _ _ _ (by positivity)]
  apply lastBounds h.op hm hM ma ma' mb mb' ⟨r₁.le,r₂.le⟩ ⟨s₁.le,s₂.le⟩
  all_goals
    have rE := normalizeLast (d:=delta a b) (g:=gamma a b) tp
      (lowerScalar a _ _ _ ht.1 ht.2.2.2.2.2.1)
    have sE := normalizeLast (d:=delta a b) (g:=gamma a b) tp
      (lowerScalar b _ _ _ ht.2.1 ht.2.2.2.2.2.2)
    unfold U X at rE
    unfold V Y at sE
    rw [lastExp,rE,sE,← mul_add]
  · exact l.le
  · exact u'.le
end Two
#print axioms Two.Far.lastRate
