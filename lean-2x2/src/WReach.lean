import WDrift
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def coeff (m : ℕ) : ℝ := 2*(m:ℝ)^3
lemma coeffPos (hm : 0 < m) : 0 < coeff m := by unfold coeff;positivity
lemma lossBoundM (hm : 0 < m) (ha : UnitI a) (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ lossM m a p ∧ rad m p*(readM m p true-a)^2 ≤ coeff m*lossM m a p := by
  let x := readM m p true
  have hx : UnitI x := in01 (readValid m p hp)
  let d := m*a*x+(1-a)*(1-x)
  let r := root m a*root m x
  have mn : (0:ℝ) < m := by exact_mod_cast hm
  have eq : r^2-d^2=m*(x-a)^2 := by
    unfold r d
    rw [mul_pow,rootSq hm,rootSq hm,pol,pol];ring
  have r0 : 0 ≤ r := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have r1 : r ≤ (m:ℝ)^2 := by
    rw [sq];exact mul_le_mul (upper hm ha).2 (upper hm hx).2 (sqrt_nonneg _) mn.le
  have dr : d ≤ r := by nlinarith only [eq,r0,mul_nonneg mn.le (sq_nonneg (x-a))]
  have t : (m:ℝ)*(x-a)^2 ≤ 2*(m:ℝ)^2*(r-d) := by
    linarith only [eq,mul_le_mul_of_nonneg_right (show r+d ≤ 2*(m:ℝ)^2 by linarith)
      (sub_nonneg.mpr dr)]
  have z : (m:ℝ)*lossM m a p = totalM m p*(r-d) := by
    unfold lossM factorM projection r d x
    rw [radEq hm p hp,mul_sub,← mul_assoc,mul_div_cancel₀ _ mn.ne']
    linear_combination ((m:ℝ)*a)*(coords hm p hp).1+(1-a)*(coords hm p hp).2
  have nn := totalNN m p hp
  refine ⟨nonneg_of_mul_nonneg_right ((mul_nonneg nn (sub_nonneg.mpr dr)).trans z.ge) mn,?_⟩
  rw [radEq hm p hp,coeff]
  change totalM m p*root m x*(x-a)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left t nn,mul_le_mul_of_nonneg_right (upper hm hx).2
    (mul_nonneg nn (sq_nonneg (x-a))),congrArg (fun v : ℝ => 2*(m:ℝ)^2*v) z]

lemma reachCrit {x y R S : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hr : Tendsto R atTop atTop) (hs : Tendsto S atTop atTop)
    (h : ∀ f : ℝ, 0 < f → ∃ c : ℝ, ∀ᶠ n in atTop,
      R n*(x n-a)^2 ≤ f*A*R n+c ∧ S n*(y n-b)^2 ≤ f*A*S n+c) :
    Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 b) := by
  have e (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, dist (x n) a < ε ∧ dist (y n) b < ε := by
    obtain ⟨c,hc⟩ := h (ε^2/2/A) (by positivity)
    have small (r z : ℝ) (p : 0 < r) (q : c/(ε^2/2) < r)
        (l : r*z^2 ≤ ε^2/2/A*A*r+c) : |z| < ε := by
      rw [div_mul_cancel₀ _ ha.ne'] at l
      have u : z^2 < ε^2 := by
        apply lt_of_mul_lt_mul_left _ p.le
        linarith only [l,(div_lt_iff₀ (by positivity : 0 < ε^2/2)).mp q]
      nlinarith only [u,sq_abs z,he]
    filter_upwards [hc,hr.eventually (eventually_gt_atTop 0),hs.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_atTop (c/(ε^2/2))),hs.eventually (eventually_gt_atTop (c/(ε^2/2)))]
      with n hn r s u v
    rw [Real.dist_eq,Real.dist_eq]
    exact ⟨small _ _ r u hn.1,small _ _ s v hn.2⟩
  exact ⟨Metric.tendsto_nhds.mpr fun ε he => (e ε he).mono fun _ p => p.1,
    Metric.tendsto_nhds.mpr fun ε he => (e ε he).mono fun _ p => p.2⟩

lemma bigReach (hm : 0 < m) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hz : leanM m a = 0) (h : ¬SmallM m a b) : Reach m a b := by
  have ha' : UnitI a := ⟨ha.1.le,ha.2.le⟩
  have hb' : UnitI b := ⟨hb.1.le,hb.2.le⟩
  obtain ⟨hr,hs⟩ := largeM hm ha' hb' h
  have cp := coeffPos hm
  have bn := bNN m
  apply reachCrit (A:=2*coeff m*(1+B m)) (by positivity) hr hs
  intro f hf
  obtain ⟨c,hc⟩ := increments (fun n => 2*f*(Rm m a b n+Sm m a b n)-energyM m a b n) (by
    filter_upwards [driftM hm ha hb hz h hf] with n hn
    linarith only [hn])
  refine ⟨coeff m*(1+|leanM m b| * (B m*Pcap m)-c),?_⟩
  filter_upwards [hc,zoneM hm ha' hb' h hf hf] with n u zn
  obtain ⟨r,s,j,k,_⟩ := zn
  have e : |Um m a b n*Vm m a b n| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (gapUnit (xUnit _ _ _ _) ha') (abs_nonneg _) (gapUnit (yUnit _ _ _ _) hb')
  have l := mul_le_mul_of_nonneg_left (adjBnd hm ha' (xUnit m a b n) r.le s j)
    (abs_nonneg (leanM m b))
  rw [← abs_mul] at l
  have z : lossM m a (Pm m a b n)+lossM m b (Qm m a b n) ≤
      2*f*(Rm m a b n+Sm m a b n)+1+|leanM m b| * (B m*Pcap m)-c := by
    unfold energyM at u
    linarith only [u,(abs_le.mp e).1,(abs_le.mp l).1]
  obtain ⟨p,v⟩ := lossBoundM hm ha' _ (pmPos m a b n)
  obtain ⟨q,w⟩ := lossBoundM hm hb' _ (qmPos m a b n)
  have t := mul_le_mul_of_nonneg_left z cp.le
  constructor
  · apply v.trans
    linarith only [t,mul_nonneg cp.le q,mul_le_mul_of_nonneg_left k (mul_pos cp hf).le]
  · apply w.trans
    linarith only [t,mul_nonneg cp.le p,mul_le_mul_of_nonneg_left j (mul_pos cp hf).le]

theorem approachM (hm : 0 < m) : Approach m := by
  intro k hk
  obtain ⟨e,ha,ha',hb,_,lt⟩ := bounds hm hk
  have g := lt.trans ha'
  by_cases h : SmallM m (center m) (off m k)
  · exact smallReach hm ⟨ha,ha'⟩ ⟨hb,g⟩ h
  · refine bigReach hm ⟨ha,ha'⟩ ⟨hb,g⟩ ?_ h
    unfold leanM
    rw [e,add_comm (m:ℝ) 1,mul_div_cancel₀ _ (by positivity),sub_self,mul_zero,zero_div]
end Two.Weighted
