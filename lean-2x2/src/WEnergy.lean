import WPrim
import WSweep
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def leanM (m : ℕ) (x : ℝ) := root m x*((m+1)*x-1)/2
def factorM (m : ℕ) (x : ℝ) := root m x/m
lemma tiltM (hm : 0 < m) (x a : ℝ) :
    root m a*pol m x/2-vel m x/2 ≤ -leanM m a*(x-a) := by
  have u := Links.tangentStep (root m x) (root m a) 1 1 (sqrt_nonneg _) (sqrt_nonneg _) one_pos
  rw [pow_succ (root m x) 2,rootSq hm,rootSq hm] at u
  rw [vel,leanM]
  unfold pol at u ⊢
  linarith only [u,mul_nonneg (mul_nonneg (show 0 ≤ root m a from sqrt_nonneg _)
    (by positivity : (0:ℝ) ≤ m+1)) (sq_nonneg (x-a))]
def adjM (m : ℕ) (a x R S : ℝ) := R/S * primM m a x
def costM (m : ℕ) := (3*lipConst m/2+4)*J m+Pcap m*(1+B m)+2*K m
lemma costNN (m : ℕ) : 0 ≤ costM m := by
  have := lipNN m;have := jNN m;have := capNN m;have := bNN m;have := kNN m
  unfold costM;positivity
lemma adjBnd (hm : 0 < m) {x R S : ℝ} (ha : UnitI a) (hx : UnitI x)
    (hr : 0 ≤ R) (hs : 0 < S) (he : R ≤ B m*S) : |adjM m a x R S| ≤ B m*Pcap m := by
  rw [adjM,abs_mul,abs_of_nonneg (div_nonneg hr hs.le)]
  exact mul_le_mul ((div_le_iff₀ hs).mpr he) (primBoundM hm ha hx) (abs_nonneg _) (bNN m)
namespace SweepM
variable {R T x y w E S W : ℝ}
lemma drift (h : SweepM m R T x y w E) (hm : 0 < m) (a : ℝ) (hw : |w| ≤ 1) :
    R*(factorM m a*(T-R)-w*(y-x)/2) ≤
      -leanM m a*(x-a)*w^2 + J m*(T-R)+(m:ℝ)^2*E := by
  have g : |w*(R*(y-x)-vel m x*w)| ≤ J m*(T-R)+(m:ℝ)^2*E := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h.approx
  have r : 0 < (m:ℝ) := by exact_mod_cast hm
  have p : 0 ≤ factorM m a := div_nonneg (sqrt_nonneg _) r.le
  have z := mul_le_mul_of_nonneg_left h.size p
  rw [← mul_assoc (factorM m a) _ (w^2),← mul_assoc (factorM m a) (m:ℝ),show factorM m a * m = root m a from div_mul_cancel₀ _ r.ne'] at z
  linarith only [z,mul_le_mul_of_nonneg_right (tiltM hm x a) (sq_nonneg w),(abs_le.mp g).1,g,abs_nonneg (w*(R*(y-x)-vel m x*w))]
lemma integralM (h : SweepM m R T x y w E) (hm : 0 < m) (hr : 0 < R) (ha : UnitI a) :
    |R*(primM m a y-primM m a x) - (x-a)^2*w| ≤
      (3*lipConst m/2+4)*J m*(T-R)+4*(m:ℝ)^2*E := by
  have e : R*(primM m a y-primM m a x) - (x-a)^2*w =
    R*(primitiveM m a y-primitiveM m a x-densityM m a x*(y-x)) +
      densityM m a x*(R*(y-x)-vel m x*w) := by
    have z : densityM m a x*vel m x = (x-a)^2 := div_mul_cancel₀ _ (velPos hm x).ne'
    unfold primM;linear_combination w*z
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_nonneg (densityRangeM hm ha h.hx).1]
  linarith only [mul_le_mul_of_nonneg_left (primitiveTaylorM hm ha h.hx h.hy) hr.le,
    mul_le_mul (densityRangeM hm ha h.hx).2 h.approx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left h.move (show 0 ≤ 3*lipConst m/2 by have := lipNN m;positivity)]
lemma shiftedM (h : SweepM m R T x y w E) (hm : 0 < m) (hr : 0 < R) (hs : 0 < S)
    (hsw : S ≤ W) (hb : T ≤ B m*W) (ha : UnitI a) :
    |S*(adjM m a y T W-adjM m a x R S) - (y-a)^2*w| ≤
      costM m*(T-R+(W-S))+4*(m:ℝ)^2*E := by
  have hw := hs.trans_le hsw
  have eq : S*(adjM m a y T W-adjM m a x R S) - (y-a)^2*w =
      R*(primM m a y-primM m a x)-(x-a)^2*w + primM m a y*((T-R)-T/W*(W-S))
      -(y-a+(x-a))*(w*(y-x)) := by
    unfold adjM;field_simp;ring
  have h1 : |primM m a y*((T-R)-T/W*(W-S))| ≤ Pcap m*((T-R)+B m*(W-S)) := by
    rw [abs_mul]
    apply mul_le_mul (primBoundM hm ha h.hy) _ (abs_nonneg _) (capNN m)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr h.ht),abs_mul,
      abs_of_nonneg (div_nonneg (hr.trans_le h.ht).le hw.le),abs_of_nonneg (sub_nonneg.mpr hsw)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr hb) (sub_nonneg.mpr hsw))
  have h2 : |(y-a+(x-a))*(w*(y-x))| ≤ 2*(K m*(T-R)) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [gapUnit h.hy ha,gapUnit h.hx ha]))
      h.prog (abs_nonneg _) (by norm_num)
  rw [eq]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h.integralM hm hr ha) h1)) h2).trans
  have u := sub_nonneg.mpr hsw
  have v := sub_nonneg.mpr h.ht
  have := capNN m;have := bNN m;have := kNN m;have := lipNN m;have := jNN m
  unfold costM
  linarith only [show 0 ≤ ((3*lipConst m/2+4)*J m+Pcap m+2*K m)*(W-S) by positivity,
    show 0 ≤ Pcap m*B m*(T-R) by positivity]
end SweepM
end Two.Weighted
