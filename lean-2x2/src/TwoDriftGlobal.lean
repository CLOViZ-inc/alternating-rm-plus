import TwoClip
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

def adjust (a x R S : ℝ) := R/S * prim a x
lemma adjustBound {a x R S : ℝ} (ha : UnitI a) (hx : UnitI x) (hr : 0 ≤ R) (hs : 0 < S)
    (he : R ≤ 20*S) : |adjust a x R S| ≤ 2240 := by
  rw [adjust,abs_mul,abs_of_nonneg (div_nonneg hr hs.le)]
  exact (mul_le_mul ((div_le_iff₀ hs).mpr he) (primBound ha hx) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)
lemma tangentF (x a : ℝ) :
    radial a*AltRM.f x/2 - c x/2 ≤ -tilt a*(x-a) := by
  have u := Links.tangentStep (radial x) (radial a) 1 1 (radpos _).le (radpos _).le one_pos
  rw [pow_succ (radial x) 2,radsq,radsq] at u
  rw [cRad,tilt,AltRM.f]
  unfold AltRM.f at u
  linarith only [u,mul_nonneg (radpos a).le (sq_nonneg (x-a))]
namespace Sweep
variable {R T x y w E a : ℝ}
lemma energy (h : Sweep R T x y w E) (hw : |w| ≤ 1) :
    R*(radial a*(T-R)-w*(y-x)/2) ≤ -tilt a*(x-a)*w^2 + 2*(T-R)+E := by
  have g : |w*(R*(y-x)-c x*w)| ≤ 4*(T-R)+E := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h.approx
  linarith only [mul_le_mul_of_nonneg_left h.size (radpos a).le,
    mul_le_mul_of_nonneg_right (tangentF x a) (sq_nonneg w),(abs_le.mp g).1,h.he]
lemma integral (h : Sweep R T x y w E) (hr : 0 < R) (ha : UnitI a) :
    |R*(prim a y-prim a x) - (x-a)^2*w| ≤ 448*(T-R)+4*E := by
  have e : R*(prim a y-prim a x) - (x-a)^2*w =
    R*(primitive a y-primitive a x-density a x*(y-x)) + density a x*(R*(y-x)-c x*w) := by
    have z : density a x*c x = (x-a)^2 := div_mul_cancel₀ _ (cpos x).ne'
    unfold prim;linear_combination w*z
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_nonneg (densityRange ha h.hx).1]
  linarith only [mul_le_mul_of_nonneg_left (primitiveTaylor ha h.hx h.hy) hr.le,
    mul_le_mul (densityRange ha h.hx).2 h.approx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4),
    h.move]
lemma adjustStep {S W : ℝ} (h : Sweep R T x y w E) (hr : 0 < R) (hs : 0 < S)
    (hsw : S ≤ W) (hb : T ≤ 20*W) (ha : UnitI a) :
    |S*(adjust a y T W-adjust a x R S) - (x-a)^2*w| ≤ 448*(T-R)+4*E+
      112*((T-R)+20*(W-S)) := by
  have hw := hs.trans_le hsw
  have eq : S*(adjust a y T W-adjust a x R S) - (x-a)^2*w =
      R*(prim a y-prim a x)-(x-a)^2*w + prim a y*((T-R)-T/W*(W-S)) := by
    unfold adjust;field_simp;ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add (h.integral hr ha) ?_
  rw [abs_mul]
  apply mul_le_mul (primBound ha h.hy) _ (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr h.ht),abs_mul,abs_of_nonneg (div_nonneg (hr.trans_le h.ht).le hw.le),
    abs_of_nonneg (sub_nonneg.mpr hsw)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr hb) (sub_nonneg.mpr hsw))
end Sweep

lemma crossA {x y a w R T : ℝ} (ha : UnitI a) (hw : |w| ≤ 1)
    (h : |w*(y-x)| ≤ 4*(T-R)) :
    -tilt a*(x-a)*w^2-tilt a*((-w)^2*(-(y-a))) ≤ 4*(T-R) := by
  rw [show -tilt a*(x-a)*w^2-tilt a*((-w)^2*(-(y-a))) =
    tilt a * (w * (w*(y-x))) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (tiltSmall ha)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hw).trans h)
lemma crossB {x y a b w R T : ℝ} (ha : UnitI a) (hb : UnitI b) (hx : UnitI x) (hy : UnitI y)
    (h : |w*(y-x)| ≤ 4*(T-R)) :
    -tilt b*w*(-(y-a))^2+tilt b*((x-a)^2*w) ≤ 8*(T-R) := by
  rw [show -tilt b*w*(-(y-a))^2+tilt b*((x-a)^2*w) =
    -tilt b * ((y-a+(x-a))*(w*(y-x))) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,abs_mul]
  apply (mul_le_of_le_one_left (by positivity) (tiltSmall hb)).trans
  have g : |y-a+(x-a)| ≤ 2 := (abs_add_le _ _).trans (by linarith [gapUnit hy ha,gapUnit hx ha])
  linarith only [mul_le_mul g h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
end Two
