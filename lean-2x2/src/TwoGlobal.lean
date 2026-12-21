import TwoCorrLimit
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM
lemma lowerScalar (a s w x : ℝ) (hs : 0 < s) (he : √(c a/s)*x = w) :
    c a*x^2 = s*w^2 := by
  rw [← he,mul_pow,sq_sqrt (div_pos (cpos _) hs).le,← mul_assoc,mul_div_cancel₀ _ hs.ne']

lemma lowerJ (x y k i j m A B X Y : ℝ) (hk : 0 ≤ k) (hk' : k < m/2)
    (ha : m*x^2 ≤ 2*A) (hb : m*y^2 ≤ 2*B)
    (hi : -(m/8) < i) (hj : -(m/8) < j) (he : k*x*y=X*Y) :
    m/4*(x^2+y^2) ≤ A+B+X*Y/2+(i*x^2+j*y^2) := by
  linarith only [mul_nonneg hk (sq_nonneg (x+y)),
    mul_le_mul_of_nonneg_right hk'.le (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    ha,hb,mul_le_mul_of_nonneg_right hi.le (sq_nonneg x),
    mul_le_mul_of_nonneg_right hj.le (sq_nonneg y),he]

lemma alphaPos (a : ℝ) : 0 < alpha a := by
  unfold alpha AltRM.f;nlinarith [sq_nonneg (2*a-1)]

namespace Far
variable {a b : ℝ}
theorem coercive (h : Far a b) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᶠ n in atTop, c₀ * radius2 a b n ≤ J a b n := by
  let m := min (c a) (c b)
  have hm : 0 < m := lt_min (cpos _) (cpos _)
  refine ⟨m/4,by positivity,?_⟩
  filter_upwards [h.valid,(tendsto_order.1 h.k0).2 (m/2) (by positivity),
    (tendsto_order.1 h.vanishCubic.1).1 (-(m/8)) (by linarith),
    (tendsto_order.1 h.vanishCubic.2).1 (-(m/8)) (by linarith)] with n ht hk hi hj
  obtain ⟨hr,hs,hp,hq,_,hu,hv⟩ := ht
  have u1 : m*u a b n^2 ≤ 2*loss a (P (normal a b) n) := by
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
    rw [lowerScalar a _ _ _ hr hu]
    exact (lossBounds _ _ ⟨h.op.1,h.op.2.1⟩ (posP _ _)).1
  have v1 : m*v a b n^2 ≤ 2*loss b (Q (normal a b) n) := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    rw [lowerScalar b _ _ _ hs hv]
    exact (lossBounds _ _ ⟨h.op.2.2.1,h.op.2.2.2.1⟩ (posQ _ _)).1
  rw [J,H,B,polyRewrite]
  have he : k a b n*u a b n*v a b n= U a b n*V a b n := by
    rw [← hu,← hv,k];ring
  exact lowerJ _ _ _ _ _ m _ _ _ _ (mul_pos hp hq).le hk u1 v1 hi hj he

lemma jpositive (h : Far a b) : ∀ᶠ n in atTop, 0 < J a b n := by
  obtain ⟨c,hc,he⟩ := h.coercive
  filter_upwards [he,h.valid] with n hn hv
  exact (mul_pos hc hv.2.2.2.2.1).trans_le hn

lemma jBound (h : Far a b) {C : ℝ} (hz : ∀ᶠ n in atTop, Z a b n ≤ C) :
    ∀ᶠ t in atTop, J a b t ≤ exp (C+1) := by
  filter_upwards [hz,h.jpositive,h.hr.eventually (eventually_ge_atTop 1),
    h.hs.eventually (eventually_ge_atTop 1),(tendsto_order.1 h.angleSmall).2 1 one_pos]
      with t ht hj hr hs hs'
  rw [← log_le_iff_le_exp hj]
  unfold Z at ht
  linarith only [ht,hs',mul_nonneg (alphaPos a).le (log_nonneg hr),
    mul_nonneg (alphaPos b).le (log_nonneg hs)]

theorem lastOfBound (h : Far a b) {C : ℝ} (hz : ∀ᶠ n in atTop, Z a b n ≤ C) :
    Tail a b := by
  obtain ⟨c,hc,he⟩ := h.coercive
  let K := exp (C+1)/c
  have e : ∀ᶠ t in atTop, u a b t^2+v a b t^2 ≤ K := by
    filter_upwards [he,h.jBound hz] with t ht hj
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm];exact ht.trans hj)
  have aux {s z w : SeqR} (hs : Tendsto s atTop (𝓝 0))
      (hw : ∀ᶠ t in atTop, z t ^ 2 ≤ K ∧ s t * z t = w t) :
      Tendsto w atTop (𝓝 0) := by
    have lim := hs.abs.mul_const (√K)
    rw [abs_zero,zero_mul] at lim
    have l := lim.neg
    rw [neg_zero] at l
    have b : ∀ᶠ t in atTop, |w t| ≤ |s t| *√K := by
      filter_upwards [hw] with t ht
      rw [← ht.2,abs_mul,← sqrt_sq_eq_abs (z t)]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.1) (abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l lim
      (b.mono fun _ g => (abs_le.mp g).1) (b.mono fun _ g => (abs_le.mp g).2)
  have lu : Tendsto (U a b) atTop (𝓝 0) := by
    apply aux (z:=u a b) h.p0
    filter_upwards [e,h.valid] with t ht hv
    exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans ht,hv.2.2.2.2.2.1⟩
  have lv : Tendsto (V a b) atTop (𝓝 0) := by
    apply aux (z:=v a b) h.q0
    filter_upwards [e,h.valid] with t ht hv
    exact ⟨(le_add_of_nonneg_left (sq_nonneg _)).trans ht,hv.2.2.2.2.2.2⟩
  exact ⟨h,by simpa [U] using lu.add_const a,by simpa [V] using lv.add_const b⟩
end Far
end Two
#print axioms Two.Far.coercive
#print axioms Two.Far.lastOfBound
