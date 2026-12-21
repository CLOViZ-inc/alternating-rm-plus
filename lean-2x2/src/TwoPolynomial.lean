import TwoCorrection
import TwoEnergy
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit
def mu (a : ℝ) := (2*a-1)/AltRM.f a
def amp (a : ℝ) := 1/AltRM.f a+3/2*(mu a)^2
def alpha (a : ℝ) := 2*AltRM.f a-3/4
lemma power_eq (a b : ℝ) : power a b = 3+alpha a+alpha b := by
  unfold power alpha AltRM.f; ring
lemma amp_eq (a : ℝ) : amp a*(AltRM.f a)^2/2 = alpha a := AltRM.exponent a

def p (a b : ℝ) (t : ℕ) := √(c a/R (normal a b) t)
def q (a b : ℝ) (t : ℕ) := √(c b/S (normal a b) t)
def k (a b : ℝ) (t : ℕ) := p a b t * q a b t
def u (a b : ℝ) (t : ℕ) := U a b t / p a b t
def v (a b : ℝ) (t : ℕ) := V a b t / q a b t
def radius2 (a b : ℝ) (t : ℕ) := u a b t ^ 2 + v a b t ^ 2
lemma cpos (a : ℝ) : 0 < c a := Real.sqrt_pos.mpr (pow_pos (fpos a) _)
lemma coords {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    ∃ M : ℝ, M < 3 ∧ ∀ᶠ t in atTop, 0 < p a b t ∧ 0 < q a b t ∧
      k a b t ^ 2 ≤ M ∧ 0 < radius2 a b t := by
  let A := normal a b
  obtain ⟨m,r,s,e⟩ := hn
  change c a*c b < 3 * R A m * S A m at e
  refine ⟨c a*c b/(R A m*S A m),(div_lt_iff₀ (mul_pos r s)).mpr (by linarith),?_⟩
  filter_upwards [eventually_ge_atTop m] with t ht
  have r' := r.trans_le (monoR A ht)
  have s' := s.trans_le (monoS A ht)
  have cp := div_pos (cpos a) r'
  have cq := div_pos (cpos b) s'
  have pp : 0 < p a b t := Real.sqrt_pos.mpr cp
  have qp : 0 < q a b t := Real.sqrt_pos.mpr cq
  refine ⟨pp,qp,?_,?_⟩
  · rw [k,mul_pow,p,q,Real.sq_sqrt cp.le,Real.sq_sqrt cq.le,div_mul_div_comm]
    exact div_le_div_of_nonneg_left (mul_pos (cpos a) (cpos b)).le (mul_pos r s)
      (mul_le_mul (monoR A ht) (monoS A ht) s.le r'.le)
  · rcases eq_or_ne (U a b t) 0 with h|h
    · have hv : V a b t ≠ 0 :=
        fun eq => unattainable ho t (sub_eq_zero.mp h) (sub_eq_zero.mp eq)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero hv qp.ne'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h pp.ne')) (sq_nonneg _)

/-- Homological solution for the particular third order term,
with m = mu(a)*p, n = mu(b)*q, in the (X,V) coordinates of section 5. -/
def poly (k m n x y : ℝ) :=
  let A := (k*m/2+n/2)/(3-k^2)
  let G := -(-k*n + m/2 + k*n/2)/(3-k^2)
  let E := (m/2+3*k*A+3*G)/2
  let F := (3*A+3*k*G-n/2)/2
  k*AltRM.cubic A E F G x y
def B (a b : ℝ) (t : ℕ) :=
  poly (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
def J (a b : ℝ) (t : ℕ) := H a b t + B a b t
def third (k m n x y : ℝ) :=
  let X := x+k*y
  (y^2*(-m*x-k*m*y)+X^2*(-n*y+k*n*X))/2

set_option maxHeartbeats 800000 in
lemma polyStep (k m n x y : ℝ) (hk : 3-k^2 ≠ 0) :
    poly k m n (x+k*y) (y-k*(x+k*y)) - poly k m n x y =
      -(k^2)*third k m n x y := by
  have g (X Y : ℝ) : poly k m n X (Y-k*X) - poly k m n (X-k*Y) Y =
      k^2*AltRM.cubic (-k*n/2) (n/2) (m/2) 0 X Y := by
    unfold poly AltRM.cubic
    dsimp
    field_simp
    ring
  have e := g (x+k*y) y
  rw [add_sub_cancel_right] at e
  have t : -third k m n x y = AltRM.cubic (-k*n/2) (n/2) (m/2) 0 (x+k*y) y :=
    by unfold third;dsimp;rw [← neg_div];exact AltRM.cubic_target k m n x y
  rw [e,← t]
  ring
theorem genuineCubic {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    ∀ᶠ t in atTop,
      let K := k a b t
      let x := u a b t
      let y := v a b t
      let m := mu a*p a b t
      let n := mu b*q a b t
      poly K m n (x+K*y) (y-K*(x+K*y)) - B a b t =
        -(K^2)*third K m n x y := by
  obtain ⟨M,hM,h⟩ := coords ho hn
  filter_upwards [h] with t e
  exact polyStep _ _ _ _ _ (sub_pos.mpr (e.2.2.1.trans_lt hM)).ne'

def angularPoly (A B C x y : ℝ) :=
  (A*x*y^3-B*x^3*y)/4+3/2*C*x^2*(x^2+y^2)
def angle (a b : ℝ) (t : ℕ) :=
  k a b t * angularPoly (amp a * p a b t ^ 2) (amp b * q a b t ^ 2)
    (mu a*mu b*k a b t) (u a b t) (v a b t) / radius2 a b t
def Z (a b : ℝ) (t : ℕ) :=
  log (J a b t) + alpha a * log (R (normal a b) t) +
    alpha b * log (S (normal a b) t) - angle a b t
def corr (a b : ℝ) (t : ℕ) := logFlux (L a b) (power a b) t - Z a b t
end Two
#print axioms Two.coords
#print axioms Two.genuineCubic
