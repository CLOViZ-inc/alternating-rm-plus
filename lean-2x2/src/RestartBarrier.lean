import RestartDrift
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]
def small (z : ℕ → ℝ) (n : ℕ) := z n ^ (-(1/4:ℝ))
def logStep (z : ℕ → ℝ) (n : ℕ) := log (z (n+1))-log (z n)
def logFlux (z : ℕ → ℝ) (p : ℝ) (n : ℕ) := log (flux z p n)

lemma smallLimit {z : ℕ → ℝ} (h : Tendsto z atTop atTop) :
    Tendsto (small z) atTop (𝓝 0) := by
  have hx : Tendsto (fun t => z t ^ ((1:ℝ)/4)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually (eventually_ge_atTop 0),
      h.eventually (eventually_ge_atTop ((max b 0)^(((1:ℝ)/4)⁻¹)))] with t hn he
    exact (le_max_left b 0).trans ((Real.rpow_inv_le_iff_of_pos
       (le_max_right _ _) hn (by norm_num : (0:ℝ) < 1/4)).mp he)
  apply hx.inv_tendsto_atTop.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with n hn
  exact (Real.rpow_neg hn _).symm

lemma logStepEq {z : ℕ → ℝ} {n : ℕ} (h : 0 < z n) (h' : 0 < z (n+1)) :
    logStep z n = 4*log (small z n / small z (n+1)) := by
  unfold logStep small
  rw [Real.log_div (Real.rpow_pos_of_pos h _).ne' (Real.rpow_pos_of_pos h' _).ne',
      Real.log_rpow h,Real.log_rpow h']
  ring

lemma smallRatio {a b : ℝ} (h : OpenPair a b) (n : ℕ) (hn : 1 ≤ L a b n) :
    small (L a b) n ≤ 2*small (L a b) (n+1) := by
  let z := L a b
  have hx : 0 < z n := zero_lt_one.trans_le hn
  have hy := hx.trans (strictL h n)
  have hb : z (n+1) ≤ 2^4*z n := by
    have ht : z (n+1)-z n ≤ 8 := stepCap a b h n
    change 1 ≤ z n at hn
    linarith
  have ht := Real.rpow_le_rpow hy.le hb (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by norm_num) hx.le,← Real.rpow_natCast_mul (by norm_num)] at ht
  norm_num at ht
  change z n ^ (-(1/4:ℝ)) ≤ 2 * z (n+1) ^ (-(1/4:ℝ))
  rw [Real.rpow_neg hx.le,Real.rpow_neg hy.le,← one_div,← one_div,
     ← mul_div_assoc,div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)]
  simpa using ht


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

def aa (a b : ℝ) (n : ℕ) := amp a * p a b n ^ 2
def bb (a b : ℝ) (n : ℕ) := amp b * q a b n ^ 2
def cc (a b : ℝ) (n : ℕ) := mu a * mu b * k a b n
def leadJ (a b : ℝ) (t : ℕ) :=
  let x := u a b t
  let y := v a b t
  k a b t ^ 2 / radius2 a b t *
    (-(aa a b t + bb a b t)*x^2*y^2 + 3*cc a b t*x*y*radius2 a b t)
def leadR (a b : ℝ) (t : ℕ) := k a b t ^ 2 * aa a b t * v a b t ^ 2 / 4
def leadS (a b : ℝ) (t : ℕ) := k a b t ^ 2 * bb a b t * u a b t ^ 2 / 4

def rot (A B C x y : ℝ) :=
  let r := x^2+y^2
  let dx := A*y^3/4 - 3*B*x^2*y/4 + 3*C*x*r + 3*C*x^3
  let dy := 3*A*x*y^2/4 - B*x^3/4 + 3*C*x^2*y
  y*dx-x*dy
def leadAngle (a b : ℝ) (t : ℕ) :=
  k a b t ^ 2 / radius2 a b t *
    rot (aa a b t) (bb a b t) (cc a b t) (u a b t) (v a b t)

lemma leadWeight (i k p v : ℝ) :
    alpha i*(k^2*p^2/(2*AltRM.f i^2)*v^2) = k^2*(amp i*p^2)*v^2/4 := by
  have hi := fpos i
  rw [← amp_eq]
  field_simp
  ring

lemma angularCancel (A B C x y K d : ℝ) (he : d = x^2 + y^2) (hd : 0 < d) :
    K^2/d*(-(A+B)*x^2*y^2 + 3*C*x*y*d) + K^2*A*y^2/4 + K^2*B*x^2/4 =
      K^2/d*rot A B C x y := by
  have hh : rot A B C x y = -(A+B)*x^2*y^2 + (A*y^2+B*x^2)*d/4 + 3*C*x*y*d := by
    rw [he]; exact AltRM.angular A B C x y
  rw [hh]
  field_simp
  ring

lemma cancel (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    leadJ a b t + leadR a b t + leadS a b t = leadAngle a b t :=
  angularCancel _ _ _ _ _ _ _ rfl hr

def errJ (a b : ℝ) (t : ℕ) := logStep (J a b) t - leadJ a b t
def errR (a b : ℝ) (t : ℕ) := alpha a * logStep (R (normal a b)) t - leadR a b t
def errS (a b : ℝ) (t : ℕ) := alpha b * logStep (S (normal a b)) t - leadS a b t
def errAngle (a b : ℝ) (t : ℕ) := inc (angle a b) t - leadAngle a b t
lemma splitError (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    inc (Z a b) t = errJ a b t + errR a b t + errS a b t - errAngle a b t := by
  unfold errJ errR errS errAngle logStep inc Z
  linarith only [cancel a b t hr]

def scaleError (a b : ℝ) (t : ℕ) :=
  small (L a b) t * logStep (L a b) t
def remainder (a b : ℝ) (t : ℕ) :=
  |errJ a b t| + |errR a b t| + |errS a b t| + |errAngle a b t|
lemma totalError (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    |inc (Z a b) t| ≤ remainder a b t := by
  rw [splitError _ _ _ hr]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  apply (abs_add_le _ _).trans
  exact add_le_add (abs_add_le _ _) le_rfl

/-- Placeholders are ordinary hypotheses, not declarations of new constants
in the logic. These are the three outstanding estimates on the actual orbit. -/


lemma topBound {A : Game} (hb : Bounded A) :
    ∃ r s : ℝ, Tendsto (R A) atTop (𝓝 r) ∧ Tendsto (S A) atTop (𝓝 s) := by
  obtain ⟨C,hc⟩ := hb
  have hr : BddAbove (Set.range (R A)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩; exact (le_add_of_nonneg_right (lenNN _)).trans (hc i)⟩
  have hs : BddAbove (Set.range (S A)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩; exact (le_add_of_nonneg_left (lenNN _)).trans (hc i)⟩
  exact ⟨_,_,tendsto_atTop_ciSup (monoR _) hr,tendsto_atTop_ciSup (monoS _) hs⟩
lemma sqCostLimit {f : ℕ → ℝ} {r : ℝ} (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun n => √(f (n+1)^2-f n^2)) atTop (𝓝 0) := by
  have e := (((hf.comp (tendsto_add_atTop_nat 1)).pow 2).sub (hf.pow 2)).sqrt
  rwa [sub_self,sqrt_zero] at e

theorem boundedStrategy {a b : ℝ} (ho : OpenPair a b) (hb : Bounded (normal a b)) :
    Tendsto (X (normal a b)) atTop (𝓝 a) ∧ Tendsto (Y (normal a b)) atTop (𝓝 b) := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  have hc : Tendsto (cost (normal a b)) atTop (𝓝 0) := by
    have e := (sqCostLimit hr).add (sqCostLimit hs)
    rwa [zero_add] at e
  obtain ⟨a₁,a₂,b₁,b₂,_⟩ := ho
  have hv := sideLimit (V a b) a ⟨a₁,a₂⟩ _ hc fun t =>
    (le_add_of_nonneg_right (sideNonneg b (-U a b (t+1)) ⟨b₁,b₂⟩)).trans (currentGap a b t)
  have hu := sideLimit (fun t => -U a b (t+1)) b ⟨b₁,b₂⟩ _ hc fun t =>
    (le_add_of_nonneg_left (sideNonneg a (V a b t) ⟨a₁,a₂⟩)).trans (currentGap a b t)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [Function.comp_def,U] using hu.neg.add_const a
  · simpa [V] using hv.add_const b

lemma nonzeroLimit {a b r s : ℝ} (hn : N (normal a b) a b)
    (hr : Tendsto (R (normal a b)) atTop (𝓝 r))
    (hs : Tendsto (S (normal a b)) atTop (𝓝 s)) : 0 < r ∧ 0 < s := by
  obtain ⟨n,h1,h2,_⟩ := hn
  exact ⟨h1.trans_le (ge_of_tendsto hr (by
    filter_upwards [eventually_ge_atTop n] with t ht;exact monoR _ ht)),
    h2.trans_le (ge_of_tendsto hs (by
    filter_upwards [eventually_ge_atTop n] with t ht;exact monoS _ ht))⟩

lemma unproject (p q : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : p = upd q w) (hl : 0 < len p) (hx : 0 < mix p true) (hy : mix p true < 1)
    (i : Bool) : p i = q i+(index i-mix q true)*w := by
  have h0 := hl.trans_le (len_le p hp)
  have g : 0 < p i := by
    cases i
    · rw [(decomp p hp).2];exact mul_pos h0 (sub_pos.mpr hy)
    · rw [(decomp p hp).1];exact mul_pos h0 hx
  rw [he] at g ⊢
  exact max_eq_right (le_of_not_ge fun a => by
    rw [show upd q w i = 0 from max_eq_left a] at g; exact (lt_irrefl _) g)
lemma stops {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hx : Tendsto (X (normal a b)) atTop (𝓝 a))
    (hy : Tendsto (Y (normal a b)) atTop (𝓝 b)) :
    let A := normal a b
    ∀ᶠ t in atTop,
     (∀ i, seedP A (t+1) i = seedP A t i + (index i-X A t)*V a b t) ∧
     (∀ i, seedQ A (t+1) i = seedQ A t i + (index i-Y A t)*(-U a b (t+1))) := by
  intro A
  obtain ⟨m,r,s,_⟩ := hn
  filter_upwards [eventuallyIn hx ho.1 ho.2.1,eventuallyIn hy ho.2.2.1 ho.2.2.2.1,
    eventually_ge_atTop m] with n ix iy hm
  have hmt := hm.trans (Nat.le_succ n)
  refine ⟨unproject _ _ _ (seedposP A _) ?_ (r.trans_le (monoR A hmt)) ix.1 ix.2,
    unproject _ _ _ (seedposQ A _) ?_ (s.trans_le (monoS A hmt)) iy.1 iy.2⟩
  · rw [p_step,formulaD]; rfl
  · rw [q_step,formulaE, U,neg_sub]

lemma boundedCoord {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) :
    ∃ p₀ q₀ : ℝ, 0 < p₀ ∧ 0 < q₀ ∧ (p₀*q₀)^2 < 3 ∧
      Tendsto (p a b) atTop (𝓝 p₀) ∧ Tendsto (q a b) atTop (𝓝 q₀) ∧
      Tendsto (u a b) atTop (𝓝 0) ∧ Tendsto (v a b) atTop (𝓝 0) := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  obtain ⟨rx,ry⟩ := nonzeroLimit hn hr hs
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  have pp := Real.sqrt_pos.mpr (div_pos (cpos a) rx)
  have qp := Real.sqrt_pos.mpr (div_pos (cpos b) ry)
  have hu : Tendsto (p a b) atTop (𝓝 (√(c a/r))) :=
    ((tendsto_const_nhds (x:=c a)).div hr rx.ne').sqrt
  have hv : Tendsto (q a b) atTop (𝓝 (√(c b/s))) :=
    ((tendsto_const_nhds (x:=c b)).div hs ry.ne').sqrt
  obtain ⟨M,hm,he⟩ := coords ho hn
  have hk := le_of_tendsto ((hu.mul hv).pow 2) (he.mono fun _ hh => hh.2.2.1)
  refine ⟨_,_,pp,qp,hk.trans_lt hm,hu,hv,?_,?_⟩
  · have ht := (hx.sub_const a).div hu pp.ne'
    rwa [sub_self,zero_div] at ht
  · have ht := (hy.sub_const b).div hv qp.ne'
    rwa [sub_self,zero_div] at ht


def hcoeff (a x : ℝ) :=
  c a / (radial x * (radial a * radial x + (a*x+(1-a)*(1-x))))
lemma cRad (a : ℝ) : c a = radial a * AltRM.f a := by
  unfold c
  rw [show AltRM.f a^3 = AltRM.f a * AltRM.f a^2 by ring,
    Real.sqrt_mul (fpos a).le,Real.sqrt_sq (fpos a).le]
  rfl

lemma hcoeffLimit {f : ℕ → ℝ} {a : ℝ} (ha : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => hcoeff a (f n)) atTop (𝓝 (1/2)) := by
  have h := radLim ha
  have e := h.mul ((h.const_mul (radial a)).add
    ((ha.const_mul a).add (((tendsto_const_nhds (x:=(1:ℝ))).sub ha).const_mul (1-a))))
  have eq : radial a * (radial a * radial a + (a*a+(1-a)*(1-a))) = 2*c a := by
    rw [cRad,← sq, radsq,AltRM.f];ring
  rw [eq] at e
  have he := (tendsto_const_nhds (x:=c a)).div e (mul_pos (by norm_num) (cpos _)).ne'
  rw [show c a / (2*c a) = 1/2 by have hc := cpos a;field_simp;ring] at he
  exact he

lemma hcoeffEq (seedP : Vec) (a : ℝ) (hp : ∀ i, 0 ≤ seedP i) (hr : 0 < len seedP)
    (ha : 0 < a ∧ a < 1) :
    loss a seedP = hcoeff a (mix seedP true) * ((mix seedP true-a)/√(c a/len seedP))^2 := by
  let x := mix seedP true
  let m := seedP true + seedP false
  have hm : 0 < m := hr.trans_le (len_le _ hp)
  have hc := cpos a
  have eq : len seedP = m*radial x := radialEq seedP hp
  have hex : radial a*len seedP+projection a seedP = m*(radial a*radial x+(a*x+(1-a)*(1-x))) := by
    rw [eq,projection]
    have ht : seedP true = m*x := (decomp seedP hp).1
    have hf : seedP false = m*(1-x) := (decomp seedP hp).2
    rw [ht,hf];ring
  have he := determinant a seedP hp
  rw [hex] at he
  have hx := radpos x
  have hder : 0 < radial a * radial x + (a*x+(1-a)*(1-x)) := by
    apply pos_of_mul_pos_right _ hm.le
    rw [← hex]
    exact add_pos_of_pos_of_nonneg (mul_pos (radpos _) hr) (projNN a _ ha hp)
  change loss a seedP = hcoeff a x * ((x-a)/√(c a/len seedP))^2
  rw [div_pow,Real.sq_sqrt (div_pos hc hr).le,eq,hcoeff]
  change loss a seedP * (m * (radial a * radial x + (a*x+(1-a)*(1-x)))) = m^2*(x-a)^2 at he
  apply mul_left_cancel₀ hm.ne'
  field_simp
  linear_combination (radial x*c a) * he

def polyA (k m n : ℝ) := (k*m/2+n/2)/(3-k^2)
def polyG (k m n : ℝ) := -(-k*n+m/2+k*n/2)/(3-k^2)
def polyE (k m n : ℝ) := (m/2+3*k*polyA k m n+3*polyG k m n)/2
def polyF (k m n : ℝ) := (3*polyA k m n+3*k*polyG k m n-n/2)/2
def bx (k m n x y : ℝ) := k*(polyA k m n*x+polyE k m n*y)
def byc (k m n x y : ℝ) := k*(polyF k m n*x+polyG k m n*y)
lemma polyRewrite (k m n x y : ℝ) : poly k m n x y = bx k m n x y*x^2+byc k m n x y*y^2 := by
  change k*AltRM.cubic (polyA k m n) (polyE k m n) (polyF k m n) (polyG k m n) x y = _
  unfold AltRM.cubic bx byc
  ring

lemma polyLimit {f g h x y : ℕ → ℝ} {k m n : ℝ} (hk : k^2 < 3)
    (a : Tendsto f atTop (𝓝 k)) (b : Tendsto g atTop (𝓝 m)) (c : Tendsto h atTop (𝓝 n))
    (d : Tendsto x atTop (𝓝 0)) (e : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun t => bx (f t) (g t) (h t) (x t) (y t)) atTop (𝓝 0) ∧
    Tendsto (fun t => byc (f t) (g t) (h t) (x t) (y t)) atTop (𝓝 0) := by
  have den := (tendsto_const_nhds (x:=(3:ℝ))).sub (a.pow 2)
  have nn := (sub_pos.mpr hk).ne'
  have hA := (((a.mul b).div_const 2).add (c.div_const 2)).div den nn
  have hG := ((((a.neg.mul c).add (b.div_const 2)).add ((a.mul c).div_const 2)).neg).div den nn
  have hE := (((b.div_const 2).add ((a.const_mul 3).mul hA)).add (hG.const_mul 3)).div_const 2
  have hF := (((hA.const_mul 3).add ((a.const_mul 3).mul hG)).sub (c.div_const 2)).div_const 2
  have hx := a.mul ((hA.mul d).add (hE.mul e))
  have hy := a.mul ((hF.mul d).add (hG.mul e))
  simp only [mul_zero,add_zero] at hx hy
  exact ⟨hx,hy⟩

def jx (a b : ℝ) (t : ℕ) := hcoeff a (X (normal a b) t) +
  bx (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
def jy (a b : ℝ) (t : ℕ) := hcoeff b (Y (normal a b) t) +
  byc (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)

theorem jExact {a b : ℝ} (ho : OpenPair a b) (t : ℕ) (hr : 0 < R (normal a b) t)
    (hs : 0 < S (normal a b) t) : J a b t =
    jx a b t*u a b t^2 + jy a b t*v a b t^2 + k a b t*u a b t*v a b t/2 := by
  have hx : loss a (seedP (normal a b) t) = hcoeff a (X (normal a b) t)*u a b t^2 :=
    hcoeffEq _ _ (seedposP _ _) hr ⟨ho.1,ho.2.1⟩
  have hy : loss b (seedQ (normal a b) t) = hcoeff b (Y (normal a b) t)*v a b t^2 :=
    hcoeffEq _ _ (seedposQ _ _) hs ⟨ho.2.2.1,ho.2.2.2.1⟩
  have pp : 0 < p a b t := sqrt_pos.mpr (div_pos (cpos _) hr)
  have qp : 0 < q a b t := sqrt_pos.mpr (div_pos (cpos _) hs)
  have he : k a b t*u a b t*v a b t = U a b t*V a b t := by
    rw [k,u,v];field_simp;ring
  rw [J,H,hx,hy,he,B,polyRewrite,jx,jy]
  ring



lemma quadBounds (c d x y k : ℝ) (hc : 15/32 ≤ c ∧ c ≤ 1)
    (hd : 15/32 ≤ d ∧ d ≤ 1) (hk : 0 ≤ k ∧ k^2 ≤ 3) :
    (x^2+y^2)/32 ≤ c*x^2+d*y^2+k*x*y/2 ∧
    c*x^2+d*y^2+k*x*y/2 ≤ 2*(x^2+y^2) := by
  have hb : 0 ≤ 7/4-k := by nlinarith [hk.1,hk.2]
  have h1 := mul_nonneg hb (add_nonneg (sq_nonneg x) (sq_nonneg y))
  constructor
  · linarith only [h1,mul_nonneg hk.1 (sq_nonneg (x+y)),
      mul_le_mul_of_nonneg_right hc.1 (sq_nonneg x),mul_le_mul_of_nonneg_right hd.1 (sq_nonneg y)]
  · linarith only [h1,mul_nonneg hk.1 (sq_nonneg (x-y)),sq_nonneg x,sq_nonneg y,
      mul_le_mul_of_nonneg_right hc.2 (sq_nonneg x),mul_le_mul_of_nonneg_right hd.2 (sq_nonneg y)]

theorem compactEnergy {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) :
    Tendsto (J a b) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, 0 < radius2 a b t ∧ radius2 a b t / 32 ≤ J a b t ∧ J a b t ≤ 2*radius2 a b t := by
  obtain ⟨p₀,q₀,_,_,hk,hp,hq,hu,hv⟩ := boundedCoord ho hn hb
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  obtain ⟨bx',by'⟩ := polyLimit hk (hp.mul hq) (hp.const_mul (mu a)) (hq.const_mul (mu b)) hu hv
  have f : Tendsto (jx a b) atTop (𝓝 (1/2)) := by
    have g := (hcoeffLimit hx).add bx'
    rw [add_zero] at g; exact g
  have g : Tendsto (jy a b) atTop (𝓝 (1/2)) := by
    have g := (hcoeffLimit hy).add by'
    rw [add_zero] at g; exact g
  have bounds {z : ℕ → ℝ} (h : Tendsto z atTop (𝓝 (1/2))) :
      ∀ᶠ t in atTop, 15/32 ≤ z t ∧ z t ≤ 1 := by
    filter_upwards [(tendsto_order.1 h).1 (15/32) (by norm_num),
      (tendsto_order.1 h).2 1 (by norm_num)] with n u v
    exact ⟨u.le,v.le⟩
  obtain ⟨M,hM,hh⟩ := coords ho hn
  obtain ⟨n,hr,hs,_⟩ := hn
  have he : ∀ᶠ t in atTop,
      0 < radius2 a b t ∧ radius2 a b t/32 ≤ J a b t ∧ J a b t ≤ 2*radius2 a b t := by
    filter_upwards [hh,eventually_ge_atTop n,bounds f,bounds g] with t h ht fc gc
    rw [jExact ho _ (hr.trans_le (monoR _ ht)) (hs.trans_le (monoS _ ht))]
    exact ⟨h.2.2.2,quadBounds _ _ _ _ _ fc gc ⟨(mul_pos h.1 h.2.1).le,h.2.2.1.trans hM.le⟩⟩
  have hz := ((hu.pow 2).add (hv.pow 2)).const_mul 2
  norm_num at hz
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (he.mono fun _ h => (div_pos h.1 (by norm_num)).le.trans h.2.1)
    (he.mono fun _ h => h.2.2),he⟩

lemma barrierZero (f z : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hm : Monotone z) (hb : ∃ B, ∀ n, z n ≤ B)
    (hz : Tendsto z atTop (𝓝 (⨆ i, z i)))
    (hf : Tendsto f atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < f n)
    (he : ∀ᶠ n in atTop, f n - f (n+1) ≤ C*f n*inc z n) : False := by
  have hi : Tendsto (inc z) atTop (𝓝 0) := by
    have e := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
    rw [sub_self] at e;exact e
  have hsmall := hi.const_mul C
  rw [mul_zero] at hsmall
  obtain ⟨l,hl⟩ := increments (fun t => log (f t) + 2*C*z t) (by
    filter_upwards [he,hp,(tendsto_order.1 hsmall).2 (1/2) (by norm_num)] with n h hn hd
    have hh : f n ≤ 2*f (n+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hd.le hn.le,h]
    have hn' : 0 < f (n+1) := by linarith
    have hy := Real.log_le_sub_one_of_pos (div_pos hn hn')
    rw [Real.log_div hn.ne' hn'.ne'] at hy
    have hq : f n/f (n+1) ≤ 1+2*C*inc z n := by
      rw [div_le_iff₀ hn']
      have hnz : 0 ≤ inc z n := sub_nonneg.mpr (hm (Nat.le_succ n))
      linarith only [h,mul_le_mul_of_nonneg_left hh (mul_nonneg hc hnz)]
    unfold inc at hq
    linarith only [hy,hq])
  obtain ⟨B,hB⟩ := hb
  obtain ⟨n,hn,hn',hs⟩ :=
    (hl.and (hp.and ((tendsto_order.1 hf).2 _ (exp_pos (l-2*C*B))))).exists
  have e : l-2*C*B ≤ log (f n) := by nlinarith only [hn,mul_le_mul_of_nonneg_left (hB n) hc]
  exact not_lt_of_ge ((exp_le_exp.mpr e).trans_eq (exp_log hn')) hs

/-- The local estimate needed to rule out a bounded orbit. It requires
only a one-sided bound, without a limit or an explicit growth rate. -/
def LocalLoss (a b : ℝ) : Prop := Bounded (normal a b) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, J a b n - J a b (n+1) ≤
    C * radius2 a b n * inc (L a b) n

theorem unboundedOfLocal {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (h : LocalLoss a b) : ¬ Bounded (normal a b) := by
  intro hb
  obtain ⟨C,hc,hstep⟩ := h hb
  obtain ⟨hl,hpos⟩ := compactEnergy ho hn hb
  obtain ⟨B,hB⟩ := hb
  have bound (n : ℕ) : L a b n ≤ B := (compare a b ho n).2.trans (hB n)
  have limit := tendsto_atTop_ciSup (Lmono a b) (show BddAbove (Set.range (L a b))
    from ⟨B, by rintro _ ⟨i,rfl⟩;exact bound i⟩)
  apply barrierZero (J a b) (L a b) (32*C) (by positivity) (Lmono a b) ⟨B,bound⟩ limit hl
  · exact hpos.mono fun _ e => lt_of_lt_of_le (by linarith [e.1]) e.2.1
  · filter_upwards [hpos,hstep] with n e g
    have hi : 0 ≤ inc (L a b) n := sub_nonneg.mpr (Lmono a b (Nat.le_succ n))
    exact g.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left e.2.1 hc]) hi)

end Restart
