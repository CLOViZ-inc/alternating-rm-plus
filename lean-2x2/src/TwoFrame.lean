import TwoJets
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
def eps (a b : ℝ) := small (L a b)
def scale0 (a b : ℝ) (t : ℕ) := p a b t * rad a b t
def ratio0 (a b : ℝ) (t : ℕ) := q a b t / p a b t
def nx (a b : ℝ) (t : ℕ) := u a b t / rad a b t
def ny (a b : ℝ) (t : ℕ) := v a b t / rad a b t
def jump0 (a b : ℝ) (t : ℕ) := k a b t * scale0 a b t
def tick (a b : ℝ) (t : ℕ) := jump0 a b t ^ 2

lemma sqPosFrame {a b : ℝ} {t : ℕ} (hp : 0 < p a b t)
    (hq : 0 < q a b t) (hr : 0 < radius2 a b t) :
    0 < rad a b t ∧ 0 < scale0 a b t ∧ 0 < k a b t ∧ 0 < jump0 a b t ∧ 0 < tick a b t := by
  have r : 0 < rad a b t := sqrt_pos.mpr hr
  have l : 0 < scale0 a b t := mul_pos hp r
  have w := mul_pos (mul_pos hp hq) l
  exact ⟨r,l,mul_pos hp hq,w,pow_pos w _⟩

lemma unitVector {a b : ℝ} {t : ℕ} (hr : 0 < rad a b t) :
    nx a b t ^ 2 + ny a b t ^ 2 = 1 := by
  rw [nx,ny,div_pow,div_pow,← add_div,← radius2,← radSq,div_self (pow_ne_zero _ hr.ne')]

lemma scaleRatioBound {a b R S : ℝ} (hr : 0 < R) (hs : 0 < S) (h : R ≤ 20*S) :
    |√(c b/S)/√(c a/R)| ≤ √(20*c b/c a) := by
  have x := div_pos (cpos b) hs
  have y := div_pos (cpos a) hr
  rw [abs_of_pos (div_pos (sqrt_pos.mpr x) (sqrt_pos.mpr y)),← Real.sqrt_div x.le]
  apply Real.sqrt_le_sqrt
  rw [div_div_div_comm, div_le_div_iff₀ (by positivity : 0 < S / R) (cpos a)]
  have p := cpos a
  have q := cpos b
  field_simp
  rw [le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left h q.le]

lemma epsScaleBound {x y z : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (he : x ≤ 21*y) (hz : 0 < z) :
    |√(z/y)| ≤ √(21*z)*x ^ (-(1/4:ℝ)) := by
  have xp := zero_lt_one.trans_le hx
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ √(21*z)*x ^ (-(1/4:ℝ)))).mp
  rw [sq_abs,sq_sqrt (div_pos hz hy).le,mul_pow,sq_sqrt (by positivity : 0 ≤ 21*z),smallSq xp,
    ← div_eq_mul_inv,div_le_div_iff₀ hy (sqrt_pos.mpr xp)]
  have hh : √x ≤ x := by nlinarith only [sq_sqrt xp.le,hx,mul_le_mul_of_nonneg_left hx xp.le]
  linarith only [mul_le_mul_of_nonneg_left (hh.trans he) hz.le]

namespace Far
variable {a b : ℝ}
lemma eps0 (h : Far a b) : Tendsto (eps a b) atTop (𝓝 0) := smallLimit h.hl
lemma positive (h : Far a b) : ∀ᶠ t in atTop, 0 < rad a b t ∧ 0 < scale0 a b t ∧
    0 < k a b t ∧ 0 < jump0 a b t ∧ 0 < tick a b t :=
  h.valid.mono fun _ e => sqPosFrame e.2.2.1 e.2.2.2.1 e.2.2.2.2.1
lemma normed (h : Far a b) : ∀ᶠ t in atTop, nx a b t ^ 2 + ny a b t ^ 2 = 1 :=
  h.positive.mono fun _ e => unitVector e.1
lemma nxB (h : Far a b) : C0 (eps a b) (nx a b) (nx a b) := by
  apply Near.self
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h.normed] with t ht
  rw [pow_zero,one_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (ny a b t)]
lemma nyB (h : Far a b) : C0 (eps a b) (ny a b) (ny a b) := by
  apply Near.self
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h.normed] with t ht
  rw [pow_zero,one_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (nx a b t)]
lemma ratioB (h : Far a b) : C0 (eps a b) (ratio0 a b) (ratio0 a b) := by
  apply Near.self
  refine ⟨√(20*c b/c a),sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (cpos _)) (cpos _)),?_⟩
  filter_upwards [h.balanced] with t ht
  rw [pow_zero,mul_one]
  exact scaleRatioBound ht.1 ht.2.1 ht.2.2.1
lemma kSmall (h : Far a b) : C0 (eps a b) (k a b) (con 0) := by
  have op : O (eps a b) 1 (p a b) := by
    refine ⟨√(21*c a),sqrt_pos.mpr (mul_pos (by norm_num) (cpos _)),?_⟩
    filter_upwards [h.balanced,h.hl.eventually (eventually_ge_atTop 1)] with n t l
    have g := (compare a b h.op n).2
    unfold total at g
    have r : L a b n ≤ 21*R (normal a b) n := by linarith only [g,t.2.2.2.1]
    rw [pow_one]
    exact (epsScaleBound l t.1 r (cpos _)).trans (mul_le_mul_of_nonneg_left
      (le_abs_self _) (sqrt_nonneg _))
  exact Near.zOfO h.eps0 (op.times (O.bd h.q0))
lemma devO (h : Far a b) : O (eps a b) 1 (U a b) ∧ O (eps a b) 1 (V a b) := by
  obtain ⟨C,hc,z⟩ := h.smallDev
  constructor <;> refine ⟨C,hc,?_⟩ <;> filter_upwards [z] with n hn <;> rw [pow_one]
  · exact hn.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)
  · exact hn.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)
lemma sSmall (h : Far a b) : C0 (eps a b) (scale0 a b) (con 0) := by
  have t : O (eps a b) 0 (fun n => p a b n / q a b n) := by
    refine ⟨√(20*c a/c b),sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (cpos _)) (cpos _)),?_⟩
    filter_upwards [h.balanced] with t ht
    rw [pow_zero,mul_one]
    exact scaleRatioBound ht.2.1 ht.1 ht.2.2.2.1
  have o := h.devO.1.sq.add (t.mul h.devO.2).sq
  obtain ⟨C,hc,g⟩ := o
  apply Near.zOfO h.eps0
  refine ⟨√C,sqrt_pos.mpr hc,?_⟩
  filter_upwards [g,h.valid] with n hn hv
  have hp := hv.2.2.1
  have hq := hv.2.2.2.1
  have e : scale0 a b n^2 = U a b n^2 + (p a b n/q a b n*V a b n)^2 := by
    rw [scale0,mul_pow,radSq,radius2,u,v];field_simp; ring
  rw [pow_one]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ √C*|eps a b n|)).mp
  rw [sq_abs,e,mul_pow (√C),sq_sqrt hc.le]
  exact (le_abs_self _).trans hn
lemma jumpSmall (h : Far a b) : C0 (eps a b) (jump0 a b) (con 0) :=
  h.kSmall.zleft h.sSmall
lemma tickSmall (h : Far a b) : C0 (eps a b) (tick a b) (con 0) :=
  h.jumpSmall.sq.dst fun _ => by norm_num [con]
end Far
end Two
