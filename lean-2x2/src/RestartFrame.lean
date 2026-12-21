import RestartGlobal
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

abbrev C0 (e f g : SeqR) := Near e 0 f g
def con (a : ℝ) : SeqR := fun _ => a
def diffQ (d f g : SeqR) (t : ℕ) := (f t-g t)/d t
structure Jet (e d f g a b : SeqR) : Prop where
  left : C0 e f a
  right : C0 e g a
  slope : C0 e (diffQ d f g) b
namespace Near
variable {e f g a b : SeqR}
lemma fix (h : C0 e f g) (hf : ∀ᶠ t in atTop, f t=a t)
    (hg : ∀ᶠ t in atTop, g t=b t) : C0 e a b := h.change hf hg
lemma both (h : C0 e f g) (hf : ∀ t, f t=a t)
    (hg : ∀ t, g t=b t) : C0 e a b := h.change (Eventually.of_forall hf) (Eventually.of_forall hg)
lemma src (h : C0 e f g) (hf : ∀ᶠ t in atTop, f t=a t) : C0 e a g :=
  h.change hf (Eventually.of_forall fun _ => rfl)
lemma dst (h : C0 e f g) (hg : ∀ t, g t=a t) : C0 e f a :=
  h.change (Eventually.of_forall fun _ => rfl) (Eventually.of_forall hg)
lemma zleft (h : C0 e f (con 0)) (v : C0 e a b) : C0 e (fun n => f n*a n) (con 0) :=
  (h.mul v).dst (fun _ => zero_mul _)
lemma zright (h : C0 e f g) (v : C0 e a (con 0)) : C0 e (fun n => f n*a n) (con 0) :=
  (h.mul v).dst (fun _ => mul_zero _)
lemma tend {z : ℝ} (h : C0 e f (con z)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z) := by
  obtain ⟨C,hc,r⟩ := h.e
  have q := (he.abs.const_mul C)
  rw [abs_zero,mul_zero] at q
  have l := q.const_sub z
  have u := q.const_add z
  rw [sub_zero] at l;rw [add_zero] at u
  simp only [con,Nat.zero_add,pow_one] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [r] with t ht;linarith only [(abs_le.mp ht).1]
  · filter_upwards [r] with t ht;linarith only [(abs_le.mp ht).2]
lemma quot {z : ℝ} (h : C0 e f g) (v : C0 e a (con z)) (he : Tendsto e atTop (𝓝 0))
    (hz : z ≠ 0) : C0 e (fun t => f t/a t) (fun t => g t/z) :=
  h.ratio v (v.tend he) tendsto_const_nhds hz
lemma byConst (h : C0 e f g) (c : ℝ) : C0 e (fun t => f t/c) (fun t => g t/c) :=
  (h.scale c⁻¹).both (fun _ => (div_eq_inv_mul _ _).symm) (fun _ => (div_eq_inv_mul _ _).symm)
lemma zOfO (he : Tendsto e atTop (𝓝 0)) (h : O e 1 f) : C0 e f (con 0) :=
  ⟨h.bounded he,O.cn _,h.ringEq fun _ => (sub_zero _).symm⟩
lemma zeroO (h : C0 e f (con 0)) : O e 1 f := h.e.ringEq fun _ => sub_zero _
end Near
namespace Jet
variable {e d f g a b F G A B : SeqR}
lemma same (h : C0 e f a) (d : SeqR) : Jet e d f f a (con 0) :=
  ⟨h,h,(Near.const e 0).both (fun t => by simp [diffQ]) (fun _ => rfl)⟩
lemma cn (e d : SeqR) (x : ℝ) : Jet e d (con x) (con x) (con x) (con 0) :=
  same (Near.const _ _) _
lemma add (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n+F n) (fun n => g n+G n) (fun n => a n+A n) (fun n => b n+B n) :=
  ⟨h.left.add i.left,h.right.add i.right,(h.slope.add i.slope).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma sub (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n-F n) (fun n => g n-G n) (fun n => a n-A n) (fun n => b n-B n) :=
  ⟨h.left.sub i.left,h.right.sub i.right,(h.slope.sub i.slope).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma mul (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n*F n) (fun n => g n*G n) (fun n => a n*A n)
      (fun n => b n*A n+a n*B n) :=
  ⟨h.left.mul i.left,h.right.mul i.right,
    ((h.slope.mul i.left).add (h.right.mul i.slope)).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma scale (h : Jet e d f g a b) (x : ℝ) :
    Jet e d (fun t => x*f t) (fun t => x*g t) (fun t => x*a t) (fun t => x*b t) :=
  ⟨h.left.scale x,h.right.scale x,(h.slope.scale x).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma divC (h : Jet e d f g a b) (x : ℝ) :
    Jet e d (fun t => f t/x) (fun t => g t/x) (fun t => a t/x) (fun t => b t/x) :=
  ⟨h.left.byConst x,h.right.byConst x,(h.slope.byConst x).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma sq (h : Jet e d f g a b) :
    Jet e d (fun t => f t^2) (fun t => g t^2) (fun t => a t^2) (fun t => 2*a t*b t) :=
  ⟨h.left.sq,h.right.sq,(h.mul h).slope.both (fun _ => by unfold diffQ;ring) (fun _ => by ring)⟩
lemma cube (h : Jet e d f g a b) :
    Jet e d (fun t => f t^3) (fun t => g t^3) (fun t => a t^3) (fun t => 3*a t^2*b t) :=
  ⟨(h.sq.left.mul h.left).both (fun _ => by ring) (fun _ => by ring),
    (h.sq.right.mul h.right).both (fun _ => by ring) (fun _ => by ring),
    (h.sq.mul h).slope.both (fun _ => by unfold diffQ;ring) (fun _ => by ring)⟩
lemma change (h : Jet e d f g a b) (hx : ∀ᶠ t in atTop, f t=F t)
    (hy : ∀ᶠ t in atTop, g t=G t) (hu : ∀ᶠ t in atTop, a t=A t) (hv : ∀ᶠ t in atTop, b t=B t) :
    Jet e d F G A B := by
  refine ⟨h.left.change hx hu,h.right.change hy hu,h.slope.change ?_ hv⟩
  filter_upwards [hx,hy] with t u v;rw [diffQ,diffQ,u,v]
lemma lead (h : Jet e d f g a b) (hu : ∀ t, a t=A t) (hv : ∀ t, b t=B t) :
    Jet e d f g A B :=
  h.change (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall hu) (Eventually.of_forall hv)
lemma denom {z : ℝ} (h : Jet e d f g a b) (i : Jet e d F G (con z) B)
    (he : Tendsto e atTop (𝓝 0)) (hz : z ≠ 0) :
    Jet e d (fun t => f t/F t) (fun t => g t/G t) (fun t => a t/z)
      (fun t => (b t*z-a t*B t)/(z*z)) := by
  refine ⟨h.left.quot i.left he hz,h.right.quot i.right he hz,?_⟩
  apply (((h.slope.mul i.right).sub (h.right.mul i.slope)).quot (i.left.mul i.right) he
    (mul_ne_zero hz hz)).src
  filter_upwards [(i.left.tend he).eventually_ne hz,(i.right.tend he).eventually_ne hz] with t p q
  unfold diffQ
  rw [div_sub_div _ _ p q]
  ring
lemma slower {s z : SeqR} (h : Jet e d f g a b) (hs : ∀ᶠ t in atTop, d t=s t*z t)
    (hn : ∀ᶠ t in atTop, d t ≠ 0) (hx : C0 e z (con 0)) : Jet e s f g a (con 0) := by
  refine ⟨h.left,h.right,(h.slope.zright hx).src ?_⟩
  filter_upwards [hs,hn] with t ht nt
  rw [diffQ,diffQ,ht]
  rw [ht] at nt
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp nt
  field_simp;ring
end Jet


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



def mr (a b : ℝ) := shiftCoef a (X (normal a b)) (R (normal a b))
def ms (a b : ℝ) := shiftCoef b (Y (normal a b)) (S (normal a b))
def lr0 (a b : ℝ) := linCoef a (X (normal a b)) (R (normal a b))
def ls0 (a b : ℝ) := linCoef b (Y (normal a b)) (S (normal a b))
def wx (a b : ℝ) (t : ℕ) := nx a b t + k a b t * mr a b t * ny a b t
def wy (a b : ℝ) (t : ℕ) := ny a b t - k a b t * ms a b t * wx a b t
def fx (a b : ℝ) (t : ℕ) := nx a b t + k a b t * ny a b t
def fy (a b : ℝ) (t : ℕ) := ny a b t - k a b t * fx a b t
def rel (R : SeqR) (t : ℕ) := inc R t/R t

structure SideData (e s k d F M x R A B i w W : SeqR) (a : ℝ) : Prop where
  lim : Tendsto e atTop (𝓝 0)
  se : C0 e s (con 0)
  ke : C0 e k (con 0)
  ie : C0 e i i
  ae : C0 e A A
  be : C0 e B A
  we : C0 e w W
  xe : Tendsto x atTop (𝓝 a)
  fe : Tendsto F atTop (𝓝 (1/2))
  me : Tendsto M atTop (𝓝 1)
  he : ∀ᶠ t in atTop, 0 < s t ∧ 0 < k t ∧ d t = (k t * s t)^2 ∧
    x t-a=s t*A t ∧ x (t+1)-a=s t*B t ∧
    rel R t=d t * (F t*i t^2/(radial a*c a)*w t^2) ∧
    F t = (AltRM.f (x t)/AltRM.f a)/(2+rel R t) ∧
    M t = (AltRM.f (x t)/AltRM.f a)*(radial (x (t+1))/radial a)/(1+rel R t)

lemma coeffIdentity (a : ℝ) (x R : SeqR) (t : ℕ) (hr : 0 < R t) (hr' : R t ≤ R (t+1)) :
    linCoef a x R t = (AltRM.f (x t)/AltRM.f a)/(2+rel R t) ∧
    shiftCoef a x R t = (AltRM.f (x t)/AltRM.f a)*(radial (x (t+1))/radial a)/(1+rel R t) := by
  have hc := radpos a
  have hf := fpos a
  have ht := hr.trans_le hr'
  have he : 2+rel R t = (R (t+1)+R t)/R t := by unfold rel inc;field_simp;ring
  have hg : 1+rel R t = R (t+1)/R t := by unfold rel inc;field_simp
  rw [he,hg,linCoef,shiftCoef,cRad,one_add_div ht.ne']
  constructor <;> field_simp <;> ring_nf; simp

namespace Far
variable {a b : ℝ}
lemma rLim (h : Far a b) : Tendsto (lr0 a b) atTop (𝓝 (1/2)) ∧
    Tendsto (mr a b) atTop (𝓝 1) := coefRate h.actual.hx h.slow.1
lemma sLim (h : Far a b) : Tendsto (ls0 a b) atTop (𝓝 (1/2)) ∧
    Tendsto (ms a b) atTop (𝓝 1) := coefRate h.actual.hy h.slow.2
lemma wxC (h : Far a b) : C0 (eps a b) (wx a b) (nx a b) :=
  (h.nxB.add ((h.kSmall.zleft (Near.self (O.bd h.rLim.2))).zleft h.nyB)).dst fun _ => add_zero _
lemma wyC (h : Far a b) : C0 (eps a b) (wy a b) (ny a b) :=
  (h.nyB.sub ((h.kSmall.zleft (Near.self (O.bd h.sLim.2))).zleft h.wxC)).dst fun _ => sub_zero _

lemma precise (h : Far a b) :
    let A := normal a b
    ∀ᶠ t in atTop,
      U a b t = scale0 a b t*nx a b t ∧ V a b t = scale0 a b t*(ratio0 a b t*ny a b t) ∧
      U a b (t+1) = scale0 a b t*wx a b t ∧
      V a b (t+1) = scale0 a b t*(ratio0 a b t*wy a b t) ∧
      radial a*inc (R A) t = lr0 a b t*p a b t^2*V a b t^2 ∧
      radial b*inc (S A) t = ls0 a b t*q a b t^2*(-U a b (t+1))^2 ∧
      inc (X A) t = mr a b t*p a b t^2*V a b t ∧
      inc (Y A) t = ms a b t*q a b t^2*(-U a b (t+1)) := by
  intro A
  filter_upwards [h.valid,h.positive,(tendsto_add_atTop_nat 1).eventually h.valid,
    stops h.op h.en h.actual.hx h.actual.hy] with t ht hz ht' hs
  have er := stepExact _ _ _ (seedposP A t) (seedposP A (t+1)) ht'.1 hs.1
  have es := stepExact _ _ _ (seedposQ A t) (seedposQ A (t+1)) ht'.2.1 hs.2
  have r := rateExact (a:=a) (x:=X A) (R:=R A) t (V a b t) ht.1 ht'.1 er.1 er.2
  have s := rateExact (a:=b) (x:=Y A) (R:=S A) t (-U a b (t+1)) ht.2.1 ht'.2.1 es.1 es.2
  have p' := ht.2.2.1
  have z := hz.1
  have u1 : U a b t = scale0 a b t*nx a b t := by
    rw [← ht.2.2.2.2.2.1,scale0,nx];field_simp;ring
  have v1 : V a b t = scale0 a b t*(ratio0 a b t*ny a b t) := by
    rw [← ht.2.2.2.2.2.2,scale0,ratio0,ny];field_simp
  have u2 : U a b (t+1) = scale0 a b t*wx a b t := by
    have e : inc (U a b) t = mr a b t*p a b t^2*V a b t := by
      simp only [inc,U,sub_sub_sub_cancel_right];exact r.2
    rw [inc,u1,v1,ratio0] at e
    rw [wx,k]
    rw [sub_eq_iff_eq_add.mp e];field_simp;ring
  refine ⟨u1,v1,u2,?_,r.1,s.1,r.2,s.2⟩
  have e : inc (V a b) t = ms a b t*q a b t^2*(-U a b (t+1)) := by
    simp only [inc,V,sub_sub_sub_cancel_right];exact s.2
  rw [inc,v1,u2] at e
  rw [sub_eq_iff_eq_add.mp e,wy,k,ratio0];field_simp;ring

lemma rowData (h : Far a b) :
    let A := normal a b
    SideData (eps a b) (scale0 a b) (k a b) (tick a b) (lr0 a b) (mr a b)
      (X A) (R A) (nx a b) (wx a b) (con 1) (ny a b) (ny a b) a := by
  intro A
  refine ⟨h.eps0,h.sSmall,h.kSmall,Near.const _ _,h.nxB,h.wxC,h.nyB,h.actual.hx,
    h.rLim.1,h.rLim.2,?_⟩
  filter_upwards [h.precise,h.valid,h.positive] with t g ht hz
  refine ⟨hz.2.1,hz.2.2.1,rfl,g.1,g.2.2.1,?_,coeffIdentity _ _ _ _ ht.1 (Rp _ _).1⟩
  have eq : c a = p a b t^2 * R A t := by
    rw [p,sq_sqrt (div_pos (cpos a) ht.1).le,div_mul_cancel₀ _ ht.1.ne']
  have f := g.2.2.2.2.1
  have r := ht.1
  have pp := ht.2.2.1
  have ra := radpos a
  unfold A
  rw [rel,eq,tick,jump0,k,con,← mul_div_cancel_left₀ (inc (R (normal a b)) t) ra.ne',f,g.2.1,ratio0]
  field_simp;ring

lemma colData (h : Far a b) :
    let A := normal a b
    SideData (eps a b) (scale0 a b) (k a b) (tick a b) (ls0 a b) (ms a b)
      (Y A) (S A) (fun t => ratio0 a b t*ny a b t) (fun t => ratio0 a b t*wy a b t)
      (ratio0 a b) (fun t => -wx a b t) (fun t => -nx a b t) b := by
  intro A
  refine ⟨h.eps0,h.sSmall,h.kSmall,h.ratioB,h.ratioB.mul h.nyB,h.ratioB.mul h.wyC,
    h.wxC.neg,h.actual.hy,h.sLim.1,h.sLim.2,?_⟩
  filter_upwards [h.precise,h.valid,h.positive] with t g ht hz
  refine ⟨hz.2.1,hz.2.2.1,rfl,g.2.1,g.2.2.2.1,?_,coeffIdentity _ _ _ _ ht.2.1 (Sp _ _).1⟩
  have eq : c b = q a b t^2 * S A t := by
    rw [q,sq_sqrt (div_pos (cpos b) ht.2.1).le,div_mul_cancel₀ _ ht.2.1.ne']
  have f := g.2.2.2.2.2.1
  have r := ht.2.1
  have pp := ht.2.2.1
  have qq := ht.2.2.2.1
  have ra := radpos b
  unfold A
  rw [rel,eq,tick,jump0,k,← mul_div_cancel_left₀ (inc (S (normal a b)) t) ra.ne',f,g.2.2.1,ratio0]
  field_simp;ring
end Far

end Restart
