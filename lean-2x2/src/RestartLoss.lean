import RestartBarrier
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

abbrev SeqR := ℕ → ℝ
def O (r : SeqR) (d : ℕ) (f : SeqR) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |f n| ≤ C*|r n|^d

namespace O
variable {r f g a b : SeqR} {d i j : ℕ}
theorem congr (h : O r d f) (e : ∀ᶠ n in atTop, f n = g n) : O r d g := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,e] with n hn he
  exact he ▸ hn
theorem ringEq (h : O r d f) (e : ∀ n, f n = g n) : O r d g := h.congr (Eventually.of_forall e)
theorem add (h : O r d f) (k : O r d g) : O r d (fun n => f n + g n) := by
  obtain ⟨A,ha,u⟩ := h
  obtain ⟨B,hb,v⟩ := k
  refine ⟨A+B,add_pos ha hb,?_⟩
  filter_upwards [u,v] with n hn kn
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hn kn)
theorem neg (h : O r d f) : O r d (fun n => -f n) := by simpa [O] using h
theorem sub (h : O r d f) (k : O r d g) : O r d (fun n => f n - g n) :=
  (h.add k.neg).ringEq fun _ => (sub_eq_add_neg _ _).symm
theorem mul (h : O r i f) (k : O r j g) : O r (i+j) (fun n => f n * g n) := by
  obtain ⟨A,ha,u⟩ := h
  obtain ⟨B,hb,v⟩ := k
  refine ⟨A*B,mul_pos ha hb,?_⟩
  filter_upwards [u,v] with n hn kn
  rw [abs_mul,pow_add]
  exact (mul_le_mul hn kn (abs_nonneg _) (by positivity)).trans_eq (by ring)
theorem sq (h : O r i f) : O r (i+i) (fun n => f n ^ 2) :=
  (h.mul h).ringEq fun n => (pow_two (f n)).symm
theorem bd {L : ℝ} (h : Tendsto f atTop (𝓝 L)) : O r 0 f := by
  refine ⟨|L|+1,by positivity,?_⟩
  filter_upwards [(tendsto_order.1 h.abs).2 (|L|+1) (by linarith)] with n hn
  simpa using hn.le
theorem cn (a : ℝ) : O r 0 (fun _ => a) := bd tendsto_const_nhds
theorem zero (r : SeqR) (d : ℕ) : O r d (fun _ => 0) :=
  ⟨1,one_pos,Eventually.of_forall fun n => by rw [abs_zero];positivity⟩
theorem scale (h : O r d f) (k : ℝ) : O r d (fun n => k*f n) :=
  by simpa using (cn k).mul h
theorem times (h : O r d f) (k : O r 0 g) : O r d (fun n => f n*g n) := h.mul k
theorem div (h : O r d f) {u : ℝ} (k : Tendsto g atTop (𝓝 u)) (hu : u ≠ 0) :
    O r d (fun n => f n/g n) :=
  (h.times (bd (k.inv₀ hu))).ringEq fun _ => (div_eq_mul_inv _ _).symm
theorem weaken (h : O r i f) (hr : Tendsto r atTop (𝓝 0)) (hj : j ≤ i) : O r j f := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,(tendsto_order.1 hr.abs).2 1 (by norm_num)] with n hn he
  exact hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg _) he.le hj) hc.le)
theorem bounded (h : O r i f) (hr : Tendsto r atTop (𝓝 0)) : O r 0 f :=
  h.weaken hr (Nat.zero_le _)
theorem diffMul (h : O r i (fun n => f n-g n)) (k : O r j (fun n => a n-b n))
    (ha : O r j a) (hg : O r i g) :
    O r (i+j) (fun n => f n*a n - g n*b n) :=
  ((h.mul ha).add (hg.mul k)).ringEq fun t => by ring

theorem mixed {e : ℕ} (h : O r (i+e) (fun n => f n-g n))
    (k : O r (j+e) (fun n => a n-b n)) (ha : O r j a) (hg : O r i g) :
    O r (i+j+e) (fun n => f n*a n - g n*b n) := by
  have t := h.mul ha
  have u := hg.mul k
  rw [show i+e+j=i+j+e by omega] at t
  rw [← Nat.add_assoc] at u
  exact (t.add u).ringEq fun _ => by ring
end O

structure Near (r : SeqR) (i : ℕ) (f g : SeqR) : Prop where
  a : O r i f
  b : O r i g
  e : O r (i+1) (fun n => f n - g n)
namespace Near
variable {r f g a b : SeqR} {i j : ℕ}
theorem mul (h : Near r i f g) (k : Near r j a b) :
    Near r (i+j) (fun n => f n*a n) (fun n => g n*b n) :=
  ⟨h.a.mul k.a,h.b.mul k.b,O.mixed (e:=1) h.e k.e k.a h.b⟩
theorem add (h : Near r i f g) (k : Near r i a b) :
    Near r i (fun n => f n+a n) (fun n => g n+b n) :=
  ⟨h.a.add k.a,h.b.add k.b,(h.e.add k.e).ringEq fun _ => by ring⟩
theorem sub (h : Near r i f g) (k : Near r i a b) :
    Near r i (fun n => f n-a n) (fun n => g n-b n) :=
  ⟨h.a.sub k.a,h.b.sub k.b,(h.e.sub k.e).ringEq fun _ => by ring⟩
theorem scale (h : Near r i f g) (c : ℝ) :
    Near r i (fun n => c*f n) (fun n => c*g n) :=
  ⟨h.a.scale _,h.b.scale _,(h.e.scale c).ringEq fun _ => by ring⟩
theorem sq (h : Near r i f g) :
    Near r (i+i) (fun n => f n^2) (fun n => g n^2) :=
  ⟨h.a.sq,h.b.sq,(h.mul h).e.ringEq fun _ => by ring⟩
theorem const (r : SeqR) (v : ℝ) : Near r 0 (fun _ => v) (fun _ => v) :=
  ⟨O.cn _,O.cn _,(O.zero r _).ringEq fun _ => by ring⟩
theorem self (hf : O r i f) : Near r i f f :=
  ⟨hf,hf,(O.zero r _).ringEq fun _ => by ring⟩
theorem inv {v : ℝ} (h : Near r 0 f g)
    (hf : Tendsto f atTop (𝓝 v)) (hg : Tendsto g atTop (𝓝 v)) (hv : v ≠ 0) :
    Near r 0 (fun n => (f n)⁻¹) (fun n => (g n)⁻¹) := by
  refine ⟨O.bd (hf.inv₀ hv),O.bd (hg.inv₀ hv),?_⟩
  apply (((h.e.neg).div hf hv).div hg hv).congr
  filter_upwards [hf.eventually_ne hv,hg.eventually_ne hv] with n h' k'
  field_simp
end Near


def nxt (f : SeqR) (t : ℕ) := f (t+1)
def dev (x : SeqR) (a : ℝ) (t : ℕ) := x t-a
def sc (R : SeqR) (a : ℝ) (t : ℕ) := √(c a/R t)
def growthCoef (x R : SeqR) (t : ℕ) := AltRM.f (x t)/(R (t+1)+R t)
def jumpCoef (x R : SeqR) (t : ℕ) := AltRM.f (x t)*radial (x (t+1))/R (t+1)

structure Move (a : ℝ) (x R w : SeqR) (D : ℝ) : Prop where
  pos : 0 < D
  lr : Tendsto R atTop (𝓝 D)
  lx : Tendsto x atTop (𝓝 a)
  grow : ∀ᶠ t in atTop, inc R t = growthCoef x R t * w t^2
  jump : ∀ᶠ t in atTop, inc x t = jumpCoef x R t * w t
  orth : ∀ᶠ t in atTop, (R (t+1)+R t)*inc R t = AltRM.f (x t)*w t^2

lemma stepExact (p q : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : 0 < len q)
    (he : ∀ i, q i = p i + (index i-mix p true)*w) :
    (len q+len p)*(len q-len p) = AltRM.f (mix p true)*w^2 ∧
    mix q true - mix p true = AltRM.f (mix p true)*radial (mix q true)/len q*w := by
  have h1 := he true
  have h2 := he false
  simp only [index,Bool.false_eq_true,if_false,if_true] at h1 h2
  constructor
  · rw [← sq_sub_sq,lenSq,lenSq,h1,h2,AltRM.f]
    linear_combination (2*w)*(decomp p hp).1
  · have h : (mix q true-mix p true)*(q true+q false) = AltRM.f (mix p true)*w := by
      rw [sub_mul,mul_comm (mix q true),← (decomp q hq).1,h1,h2,AltRM.f]
      linear_combination (decomp p hp).1
    rw [div_mul_eq_mul_div,eq_div_iff hr.ne', radialEq q hq]
    linear_combination radial (mix q true)*h

lemma moveOfState {a D : ℝ} {x R w : SeqR} (seedP : ℕ → Vec)
    (h : ∀ t, R t = len (seedP t)) (g : ∀ t, x t = mix (seedP t) true)
    (hp : ∀ t i, 0 ≤ seedP t i) (he : ∀ᶠ t in atTop,
      ∀ i, seedP (t+1) i = seedP t i + (index i-x t)*w t)
    (hd : 0 < D) (hr : Tendsto R atTop (𝓝 D)) (hx : Tendsto x atTop (𝓝 a)) :
    Move a x R w D := by
  have hr' := (tendsto_order.1 hr).1 0 hd
  have e : ∀ᶠ t in atTop, (R (t+1)+R t)*inc R t = AltRM.f (x t)*w t^2 ∧
      inc x t = jumpCoef x R t * w t := by
    filter_upwards [he,(tendsto_add_atTop_nat 1).eventually hr'] with t ht h1
    simp only [inc,jumpCoef,h,g] at *
    exact stepExact _ _ _ (hp t) (hp (t+1)) h1 ht
  refine ⟨hd,hr,hx,?_,e.mono fun _ k => k.2,e.mono fun _ k => k.1⟩
  filter_upwards [e,hr',(tendsto_add_atTop_nat 1).eventually hr'] with t ht h1 h2
  rw [growthCoef,div_mul_eq_mul_div,eq_div_iff (add_pos h2 h1).ne',mul_comm]
  exact ht.1

lemma flim {a : ℝ} {x : SeqR} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => AltRM.f (x n)) atTop (𝓝 (AltRM.f a)) :=
  (h.pow 2).add ((tendsto_const_nhds.sub h).pow 2)
lemma nearRadial {a : ℝ} {r x : SeqR} (h : Tendsto x atTop (𝓝 a))
    (o : O r 1 (dev x a)) :
    Near r 0 (fun t => radial (x t)) (fun _ => radial a) ∧
    Near r 0 (fun t => AltRM.f (x t)) (fun _ => AltRM.f a) := by
  have l : O r 1 (fun t => AltRM.f (x t)-AltRM.f a) :=
    (o.times (O.bd (((h.add_const a).sub_const 1).const_mul 2))).ringEq fun t => by
      unfold dev AltRM.f;ring
  refine ⟨⟨O.bd (radLim h),O.cn _,?_⟩,O.bd (flim h),O.cn _,l⟩
  apply (l.div ((radLim h).add_const (radial a)) (add_pos (radpos _) (radpos _)).ne').ringEq
  intro n
  rw [div_eq_iff (add_pos (radpos _) (radpos _)).ne',mul_comm (radial (x n)-radial a),
    ← sq_sub_sq,radsq,radsq]

namespace Move
variable {a D : ℝ} {x R w r : SeqR}
lemma nextLimit (h : Move a x R w D) : Tendsto (nxt R) atTop (𝓝 D) :=
   h.lr.comp (tendsto_add_atTop_nat 1)
lemma xnext (h : Move a x R w D) : Tendsto (nxt x) atTop (𝓝 a) :=
   h.lx.comp (tendsto_add_atTop_nat 1)
lemma gLim (h : Move a x R w D) :
    Tendsto (growthCoef x R) atTop (𝓝 (AltRM.f a/(D+D))) :=
  (flim h.lx).div (h.nextLimit.add h.lr) (add_pos h.pos h.pos).ne'
lemma jLim (h : Move a x R w D) :
    Tendsto (jumpCoef x R) atTop (𝓝 (AltRM.f a*radial a/D)) :=
  ((flim h.lx).mul (radLim h.xnext)).div h.nextLimit h.pos.ne'
lemma growO (h : Move a x R w D) (ow : O r 1 w) : O r 2 (inc R) :=
  ((O.bd h.gLim).mul ow.sq).congr (h.grow.mono fun _ he => he.symm)
lemma nextO (h : Move a x R w D) (ox : O r 1 (dev x a)) (ow : O r 1 w) :
    O r 1 (dev (nxt x) a) := by
  apply (ox.add ((O.bd h.jLim).mul ow)).congr
  filter_upwards [h.jump] with t ht
  unfold dev nxt; unfold inc at ht;linarith
lemma nearR (h : Move a x R w D) (hz : Tendsto r atTop (𝓝 0)) (ow : O r 1 w) :
    Near r 0 (nxt R) R :=
  ⟨O.bd h.nextLimit,O.bd h.lr,(h.growO ow).weaken hz (by decide)⟩
lemma nearJump (h : Move a x R w D) (hz : Tendsto r atTop (𝓝 0))
    (ox : O r 1 (dev x a)) (ow : O r 1 w) :
    Near r 0 (jumpCoef x R) (fun t => sc R a t ^ 2) := by
  have z := ((nearRadial h.lx ox).2.mul (nearRadial h.xnext (h.nextO ox ow)).1).mul
    ((h.nearR hz ow).inv h.nextLimit h.lr h.pos.ne')
  have eq : ∀ᶠ t in atTop, AltRM.f a*radial a*(R t)⁻¹ = sc R a t ^ 2 := by
    filter_upwards [(tendsto_order.1 h.lr).1 _ h.pos] with n hn
    rw [sc,Real.sq_sqrt (div_pos (cpos a) hn).le,cRad,mul_comm (AltRM.f a),div_eq_mul_inv]
  exact ⟨O.bd h.jLim,z.b.congr eq,z.e.congr (eq.mono fun t ht => by
    simp only [jumpCoef,nxt,div_eq_mul_inv,ht])⟩

lemma scLim (h : Move a x R w D) : Tendsto (sc R a) atTop (𝓝 (√(c a/D))) :=
  (tendsto_const_nhds.div h.lr h.pos.ne').sqrt
lemma scNext (h : Move a x R w D) : Tendsto (nxt (sc R a)) atTop (𝓝 (√(c a/D))) :=
  h.scLim.comp (tendsto_add_atTop_nat _)
lemma nearSc (h : Move a x R w D) (hz : Tendsto r atTop (𝓝 0)) (ow : O r 1 w) :
    Near r 0 (nxt (sc R a)) (sc R a) := by
  have hc := sqrt_pos.mpr (div_pos (cpos a) h.pos)
  have x := ((h.nearR hz ow).inv h.nextLimit h.lr h.pos.ne').scale (c a)
  refine ⟨O.bd h.scNext,O.bd h.scLim,?_⟩
  apply (x.e.div (h.scNext.add h.scLim) (add_pos hc hc).ne').congr
  filter_upwards [(tendsto_order.1 h.lr).1 _ h.pos,(tendsto_order.1 h.nextLimit).1 _ h.pos] with t u v
  have p := div_pos (cpos a) u
  have q := div_pos (cpos a) v
  change (c a*(nxt R t)⁻¹-c a*(R t)⁻¹)/(√(c a/nxt R t)+√(c a/R t)) =
    √(c a/nxt R t)-√(c a/R t)
  rw [div_eq_iff (add_pos (sqrt_pos.mpr q) (sqrt_pos.mpr p)).ne',mul_comm (_-_),
    ← sq_sub_sq,sq_sqrt p.le,sq_sqrt q.le,div_eq_mul_inv,div_eq_mul_inv]
end Move


lemma Near.change {r f g f' g' : SeqR} {d : ℕ} (h : Near r d f g)
    (hu : ∀ᶠ t in atTop, f t = f' t) (hv : ∀ᶠ t in atTop, g t = g' t) : Near r d f' g' :=
  ⟨h.a.congr hu,h.b.congr hv,h.e.congr ((hu.and hv).mono fun _ e => by rw [e.1,e.2])⟩
lemma Near.neg {r f g : SeqR} {d : ℕ} (h : Near r d f g) :
    Near r d (fun t => -f t) (fun t => -g t) :=
  (h.scale (-1)).change (Eventually.of_forall fun _ => neg_one_mul _) (Eventually.of_forall fun _ => neg_one_mul _)

def slope (x a : ℝ) := 2*(x+a-1)/(radial x + radial a)
lemma slopeEq (x a : ℝ) : slope x a*(x-a) = radial x - radial a := by
  rw [slope,div_mul_eq_mul_div,div_eq_iff (add_pos (radpos x) (radpos a)).ne',
    mul_comm (radial x-radial a),← sq_sub_sq,radsq,radsq,AltRM.f,AltRM.f]
  ring

lemma slopeNear {x r : SeqR} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (ox : O r 1 (dev x a)) :
    Near r 0 (fun t => slope (x t) a) (fun _ => slope a a) := by
  have v : Near r 0 x (fun _ => a) := ⟨O.bd hx,O.cn _,ox⟩
  have s := (nearRadial hx ox).1.add (Near.const r (radial a))
  have z := s.inv ((radLim hx).add_const _) tendsto_const_nhds (add_pos (radpos _) (radpos _)).ne'
  exact ((((v.add (Near.const r a)).sub (Near.const r 1)).scale 2).mul z).change
    (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

lemma coeffEq (a R : ℝ) (hr : 0 < R) :
    AltRM.f a*(R+R)⁻¹*slope a a = mu a/2 * √(c a/R)^2 := by
  rw [sq_sqrt (div_pos (cpos a) hr).le,mu,cRad,slope]
  have hf := (fpos a).ne'
  have hd := (radpos a).ne'
  have h1 := (add_pos hr hr).ne'
  have h2 := (add_pos (radpos a) (radpos a)).ne'
  field_simp
  ring_nf
  simp only [show radial a ^ 2 = AltRM.f a from radsq a]
  ring

lemma lossExact (a x y R T w : ℝ) (ht : 0 < T)
    (hr : 0 < R) (hg : T-R=AltRM.f x/(T+R)*w^2)
    (hj : y-x=AltRM.f x*radial y/T*w) :
    radial a*(T-R)-w*(y-x)/2 =
    (T-R)^2*radial y/(2*T) - AltRM.f x/(T+R)*slope y a*(y-a)*w^2 := by
  have h := slopeEq y a
  have l : w*(y-x) = (T+R)*(T-R)*radial y/T := by
    rw [hj,hg];field_simp;ring
  rw [l, mul_assoc (AltRM.f x/(T+R)) (slope y a),h]
  have eq : (T-R)*radial y-(T+R)*(T-R)*radial y/T/2 -
      (T-R)^2*radial y/(2*T) = 0 := by field_simp;ring
  linear_combination (radial a-radial y)*hg + eq

namespace Move
variable {a D : ℝ} {x R w r : SeqR}

lemma lossO (h : Move a x R w D) (hz : Tendsto r atTop (𝓝 0))
    (ox : O r 1 (dev x a)) (ow : O r 1 w) :
    O r 4 (fun t => radial a * inc R t - w t*inc x t/2 +
      mu a/2*sc R a t^2*dev (nxt x) a t*w t^2) := by
  have hn := (h.nearR hz ow).add (Near.self (O.bd h.lr))
  have hd := hn.inv (h.nextLimit.add h.lr) (h.lr.add h.lr) (add_pos h.pos h.pos).ne'
  have e := ((nearRadial h.lx ox).2.mul hd).mul (slopeNear h.xnext (h.nextO ox ow))
  have eq : ∀ᶠ t in atTop, AltRM.f a*(R t+R t)⁻¹*slope a a = mu a/2*sc R a t^2 := by
    filter_upwards [(tendsto_order.1 h.lr).1 0 h.pos] with t ht using coeffEq a _ ht
  have b := ((e.e.mul (h.nextO ox ow)).mul ow.sq)
  have d := (((h.growO ow).sq.times (O.bd (radLim h.xnext))).div
    (h.nextLimit.const_mul 2) (mul_pos (by norm_num) h.pos).ne')
  apply (d.sub b).congr
  filter_upwards [eq,h.grow,h.jump,(tendsto_order.1 h.lr).1 0 h.pos,
    (tendsto_order.1 h.nextLimit).1 0 h.pos] with t et g j hr ht
  rw [et]
  unfold nxt at ht
  unfold inc dev nxt
  rw [lossExact _ _ _ _ _ _ ht hr g j,div_eq_mul_inv (AltRM.f (x t))]
  ring
end Move


def rad (a b : ℝ) (t : ℕ) := √(radius2 a b t)
def linX (a b : ℝ) (t : ℕ) := u a b t + k a b t * v a b t
def linY (a b : ℝ) (t : ℕ) := v a b t - k a b t * linX a b t
def rawX (a b : ℝ) (t : ℕ) := p a b t * linX a b t
def rawY (a b : ℝ) (t : ℕ) := q a b t * linY a b t

structure Box (a b d e : ℝ) : Prop where
  op : OpenPair a b
  en : N (normal a b) a b
  bd : Bounded (normal a b)
  row : Move a (X (normal a b)) (R (normal a b)) (V a b) d
  col : Move b (Y (normal a b)) (S (normal a b)) (fun t => -U a b (t+1)) e

lemma boxOfBound {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) : ∃ d e, Box a b d e := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  obtain ⟨rx,ry⟩ := nonzeroLimit hn hr hs
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  have h := stops ho hn hx hy
  exact ⟨r,s,ho,hn,hb,
    moveOfState (seedP _) (fun _ => rfl) (fun _ => rfl) (seedposP _) (h.mono fun _ k => k.1) rx hr hx,
    moveOfState (seedQ _) (fun _ => rfl) (fun _ => rfl) (seedposQ _) (h.mono fun _ k => k.2) ry hs hy⟩

lemma radSq (a b : ℝ) (t : ℕ) : rad a b t ^ 2 = radius2 a b t :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
lemma radO (a b : ℝ) : O (rad a b) 1 (u a b) ∧ O (rad a b) 1 (v a b) := by
  constructor <;> refine ⟨1,one_pos,Eventually.of_forall fun t => ?_⟩ <;>
    rw [one_mul,pow_one,← Real.sqrt_sq_eq_abs (rad a b t),radSq,
      ← Real.sqrt_sq_eq_abs] <;> apply Real.sqrt_le_sqrt
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

namespace Box
variable {a b d e : ℝ}
lemma hz (h : Box a b d e) : Tendsto (rad a b) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,hu,hv⟩ := boundedCoord h.op h.en h.bd
  have g := ((hu.pow 2).add (hv.pow 2)).sqrt
  norm_num at g; exact g
lemma pair (h : Box a b d e) : ∀ᶠ t in atTop, 0 < p a b t ∧ 0 < q a b t ∧
    U a b t = p a b t * u a b t ∧ V a b t = q a b t * v a b t := by
  obtain ⟨_,_,hc⟩ := coords h.op h.en
  filter_upwards [hc] with t ht
  exact ⟨ht.1,ht.2.1,(mul_div_cancel₀ _ ht.1.ne').symm,(mul_div_cancel₀ _ ht.2.1.ne').symm⟩
lemma ou (h : Box a b d e) : O (rad a b) 1 (U a b) :=
  ((O.bd h.row.scLim).mul (radO a b).1).congr (h.pair.mono fun _ e => e.2.2.1.symm)
lemma ov (h : Box a b d e) : O (rad a b) 1 (V a b) :=
  ((O.bd h.col.scLim).mul (radO a b).2).congr (h.pair.mono fun _ e => e.2.2.2.symm)
lemma ouNext (h : Box a b d e) : O (rad a b) 1 (nxt (U a b)) :=
  h.row.nextO h.ou h.ov
lemma nextRawX (h : Box a b d e) : Near (rad a b) 1 (nxt (U a b)) (rawX a b) := by
  apply ((Near.self h.ou).add ((h.row.nearJump h.hz h.ou h.ov).mul (Near.self h.ov))).change
  · filter_upwards [h.row.jump] with t ht
    simp only [U,nxt];unfold inc at ht;linarith
  · filter_upwards [h.pair] with t ht
    change U a b t + p a b t ^ 2 * V a b t = _
    rw [ht.2.2.1,ht.2.2.2,rawX,linX,k];ring
lemma nextRawY (h : Box a b d e) : Near (rad a b) 1 (nxt (V a b)) (rawY a b) := by
  apply ((Near.self h.ov).add ((h.col.nearJump h.hz h.ov h.ouNext.neg).mul h.nextRawX.neg)).change
  · filter_upwards [h.col.jump] with t ht
    simp only [V,nxt];unfold inc at ht;linarith
  · filter_upwards [h.pair] with t ht
    change V a b t + q a b t ^ 2 * -rawX a b t = _
    rw [ht.2.2.2,rawY,linY,rawX,k];ring
lemma nearP (h : Box a b d e) : Near (rad a b) 0 (nxt (p a b)) (p a b) :=
  h.row.nearSc h.hz h.ov
lemma nearQ (h : Box a b d e) : Near (rad a b) 0 (nxt (q a b)) (q a b) :=
  h.col.nearSc h.hz h.ouNext.neg
lemma nextU (h : Box a b d e) : Near (rad a b) 1 (nxt (u a b)) (linX a b) := by
  apply (h.nextRawX.mul (h.nearP.inv h.row.scNext h.row.scLim
    (sqrt_pos.mpr (div_pos (cpos _) h.row.pos)).ne')).change
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.pair] with t ht
    rw [rawX,mul_comm (p _ _ _),mul_inv_cancel_right₀ ht.1.ne']
lemma nextV (h : Box a b d e) : Near (rad a b) 1 (nxt (v a b)) (linY a b) := by
  apply (h.nextRawY.mul (h.nearQ.inv h.col.scNext h.col.scLim
    (sqrt_pos.mpr (div_pos (cpos _) h.col.pos)).ne')).change
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.pair] with t ht
    rw [rawY,mul_comm (q _ _ _),mul_inv_cancel_right₀ ht.2.1.ne']
end Box

end Restart
