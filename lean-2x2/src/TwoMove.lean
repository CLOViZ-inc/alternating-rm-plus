import TwoOrder
noncomputable section
namespace Two
open Orbit Filter Topology Real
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

lemma moveOfState {a D : ℝ} {x R w : SeqR} (P : ℕ → Vec)
    (h : ∀ t, R t = len (P t)) (g : ∀ t, x t = mix (P t) true)
    (hp : ∀ t i, 0 ≤ P t i) (he : ∀ᶠ t in atTop,
      ∀ i, P (t+1) i = P t i + (index i-x t)*w t)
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
end Two
