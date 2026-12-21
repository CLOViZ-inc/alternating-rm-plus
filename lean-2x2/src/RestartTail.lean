import RestartGrowth
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (boundedRatio Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

structure Far (a b : ℝ) : Prop where
  op : OpenPair a b
  en : N (normal a b) a b
structure Tail (a b : ℝ) : Prop extends Far a b where
  hx : Tendsto (X (normal a b)) atTop (𝓝 a)
  hy : Tendsto (Y (normal a b)) atTop (𝓝 b)

lemma slowStep {f : SeqR} (hf : Tendsto f atTop atTop) (hm : Monotone f)
    (h : ∀ n, inc f n ≤ 16) : Tendsto (fun t => f t / f (t+1)) atTop (𝓝 1) := by
  have hr := hf.comp (tendsto_add_atTop_nat 1)
  have g := boundedRatio (u:=inc f) (B:=16) (fun t => by
    rw [abs_of_nonneg (show 0 ≤ inc f t from sub_nonneg.mpr (hm (Nat.le_succ t)))];exact h t) hr
  have l := g.const_sub 1
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with t ht
  change 1-(f (t+1)-f t)/f (t+1) = _
  rw [sub_div,div_self (show 0 < f (t+1) from ht).ne',sub_sub_cancel]

namespace Far
variable {a b : ℝ}
lemma hr (h : Far a b) : Tendsto (R (normal a b)) atTop atTop := (growth h.op h.en).1
lemma hs (h : Far a b) : Tendsto (S (normal a b)) atTop atTop := (growth h.op h.en).2.1
lemma hl (h : Far a b) : Tendsto (L a b) atTop atTop := (growth h.op h.en).2.2
lemma p0 (h : Far a b) : Tendsto (p a b) atTop (𝓝 0) := by
  simpa [p,div_eq_mul_inv] using (h.hr.inv_tendsto_atTop.const_mul (c a)).sqrt
lemma q0 (h : Far a b) : Tendsto (q a b) atTop (𝓝 0) := by
  simpa [q,div_eq_mul_inv] using (h.hs.inv_tendsto_atTop.const_mul (c b)).sqrt
lemma k0 (h : Far a b) : Tendsto (k a b) atTop (𝓝 0) := by
  simpa [k] using h.p0.mul h.q0
lemma slow (h : Far a b) :
    Tendsto (fun t => R (normal a b) t/R (normal a b) (t+1)) atTop (𝓝 1) ∧
    Tendsto (fun t => S (normal a b) t/S (normal a b) (t+1)) atTop (𝓝 1) := by
  have hg (n : ℕ) : inc (total (normal a b)) n ≤ 16 :=
    (compareInc _ _ h.op n).1.trans (by linarith only [stepCap _ _ h.op n])
  unfold inc total at hg
  exact ⟨slowStep h.hr (monoR _) (fun n => by unfold inc;linarith only [hg n,(Sp (normal a b) n).1]),
    slowStep h.hs (monoS _) (fun n => by unfold inc;linarith only [hg n,(Rp (normal a b) n).1])⟩
lemma valid (h : Far a b) : ∀ᶠ t in atTop, 0 < R (normal a b) t ∧ 0 < S (normal a b) t ∧
    0 < p a b t ∧ 0 < q a b t ∧ 0 < radius2 a b t ∧
    p a b t * u a b t = U a b t ∧ q a b t * v a b t = V a b t := by
  obtain ⟨_,_,e⟩ := coords h.op h.en
  filter_upwards [h.hr.eventually (eventually_gt_atTop 0),h.hs.eventually (eventually_gt_atTop 0),
    e] with n r s j
  exact ⟨r,s,j.1,j.2.1,j.2.2.2,mul_div_cancel₀ _ j.1.ne',mul_div_cancel₀ _ j.2.1.ne'⟩
end Far
namespace Tail
variable {a b : ℝ}
theorem split (h : Tail a b) :
    Tendsto (fun n => R (normal a b) n / L a b n) atTop (𝓝 (1/(2*radial a))) ∧
    Tendsto (fun n => S (normal a b) n / L a b n) atTop (𝓝 (1/(2*radial b))) := by
  let A := normal a b
  let f (t : ℕ) := radial a * R A t
  let g (t : ℕ) := radial b * S A t
  have hp := radpos a
  have hq := radpos b
  have lr := (facLim _ _ h.hx h.slow.1).div_const (radial a)
  have ls := (facLim _ _ h.hy h.slow.2).div_const (radial b)
  rw [mul_div_cancel_right₀ _ hp.ne'] at lr
  rw [mul_div_cancel_right₀ _ hq.ne'] at ls
  have z : Tendsto (fun n => f n / L a b n) atTop (𝓝 (2/(2+2))) := by
    refine splitLimit f g (value A) 2 2 (by norm_num) (by norm_num) _ _ lr ls
      (fun _ _ e => mul_le_mul_of_nonneg_left (monoR _ e) hp.le)
      (fun _ _ e => mul_le_mul_of_nonneg_left (monoS _ e) hq.le)
      h.hl (valueZero h.hx h.hy) (Eventually.of_forall (strictL h.op)) ?_
    filter_upwards [eventuallyIn h.hx h.op.1 h.op.2.1,eventuallyIn h.hy h.op.2.2.1 h.op.2.2.2.1,
      (tendsto_add_atTop_nat 1).eventually h.valid] with n ix iy pq
    have a1 : dx A n = fac (R A) (X A) n * inc (R A) n :=
      coefficient _ _ _ (seedposP A n) (seedposP A (n+1)) (p_step A n) pq.1 ix.1 ix.2
    have b1 : dy A n = fac (S A) (Y A) n * inc (S A) n :=
      coefficient _ _ _ (seedposQ A n) (seedposQ A (n+1)) (q_step A n) pq.2.1 iy.1 iy.2
    rw [inc,exchange,a1,b1]
    simp only [inc,f,g,A]
    field_simp;ring
  have w : Tendsto (fun n => g n / L a b n) atTop (𝓝 (1-2/(2+2))) := by
    apply (z.const_sub 1).congr'
    filter_upwards [h.hl.eventually (eventually_gt_atTop 0)] with t ht
    rw [eq_div_iff ht.ne',sub_mul,one_mul,div_mul_cancel₀ _ ht.ne',L]
    unfold f g A;ring
  constructor
  · have l := z.div_const (radial a)
    rw [show 2/(2+2)/radial a = 1/(2*radial a) by field_simp;ring] at l
    apply l.congr
    intro n
    dsimp only [f,A]
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  · have l := w.div_const (radial b)
    rw [show (1-2/(2+2))/radial b = 1/(2*radial b) by field_simp;ring] at l
    apply l.congr
    intro n
    dsimp only [g,A]
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
end Tail



lemma quadLimit {f g h x y : SeqR} {d : ℝ} (hf : Tendsto f atTop (𝓝 d))
    (hg : Tendsto g atTop (𝓝 d)) (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < x t ^ 2 + y t ^ 2) :
    Tendsto (fun t => (f t * x t^2 + g t * y t^2 + h t*x t*y t)/(x t^2 + y t^2)) atTop (𝓝 d) := by
  have lim := (((hf.sub_const d).abs).add (hg.sub_const d).abs).add hh.abs
  simp only [sub_self,abs_zero,zero_add] at lim
  have l := lim.const_sub d
  have r := lim.const_add d
  rw [sub_zero] at l
  rw [add_zero] at r
  have e : ∀ᶠ t in atTop, |(f t * x t^2 + g t * y t^2 + h t*x t*y t) /
      (x t^2 + y t^2) - d| ≤ |f t-d| + |g t-d| + |h t| := by
    filter_upwards [hp] with t ht
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    have xy : |x t * y t| ≤ x t^2+y t^2 := by
      rw [abs_le];constructor <;> nlinarith [sq_nonneg (x t+y t),sq_nonneg (x t-y t)]
    rw [show f t*x t^2+g t*y t^2+h t*x t*y t - (x t^2+y t^2)*d =
      (f t-d)*x t^2+(g t-d)*y t^2+h t*(x t*y t) by ring,add_mul,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg (x t))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg (y t))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _)
    · rw [abs_mul];exact mul_le_mul_of_nonneg_left xy (abs_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
  · filter_upwards [e] with t ht;linarith only [(abs_le.mp ht).1]
  · filter_upwards [e] with t ht;linarith only [(abs_le.mp ht).2]

lemma smallFactor {x y : SeqR} (hx : Tendsto x atTop (𝓝 0))
    (hy : ∀ t, |y t| ≤ 1) : Tendsto (fun t => x t * y t) atTop (𝓝 0) := by
  have e := hx.abs
  rw [abs_zero] at e
  have l := e.neg
  rw [neg_zero] at l
  have b (t : ℕ) := abs_le.mp (show |x t * y t| ≤ |x t| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hy t))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (Eventually.of_forall fun t => (b t).1) (Eventually.of_forall fun t => (b t).2)

def cubicX (a b : ℝ) (t : ℕ) :=
  bx (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
def cubicY (a b : ℝ) (t : ℕ) :=
  byc (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
namespace Far
variable {a b : ℝ}
lemma ub (h : Far a b) (t : ℕ) : |U a b t| ≤ 1 := by
  have x : 0 ≤ X (normal a b) t ∧ X (normal a b) t ≤ 1 := in01 (stateX _ _)
  rw [U,abs_le];constructor <;> linarith [h.op.1,h.op.2.1]
lemma vb (h : Far a b) (t : ℕ) : |V a b t| ≤ 1 := by
  have y : 0 ≤ Y (normal a b) t ∧ Y (normal a b) t ≤ 1 := in01 (stateY _ _)
  rw [V,abs_le];constructor <;> linarith [h.op.2.2.1,h.op.2.2.2.1]
lemma uvb (h : Far a b) (t : ℕ) : |U a b t * V a b t| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (h.ub _) (abs_nonneg _) (h.vb _)
lemma ku0 (h : Far a b) : Tendsto (fun t => k a b t * u a b t) atTop (𝓝 0) := by
  have l := smallFactor h.q0 h.ub
  apply l.congr'
  filter_upwards [h.valid] with t ht
  rw [k,mul_comm (p a b t),mul_assoc,ht.2.2.2.2.2.1]
lemma kv0 (h : Far a b) : Tendsto (fun t => k a b t * v a b t) atTop (𝓝 0) := by
  have l := smallFactor h.p0 h.vb
  apply l.congr'
  filter_upwards [h.valid] with t ht
  rw [k,mul_assoc,ht.2.2.2.2.2.2]
lemma vanishCubic (h : Far a b) :
    Tendsto (cubicX a b) atTop (𝓝 0) ∧ Tendsto (cubicY a b) atTop (𝓝 0) := by
  have a' := h.k0
  have b' := h.p0.const_mul (mu a)
  have c' := h.q0.const_mul (mu b)
  have den := (tendsto_const_nhds (x:=(3:ℝ))).sub (a'.pow 2)
  have nn : (3:ℝ)-0^2 ≠ 0 := by norm_num
  have hA := (((a'.mul b').div_const 2).add (c'.div_const 2)).div den nn
  have hG := ((((a'.neg.mul c').add (b'.div_const 2)).add ((a'.mul c').div_const 2)).neg).div den nn
  have hE := (((b'.div_const 2).add ((a'.const_mul 3).mul hA)).add (hG.const_mul 3)).div_const 2
  have hF := (((hA.const_mul 3).add ((a'.const_mul 3).mul hG)).sub (c'.div_const 2)).div_const 2
  have f := (hA.mul h.ku0).add (hE.mul h.kv0)
  have g := (hF.mul h.ku0).add (hG.mul h.kv0)
  simp only [mul_zero,add_zero] at f g
  constructor
  · apply f.congr;intro t; simp only [Pi.div_apply,cubicX,bx,polyA,polyE,polyG];ring
  · apply g.congr;intro t; simp only [Pi.div_apply,cubicY,byc,polyA,polyF,polyG];ring
end Far
namespace Tail
variable {a b : ℝ}
lemma smallCubic (h : Tail a b) :
    Tendsto (jx a b) atTop (𝓝 (1/2)) ∧ Tendsto (jy a b) atTop (𝓝 (1/2)) := by
  have f := (hcoeffLimit h.hx).add h.vanishCubic.1
  have g := (hcoeffLimit h.hy).add h.vanishCubic.2
  rw [add_zero] at f g
  exact ⟨f,g⟩
lemma relativeJ (h : Tail a b) : Tendsto (fun t => J a b t/radius2 a b t) atTop (𝓝 (1/2)) := by
  have he := h.k0.div_const 2
  rw [zero_div] at he
  apply (quadLimit (x:=u a b) (y:=v a b) h.smallCubic.1 h.smallCubic.2 he
    (h.valid.mono fun _ t => t.2.2.2.2.1)).congr'
  filter_upwards [h.valid] with t ht
  rw [jExact h.op t ht.1 ht.2.1,radius2]
  ring
end Tail


namespace Far
variable {a b : ℝ}
theorem angleSmall (h : Far a b) : Tendsto (angle a b) atTop (𝓝 0) := by
  let f (t : ℕ) := -bb a b t * (U a b t * V a b t) / 4
  let g (t : ℕ) := aa a b t * (U a b t * V a b t) / 4
  let m (t : ℕ) := 3/2*(mu a*mu b) * (k a b t * u a b t)^2
  have l : Tendsto f atTop (𝓝 0) := by
    have e : Tendsto (fun t => -bb a b t) atTop (𝓝 0) := by
      simpa using ((h.q0.pow 2).const_mul (amp b)).neg
    simpa only [zero_div] using (smallFactor e h.uvb).div_const 4
  have r : Tendsto g atTop (𝓝 0) := by
    have e : Tendsto (aa a b) atTop (𝓝 0) := by
      simpa using ((h.p0.pow 2).const_mul (amp a))
    simpa only [zero_div] using (smallFactor e h.uvb).div_const 4
  have z : Tendsto m atTop (𝓝 0) := by
    simpa using (h.ku0.pow 2).const_mul (3/2*(mu a*mu b))
  have lim := (quadLimit (x:=u a b) (y:=v a b) l r (tendsto_const_nhds (x:=(0:ℝ)))
    (h.valid.mono fun _ t => t.2.2.2.2.1)).add z
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [h.valid] with t ht
  have hd := ht.2.2.2.2.1
  change 0 < u a b t^2 + v a b t^2 at hd
  dsimp only [m,g,f,angle,radius2,angularPoly,aa,bb,cc]
  rw [← ht.2.2.2.2.2.1,← ht.2.2.2.2.2.2,k]
  field_simp;ring
end Far


def linCoef (a : ℝ) (x R : SeqR) (t : ℕ) :=
  radial a * AltRM.f (x t) / c a * (R t/R (t+1) / (1+R t/R (t+1)))
def shiftCoef (a : ℝ) (x R : SeqR) (t : ℕ) :=
  AltRM.f (x t)*radial (x (t+1))/c a * (R t/R (t+1))
lemma coefRate {a : ℝ} {x R : SeqR} (hx : Tendsto x atTop (𝓝 a))
    (hr : Tendsto (fun t => R t/R (t+1)) atTop (𝓝 1)) :
    Tendsto (linCoef a x R) atTop (𝓝 (1/2)) ∧ Tendsto (shiftCoef a x R) atTop (𝓝 1) := by
  have l := (((flim hx).const_mul (radial a)).div_const (c a)).mul
    (hr.div (hr.const_add 1) (by norm_num))
  have r := ((((flim hx).mul (radLim (hx.comp (tendsto_add_atTop_nat 1)))).div_const (c a))).mul hr
  rw [← cRad,div_self (cpos a).ne',one_mul,one_add_one_eq_two] at l
  rw [mul_comm (AltRM.f a),← cRad,div_self (cpos a).ne',one_mul] at r
  exact ⟨l,r⟩

lemma rateExact {a : ℝ} {x R : SeqR} (t : ℕ) (w : ℝ) (hr : 0 < R t) (ht : 0 < R (t+1))
    (hg : (R (t+1)+R t)*inc R t = AltRM.f (x t)*w^2)
    (hj : inc x t = jumpCoef x R t*w) :
    radial a*inc R t = linCoef a x R t * sc R a t^2 * w^2 ∧
    inc x t = shiftCoef a x R t * sc R a t^2 * w := by
  have lt := (div_pos (cpos a) hr).le
  have cp := cpos a
  rw [sc,sq_sqrt lt]
  constructor
  · rw [linCoef,one_add_div ht.ne']
    field_simp
    linear_combination (radial a*c a*R t) * hg
  · rw [hj,jumpCoef,shiftCoef]
    field_simp;ring

namespace Tail
variable {a b : ℝ}
lemma rates (h : Tail a b) :
    let A := normal a b
    let f := linCoef a (X A) (R A)
    let g := linCoef b (Y A) (S A)
    let m := shiftCoef a (X A) (R A)
    ∀ᶠ t in atTop, inc (L a b) t = k a b t^2 *
      (g t*(u a b t + k a b t*m t*v a b t)^2 + f t*v a b t^2) := by
  intro A f g m
  filter_upwards [h.valid,(tendsto_add_atTop_nat 1).eventually h.valid,
    stops h.op h.en h.hx h.hy] with t ht hu hs
  have er := stepExact _ _ _ (seedposP A t) (seedposP A (t+1)) hu.1 hs.1
  have es := stepExact _ _ _ (seedposQ A t) (seedposQ A (t+1)) hu.2.1 hs.2
  have l := rateExact (a:=a) (x:=X A) (R:=R A) t (V a b t) ht.1 hu.1 er.1 er.2
  have r := rateExact (a:=b) (x:=Y A) (R:=S A) t (-U a b (t+1)) ht.2.1 hu.2.1 es.1 es.2
  have e : U a b (t+1) = U a b t + m t*p a b t^2*V a b t := by
    have hx : X A (t+1)-X A t = m t*p a b t^2*V a b t := l.2
    unfold U;unfold A at hx;linarith
  have eq : inc (L a b) t = f t*p a b t^2*V a b t^2 + g t*q a b t^2*(-U a b (t+1))^2 := by
    have eq := congrArg₂ (·+·) l.1 r.1
    apply Eq.trans _ eq
    unfold inc L A;ring
  rw [eq,e,← ht.2.2.2.2.2.1,← ht.2.2.2.2.2.2,k]
  ring
lemma relativeL (h : Tail a b) : Tendsto
    (fun t => inc (L a b) t/(k a b t^2 * radius2 a b t)) atTop (𝓝 (1/2)) := by
  obtain ⟨f,m⟩ := coefRate h.hx h.slow.1
  have g := (coefRate h.hy h.slow.2).1
  have w := h.k0.mul m
  have l := f.add (g.mul (w.pow 2))
  have r := (g.mul w).const_mul 2
  norm_num at l r
  have lim := quadLimit (x:=u a b) (y:=v a b) g l r (h.valid.mono fun _ e => e.2.2.2.2.1)
  apply lim.congr'
  filter_upwards [h.valid,h.rates] with t ht he
  have kp : 0 < k a b t := mul_pos ht.2.2.1 ht.2.2.2.1
  rw [he,mul_div_mul_left _ _ (pow_ne_zero 2 kp.ne'),radius2]
  ring

lemma jpos (h : Tail a b) : ∀ᶠ n in atTop, 0 < J a b n := by
  filter_upwards [(tendsto_order.1 h.relativeJ).1 0 (by norm_num),h.valid] with n hn v
  simpa only [zero_mul] using (lt_div_iff₀ v.2.2.2.2.1).mp hn

theorem stepRatio (h : Tail a b) :
    Tendsto (fun t => inc (L a b) t / (k a b t ^ 2 * J a b t)) atTop (𝓝 1) := by
  have l := h.relativeL.div h.relativeJ (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/2 ≠ 0)] at l
  apply l.congr'
  filter_upwards [h.valid,h.jpos] with t ht hj
  have hp := ht.2.2.2.2.1
  have kp : 0 < k a b t := mul_pos ht.2.2.1 ht.2.2.2.1
  simp only [Pi.div_apply];field_simp;ring
end Tail

def limitCorr (a b : ℝ) :=
  log (c a) + log (c b) - (1+alpha a)*log (1/(2*radial a)) -
    (1+alpha b)*log (1/(2*radial b))

lemma corrIdentity (a b : ℝ) (t : ℕ) (hr : 0 < R (normal a b) t)
    (hs : 0 < S (normal a b) t) (hl : 0 < L a b t) (hd : 0 < inc (L a b) t)
    (hj : 0 < J a b t) :
    corr a b t = log (inc (L a b) t/(k a b t^2*J a b t)) +
    (log (c a) + log (c b)) - (1+alpha a)*log (R (normal a b) t/L a b t) -
    (1+alpha b)*log (S (normal a b) t/L a b t) + angle a b t := by
  have x := div_pos (cpos a) hr
  have y := div_pos (cpos b) hs
  have z := mul_pos x y
  rw [corr,logFlux,flux,Z,power_eq,log_mul hd.ne' (rpow_pos_of_pos hl _).ne',
    log_rpow hl,k,mul_pow,p,q,sq_sqrt x.le,sq_sqrt y.le,
    log_div hd.ne' (mul_pos z hj).ne',log_mul z.ne' hj.ne',
    log_mul x.ne' y.ne',log_div (cpos a).ne' hr.ne',log_div (cpos b).ne' hs.ne',
    log_div hr.ne' hl.ne',log_div hs.ne' hl.ne']
  ring
namespace Tail
variable {a b : ℝ}
theorem corrLimit (h : Tail a b) : Tendsto (corr a b) atTop (𝓝 (limitCorr a b)) := by
  have r := h.split.1.log (div_pos one_pos (mul_pos (by norm_num) (radpos _))).ne'
  have s := h.split.2.log (div_pos one_pos (mul_pos (by norm_num) (radpos _))).ne'
  have g := (h.stepRatio.log one_ne_zero).add_const (log (c a)+log (c b))
  have e := ((g.sub (r.const_mul (1+alpha a))).sub (s.const_mul (1+alpha b))).add h.angleSmall
  rw [log_one,zero_add,add_zero] at e
  apply e.congr'
  filter_upwards [h.valid,h.jpos,h.hl.eventually (eventually_gt_atTop 0)] with t ht hj hl
  exact (corrIdentity _ _ _ ht.1 ht.2.1 hl (sub_pos.mpr (strictL h.op t)) hj).symm
end Tail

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
  have u1 : m*u a b n^2 ≤ 2*loss a (seedP (normal a b) n) := by
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
    rw [lowerScalar a _ _ _ hr hu]
    exact (lossBounds _ _ ⟨h.op.1,h.op.2.1⟩ (seedposP _ _)).1
  have v1 : m*v a b n^2 ≤ 2*loss b (seedQ (normal a b) n) := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    rw [lowerScalar b _ _ _ hs hv]
    exact (lossBounds _ _ ⟨h.op.2.2.1,h.op.2.2.2.1⟩ (seedposQ _ _)).1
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
def SignedError (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |inc (Z a b) t| ≤ C * scaleError a b t

namespace Far
variable {a b : ℝ}
theorem limitZ (h : Far a b) (g : SignedError a b) :
    ∃ z : ℝ, Tendsto (Z a b) atTop (𝓝 z) := by
  obtain ⟨C,hc,he⟩ := g
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((h.hl.eventually (eventually_ge_atTop 1)).and he)
  let l := L a b
  have hh (n : ℕ) := hm (n+m) (Nat.le_add_left _ _)
  have hp (n : ℕ) : 0 < l (n+m) := zero_lt_one.trans_le (hh n).1
  have e := Bridge.positive_from_drift (fun n => Z a b (n+m)) (fun _ => 0)
    (fun n => small l (n+m)) (fun n => logStep l (n+m)) C hc
    (fun n => Real.rpow_pos_of_pos (hp n) _)
    ((tendsto_add_atTop_iff_nat m).mpr (smallLimit h.hl)) tendsto_const_nhds
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m]; exact logStepEq (hp n) ((hp n).trans (strictL h.op _)))
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m]; exact smallRatio h.op _ (hh n).1)
    (fun n => by
      dsimp only;rw [Nat.add_right_comm n 1 m,sub_zero,sub_zero,mul_assoc]
      exact (hh n).2)
  obtain ⟨K,hK,hl⟩ := e
  refine ⟨log K,(tendsto_add_atTop_iff_nat m).mp ?_⟩
  simpa only [log_exp] using hl.log hK.ne'

theorem tailOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) : Tail a b :=
  h.lastOfBound (((tendsto_order.1 e).2 (z+1) (by linarith)).mono fun _ g => g.le)
theorem fluxOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) :
    Tendsto (flux (L a b) (power a b)) atTop (𝓝 (exp (limitCorr a b + z))) := by
  apply ((h.tailOfZ e).corrLimit.add e).rexp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [corr,sub_add_cancel,logFlux,exp_log (fluxPositive h.op _ n hn)]

theorem productOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) :
    Tendsto (fun t => J a b t * R (normal a b) t ^ alpha a * S (normal a b) t ^ alpha b)
      atTop (𝓝 (exp z)) := by
  have lim := (e.add h.angleSmall).rexp
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [h.valid,h.jpositive] with t ht hj
  simp only [Z,sub_add_cancel,exp_add,exp_log hj,Real.rpow_def_of_pos ht.1,
    Real.rpow_def_of_pos ht.2.1,mul_comm (alpha a),mul_comm (alpha b)]

theorem driftOfSigned (h : Far a b) (g : SignedError a b) :
    Drift (L a b) (power a b) := by
  obtain ⟨z,e⟩ := h.limitZ g
  exact ⟨_,exp_pos _,h.fluxOfZ e⟩
end Far

end Restart
