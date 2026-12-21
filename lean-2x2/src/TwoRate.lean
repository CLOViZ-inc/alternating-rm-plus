import TwoTheta
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM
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
  have er := stepExact _ _ _ (posP A t) (posP A (t+1)) hu.1 hs.1
  have es := stepExact _ _ _ (posQ A t) (posQ A (t+1)) hu.2.1 hs.2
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
end Two
#print axioms Two.Tail.stepRatio
