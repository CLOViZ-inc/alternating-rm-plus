import RestartFourth
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]


lemma nearHcoeff {e x : SeqR} {a : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 a)) (ho : O e 1 (dev x a)) :
    C0 e (fun t => hcoeff a (x t)) (con (1/2)) := by
  have g : C0 e x (con a) := ⟨O.bd hx,O.cn _,ho⟩
  have r := (nearRadial hx ho).1
  have v := (g.scale a).add (((Near.const e 1).sub g).scale (1-a))
  have den : C0 e
      (fun t => radial (x t)*(radial a*radial (x t)+(a*x t+(1-a)*(1-x t)))) (con (2*c a)) := by
    apply (r.mul ((r.scale (radial a)).add v)).dst
    intro t
    unfold con
    rw [cRad,← sq,radsq,AltRM.f];ring
  exact ((Near.const e (c a)).quot den he (mul_pos (by norm_num) (cpos _)).ne').dst
    fun _ => by unfold con; have h := cpos a;field_simp;ring

namespace Far
variable {a b : ℝ}

lemma bSmall (h : Far a b) : C0 (eps a b)
    (fun t => B a b t/rad a b t^2) (con 0) := by
  let z := con 1
  have f := Jet.block h.eps0 (Jet.same h.kSmall z) (Jet.cn _ z (mu a))
    (Jet.same (h.ratioB.scale (mu b)) z) (Jet.same h.nxB z) (Jet.same h.nyB z)
  apply (h.jumpSmall.zleft f.left).src
  filter_upwards [h.coordsOld,h.positive] with t ht g
  have r := g.1
  rw [B,ht.1,ht.2.1,ht.2.2.1,mul_comm (mu a),mul_left_comm (mu b),homB,jump0,scale0,con]
  field_simp;ring

lemma jRate (h : Far a b) : C0 (eps a b)
    (fun t => J a b t/rad a b t^2) (con (1/2)) := by
  have left := (nearHcoeff h.eps0 h.actual.hx h.devO.1).mul h.nxB.sq
  have right := (nearHcoeff h.eps0 h.actual.hy h.devO.2).mul h.nyB.sq
  have mix := ((h.kSmall.zleft h.nxB).zleft h.nyB).half
  apply (((left.add right).add mix).add h.bSmall).change
  · filter_upwards [h.coordsOld,h.positive,h.valid] with t ht g hv
    have r := g.1
    rw [radSq,jExact h.op t hv.1 hv.2.1,jx,jy,← radSq,B,polyRewrite,nx,ny]
    field_simp;ring
  · filter_upwards [h.normed] with t ht
    unfold con
    linarith only [ht]
lemma jRel (h : Far a b) : C0 (eps a b)
    (fun t => rel (J a b) t/tick a b t) (fun t => 2*(dH a b t+dB a b t)) := by
  apply (h.fourthJ.quot h.jRate h.eps0 (by norm_num)).change
  · filter_upwards [h.positive,h.jpositive] with t ht hj
    have r := ht.1
    have d := ht.2.2.2.2
    rw [rel];field_simp;ring
  · exact Eventually.of_forall fun _ => by ring
end Far

lemma logInterval {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    ((y-x)/x/d)/(1+(y-x)/x) ≤ (log y-log x)/d ∧
    (log y-log x)/d ≤ (y-x)/x/d := by
  have g := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have u := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at g
  rw [log_div hy.ne' hx.ne'] at u
  have c : 1+(y-x)/x = y/x := by field_simp
  have k : (y-x)/x/d/(y/x) = (1-x/y)/d := by field_simp;ring
  rw [c,k]
  exact ⟨div_le_div_of_nonneg_right (by linarith only [g]) hd.le,
    div_le_div_of_nonneg_right (by linarith only [u,c]) hd.le⟩

lemma squeezeC {e f g a u : SeqR} (hf : C0 e f a) (hg : C0 e g a)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ t in atTop, f t ≤ u t ∧ u t ≤ g t) :
    C0 e u a := by
  have o : O e 1 (fun t => u t-a t) := by
    obtain ⟨C,hc,c⟩ := hf.e
    obtain ⟨D,hd,d⟩ := hg.e
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [h,c,d] with t ht ct dt
    rw [abs_le,add_mul]
    change |f t - a t| ≤ C*|e t|^1 at ct
    change |g t - a t| ≤ D*|e t|^1 at dt
    constructor <;> linarith only [(abs_le.mp ct).1,(abs_le.mp dt).2,
      abs_nonneg (f t-a t),abs_nonneg (g t-a t),ct,dt,ht.1,ht.2]
  exact ⟨((o.bounded he).add hf.b).ringEq (fun _ => sub_add_cancel _ _),hf.b,o⟩

lemma logRate {e d x a : SeqR} (he : Tendsto e atTop (𝓝 0))
    (hd : C0 e d (con 0)) (hp : ∀ᶠ t in atTop, 0 < d t)
    (hx : ∀ᶠ t in atTop, 0 < x t)
    (h : C0 e (fun t => rel x t/d t) a) :
    C0 e (fun t => logStep x t/d t) a := by
  have u : C0 e (rel x) (con 0) := by
    apply (hd.zleft h).src
    filter_upwards [hp] with t ht using mul_div_cancel₀ _ ht.ne'
  have k : C0 e (fun t => 1+rel x t) (con 1) := ((Near.const _ 1).add u).dst fun _ => add_zero _
  apply squeezeC ((h.quot k he one_ne_zero).dst (a:=a) fun _ => div_one _) h he
  filter_upwards [hp,hx,(tendsto_add_atTop_nat 1).eventually hx] with t p q r using logInterval q r p

lemma alphaRate (a i x : ℝ) :
    alpha a*(1/2*i^2/(radial a*c a)*x^2) = amp a*i^2*x^2/4 := by
  rw [cRad,← mul_assoc (radial a) (radial a),← sq,radsq,← amp_eq]
  have h := fpos a
  field_simp;ring

lemma identZ (a b : ℝ) (t : ℕ) (hn : nx a b t^2 + ny a b t^2 = 1) :
    2*(dH a b t+dB a b t) +
      alpha a*lenLead a (con 1) (ny a b) t +
      alpha b*lenLead b (ratio0 a b) (fun t => -nx a b t) t - dA a b t = 0 := by
  have v := angularCancel (amp a) (amp b*ratio0 a b t^2) (mu a*mu b*ratio0 a b t)
    (nx a b t) (ny a b t) 1 1 hn.symm one_pos
  rw [dH,dB,dA,lenLead,lenLead,con,alphaRate,alphaRate]
  linarith only [v]

namespace Far
variable {a b : ℝ}
theorem signedScale (h : Far a b) :
    C0 (eps a b) (fun t => inc (Z a b) t/tick a b t) (con 0) := by
  have p := h.positive.mono fun _ z => z.2.2.2.2
  have l := logRate h.eps0 h.tickSmall p h.jpositive h.jRel
  have r := logRate h.eps0 h.tickSmall p (h.hr.eventually (eventually_gt_atTop 0)) h.rowData.relative
  have s := logRate h.eps0 h.tickSmall p (h.hs.eventually (eventually_gt_atTop 0)) h.colData.relative
  apply (((l.add (r.scale (alpha a))).add (s.scale (alpha b))).sub h.angleLift).change
  · exact Eventually.of_forall fun _ => by simp only [logStep,inc,Z];ring
  · exact h.normed.mono fun _ z => identZ a b _ z

lemma deltaRatio (h : Far a b) : Tendsto (fun t => rel (L a b) t / tick a b t)
    atTop (𝓝 ((1/2)*(1/(2*radial a))/c a)) := by
  apply ((h.actual.relativeL.mul h.actual.split.1).div_const (c a)).congr'
  filter_upwards [h.positive,h.valid,h.hl.eventually (eventually_gt_atTop 0)] with t z ht hl
  have r := z.1
  have zk := z.2.2.1
  have hr := ht.1
  have hc := cpos a
  have sq : p a b t^2 = c a/R (normal a b) t := sq_sqrt (div_pos (cpos a) hr).le
  rw [rel,tick,jump0,mul_pow,scale0,mul_pow,sq,← radSq]
  field_simp;ring_nf;simp

lemma tickLog (h : Far a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, tick a b t ≤ C * logStep (L a b) t := by
  let z := (1/2)*(1/(2*radial a))/c a
  have hz : 0 < z := div_pos (mul_pos (by norm_num) (div_pos one_pos
    (mul_pos (by norm_num) (radpos _)))) (cpos _)
  refine ⟨4/z,by positivity,?_⟩
  filter_upwards [(tendsto_order.1 h.deltaRatio).1 _ (half_lt_self hz),
    h.hl.eventually (eventually_ge_atTop 8),h.positive] with t ht hl hp
  have e := (lt_div_iff₀ hp.2.2.2.2).mp ht
  have l : rel (L a b) t ≤ 2*logStep (L a b) t :=
    logLower _ _ (by linarith only [hl]) (strictL h.op _).le
      (by have g := stepCap a b h.op t;unfold inc at g;linarith only [g,hl])
  rw [div_mul_eq_mul_div,le_div_iff₀ hz]
  change z/2*tick a b t < rel (L a b) t at e
  linarith only [l,e]

theorem signed (h : Far a b) : SignedError a b := by
  obtain ⟨C,hc,he⟩ := h.signedScale.zeroO
  obtain ⟨K,hk,hd⟩ := h.tickLog
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [h.positive,h.hl.eventually (eventually_gt_atTop 0),he,hd] with t hp hl ht hh
  have z := hp.2.2.2.2
  have u : 0 < eps a b t := rpow_pos_of_pos hl _
  rw [abs_div,abs_of_pos z,abs_of_pos u,pow_one,div_le_iff₀ z] at ht
  apply ht.trans
  change C*eps a b t*tick a b t ≤ C*K*(eps a b t*logStep (L a b) t)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_pos hc u).le]
end Far

theorem asymptotic {a b : ℝ} (h : OpenPair a b) (hn : N (normal a b) a b) :
    Regime a b (delta a b) := by
  have f : Far a b := ⟨h,hn⟩
  exact regimeFromDrift h (by linarith [powerLower a b]) (f.driftOfSigned f.signed)

end Restart
