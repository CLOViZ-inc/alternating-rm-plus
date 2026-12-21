import TwoJRate
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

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

theorem targetProof : Target := fun _ _ h hn => Far.signed ⟨h,hn⟩
theorem result : NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw :=
  fromTarget targetProof
theorem fixedBoth : QuarterLaw ∧ ∀ l : Bool,
    Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop :=
  fixedTarget (targetProof _ _ (by norm_num [OpenPair]) counterN)
theorem everyGame (A : Game) (l : Bool) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * Gap A l n) atTop (𝓝 0) :=
  result.2.1 A l
theorem sharpBoth : Sharp := result.2.2.1
end Two
#print axioms Two.targetProof
#print axioms Two.result
#print axioms Two.fixedBoth
#print axioms Two.everyGame
#print axioms Two.sharpBoth
