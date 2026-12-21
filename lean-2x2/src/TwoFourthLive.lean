import TwoLift
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

lemma substituteLoss (r k s y X Y f g l m F G a b : ℝ)
    (hr : 0 < r) (hk : 0 < k) (hs : 0 < s) :
    y^2*((l-m/2+a/2*s*X)/s^2)+X^2*((F-G/2+b/2*s*Y)/s^2) -
    (a/2*y^2*((X-f)/s)+b/2*((Y*X^2-g*f^2)/s)) =
    (k^2*r^2*(y^2*(l-m/2)+X^2*(F-G/2)) -
      (-(k^2*r^2*s)*(a*f*y^2+b*g*f^2)/2)) / ((k*s)^2*r^2) := by
  field_simp;ring

namespace Far
variable {a b : ℝ}
lemma stopsNow (h : Far a b) : ∀ᶠ t in atTop, cut a b t = 0 := by
  filter_upwards [stops h.op h.en h.actual.hx h.actual.hy] with t ht
  have hp := p_step (normal a b) t
  have hq := q_step (normal a b) t
  rw [formulaD] at hp
  rw [formulaE,← neg_sub] at hq
  rw [cut,V,U,errZero a hp ht.1,errZero b hq ht.2,zero_add]

lemma oldH (h : Far a b) : ∀ᶠ t in atTop,
    inc (H a b) t = k a b t^2 * rad a b t^2 *
      (ny a b t^2*(lr0 a b t-mr a b t/2) + wx a b t^2*(ls0 a b t-ms a b t/2)) := by
  let A := normal a b
  filter_upwards [h.precise,h.stopsNow,h.coordsOld] with t g c e
  obtain ⟨_,v0,u1,_,l,m,r,s⟩ := g
  have eq : inc (H a b) t = (radial a*inc (R A) t + radial b*inc (S A) t) -
      (V a b t*inc (X A) t+(-U a b (t+1))*inc (Y A) t)/2 := by
    rw [energyStep,c,dx,dy,formulaD,formulaE]
    simp only [L,inc,V,U,A];ring
  have v : V a b t=q a b t*rad a b t*ny a b t := by rw [v0,e.2.2.1,scale0];ring
  rw [eq,l,m,r,s,u1,v,k,scale0];ring

lemma oldThird (h : Far a b) : ∀ᶠ t in atTop, thirdStep a b t =
    -(k a b t^2*rad a b t^2*scale0 a b t) *
      (mu a*fx a b t*ny a b t^2 + mu b*ratio0 a b t*fy a b t*fx a b t^2)/2 := by
  filter_upwards [h.valid,h.coordsOld] with t ht e
  rw [thirdRaw _ _ _ ht.2.2.2.2.2.2.symm,rawX,rawY,e.2.2.2.1,e.2.2.2.2,
    ← ht.2.2.2.2.2.2,e.2.1,k,e.2.2.1,scale0]
  ring

theorem fourthH (h : Far a b) : C0 (eps a b)
    (fun t => (inc (H a b) t-thirdStep a b t)/(tick a b t*rad a b t^2)) (dH a b) := by
  have x := h.wxJet.slower (s:=scale0 a b) (Eventually.of_forall fun _ => mul_comm _ _) h.jn h.kSmall
  have y := (h.wyJet.mul h.wxJet.sq).slower (s:=scale0 a b)
    (Eventually.of_forall fun _ => mul_comm _ _) h.jn h.kSmall
  have g := (h.nyB.sq.mul h.rowData.hC).add (h.wxC.sq.mul h.colData.hC)
  have e := ((h.nyB.sq.scale (mu a/2)).mul x.slope).add
    ((h.ratioB.scale (mu b/2)).mul y.slope)
  apply (g.sub e).change
  · filter_upwards [h.positive,h.oldH,h.oldThird] with t ht p q
    rw [p,q,tick,jump0]
    simp only [loss2,diffQ]
    convert substituteLoss (rad a b t) (k a b t) (scale0 a b t) (ny a b t) (wx a b t)
      (wy a b t) (fx a b t) (fy a b t) (lr0 a b t) (mr a b t) (ls0 a b t) (ms a b t) (mu a) (mu b*ratio0 a b t)
      ht.1 ht.2.2.1 ht.2.1 using 1; ring
  · exact Eventually.of_forall fun _ => by simp only [dH,con];ring

theorem fourthB (h : Far a b) : C0 (eps a b)
    (fun t => (inc (B a b) t+thirdStep a b t)/(tick a b t*rad a b t^2)) (dB a b) := by
  apply h.bTrans.src
  filter_upwards [h.bLift,h.positive,genuineCubic h.op h.en] with t ht z g
  have f : frozen a b t-B a b t = -thirdStep a b t := by rw [thirdStep,← neg_mul]; exact g
  have e : inc (B a b) t+thirdStep a b t = B a b (t+1)-frozen a b t := by
    unfold inc;linarith only [f]
  have hr := z.1
  have hp := z.2.2.2.1
  rw [diffQ,e,ht.1,ht.2,tick]
  field_simp;ring

theorem fourthJ (h : Far a b) : C0 (eps a b)
    (fun t => inc (J a b) t/(tick a b t*rad a b t^2)) (fun t => dH a b t+dB a b t) :=
  (h.fourthH.add h.fourthB).src (Eventually.of_forall fun _ => by unfold inc J;ring)
end Far
end Two
#print axioms Two.Far.fourthJ
