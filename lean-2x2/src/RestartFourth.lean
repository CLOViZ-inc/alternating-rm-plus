import RestartFactors
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]


lemma Jet.angular {e d a A a₀ b B b₀ c C c₀ x y u v : SeqR}
    (ha : Lock e d a A a₀) (hb : Lock e d b B b₀) (hc : Lock e d c C c₀)
    (hx : Jet e d x u u v) (hy : Jet e d y v v (fun t => -u t)) :
    Jet e d (fun t => angularPoly (a t) (b t) (c t) (x t) (y t))
      (fun t => angularPoly (A t) (B t) (C t) (u t) (v t))
      (fun t => angularPoly (a₀ t) (b₀ t) (c₀ t) (u t) (v t))
      (fun t => rot (a₀ t) (b₀ t) (c₀ t) (u t) (v t)) := by
  have g := ((((ha.mul hx).mul hy.cube).sub ((hb.mul hx.cube).mul hy)).divC 4)
  have l := (((hc.lockScale (3/2)).mul hx.sq).mul (hx.sq.add hy.sq))
  exact (g.add l).lead (fun _ => rfl) (fun _ => by simp only [rot,con];ring)

def dB (a b : ℝ) (t : ℕ) := 3/2*(mu a*mu b*ratio0 a b t)*nx a b t*ny a b t
def dH (a b : ℝ) (t : ℕ) :=
  -(amp a+amp b*ratio0 a b t^2)/2*nx a b t^2*ny a b t^2
def dA (a b : ℝ) (t : ℕ) :=
  rot (amp a) (amp b*ratio0 a b t^2) (mu a*mu b*ratio0 a b t) (nx a b t) (ny a b t)
def coeffB (a b : ℝ) (t : ℕ) :=
  facR a b t*facS a b t*block3 (k a b t*(facR a b t*facS a b t)) (mu a*facR a b t)
    (mu b*(ratio0 a b t*facS a b t)) (tx a b t) (ty a b t)
def baseB (a b : ℝ) (t : ℕ) :=
  block3 (k a b t) (mu a) (mu b*ratio0 a b t) (fx a b t) (fy a b t)
def coeffAngle (a b : ℝ) (t : ℕ) :=
  facR a b t*facS a b t * angularPoly (amp a*facR a b t^2)
    (amp b*(ratio0 a b t*facS a b t)^2)
    (mu a*mu b*(facR a b t*(ratio0 a b t*facS a b t))) (tx a b t) (ty a b t) /
    (tx a b t^2+ty a b t^2)
def baseAngle (a b : ℝ) (t : ℕ) :=
  angularPoly (amp a) (amp b*ratio0 a b t^2) (mu a*mu b*ratio0 a b t) (nx a b t) (ny a b t)

namespace Far
variable {a b : ℝ}
lemma bTrans (h : Far a b) :
    C0 (eps a b) (diffQ (jump0 a b) (coeffB a b) (baseB a b)) (dB a b) := by
  have f := h.frJet.lockMul h.fsJet
  have r := (Jet.same h.ratioB (jump0 a b)).lockMul h.fsJet
  have g := ((Jet.same h.kSmall (jump0 a b)).lockMul f).reduced (A:=con 0) fun _ => zero_mul _
  have m := (h.frJet.lockScale (mu a)).reduced (A:=con (mu a)) fun _ => mul_one _
  have n := (r.lockScale (mu b)).reduced (A:=fun t => mu b*ratio0 a b t) fun _ => by simp [con]
  have i := f.mul (Jet.block h.eps0 g m n h.txJet h.tyJet)
  apply i.slope.change
  · exact Eventually.of_forall fun _ => by simp only [diffQ,coeffB,baseB,con,mul_one,one_mul]
  · filter_upwards [h.normed] with t ht
    simp only [dB,con]
    linear_combination (3/2*mu a*mu b*ratio0 a b t*nx a b t*ny a b t)*ht

lemma aTrans (h : Far a b) :
    C0 (eps a b) (diffQ (k a b) (coeffAngle a b) (baseAngle a b)) (dA a b) := by
  have p := h.frJet.slower (s:=k a b) (Eventually.of_forall fun _ => rfl) h.jn h.sSmall
  have q := h.fsJet.slower (s:=k a b) (Eventually.of_forall fun _ => rfl) h.jn h.sSmall
  have f := p.lockMul q
  have r := (Jet.same h.ratioB (k a b)).lockMul q
  have g := Jet.angular (p.lockSq.lockScale (amp a)) (r.lockSq.lockScale (amp b))
    ((p.lockMul r).lockScale (mu a*mu b)) h.cosJet h.sinJet
  have i := (f.mul g).denom (Jet.circle h.cosJet h.sinJet h.normed) h.eps0 one_ne_zero
  apply i.slope.both
  · intro t;simp only [diffQ,coeffAngle,baseAngle,con,mul_one,one_mul,one_pow,div_one]
  · intro t;simp [dA,con]
end Far


lemma homB (k p r m n x y : ℝ) :
    poly k (p*m) (p*n) (r*x) (r*y) = k*p*r^3*block3 k m n x y := by
  change k*block3 k (p*m) (p*n) (r*x) (r*y) = _
  unfold block3 AltRM.cubic polyE polyF polyA polyG
  ring
lemma homA (k p r m n x y a b d : ℝ) (hr : 0 < r) :
    k*angularPoly (a*(p*m)^2) (b*(p*n)^2) (d*(p*m*(p*n))) (r*x) (r*y) /
      ((r*x)^2+(r*y)^2) = k*(p*r)^2*
      angularPoly (a*m^2) (b*n^2) (d*(m*n)) x y/(x^2+y^2) := by
  have u := show (r*x)^2+(r*y)^2=r^2*(x^2+y^2) by ring
  rw [u,← div_div]
  congr 1
  rw [div_eq_iff (pow_ne_zero _ hr.ne')]
  unfold angularPoly;ring

namespace Far
variable {a b : ℝ}
lemma coordsOld (h : Far a b) : ∀ᶠ t in atTop,
    u a b t = rad a b t*nx a b t ∧ v a b t = rad a b t*ny a b t ∧
    q a b t = p a b t*ratio0 a b t ∧ linX a b t = rad a b t*fx a b t ∧
    linY a b t = rad a b t*fy a b t := by
  filter_upwards [h.valid,h.positive] with t ht g
  have r := g.1
  have hp := ht.2.2.1
  have x : u a b t = rad a b t*nx a b t := (mul_div_cancel₀ _ r.ne').symm
  have y : v a b t = rad a b t*ny a b t := (mul_div_cancel₀ _ r.ne').symm
  refine ⟨x,y,(mul_div_cancel₀ _ hp.ne').symm,?_,?_⟩
  · rw [linX,x,y,fx];ring
  · rw [linY,linX,x,y,fy,fx];ring
lemma coordsNew (h : Far a b) : ∀ᶠ t in atTop,
    p a b (t+1) = p a b t*facR a b t ∧
    q a b (t+1) = p a b t*(ratio0 a b t*facS a b t) ∧
    k a b (t+1) = k a b t*(facR a b t*facS a b t) ∧
    u a b (t+1) = rad a b t*tx a b t ∧ v a b (t+1) = rad a b t*ty a b t := by
  filter_upwards [h.precise,h.valid,(tendsto_add_atTop_nat 1).eventually h.valid] with t z g l
  have a1 := g.2.2.1
  have a2 := g.2.2.2.1
  have b1 : 0 < p a b (t+1) := l.2.2.1
  have b2 : 0 < q a b (t+1) := l.2.2.2.1
  refine ⟨(mul_div_cancel₀ _ a1.ne').symm,?_,?_,?_,?_⟩
  · rw [ratio0,facS];field_simp;ring
  · rw [k,k,facR,facS];field_simp
  · rw [u,z.2.2.1,scale0,tx,facR];field_simp;ring
  · rw [v,z.2.2.2.1,scale0,ratio0,ty,facS];field_simp;ring

lemma bLift (h : Far a b) : ∀ᶠ t in atTop,
    B a b (t+1) = jump0 a b t*rad a b t^2*coeffB a b t ∧
    frozen a b t = jump0 a b t*rad a b t^2*baseB a b t := by
  filter_upwards [h.coordsOld,h.coordsNew] with t h0 h1
  obtain ⟨e,f,g,x,y⟩ := h1
  obtain ⟨_,_,q',l,m⟩ := h0
  constructor
  · rw [B,g,e,f,x,y,mul_left_comm (mu a),mul_left_comm (mu b),homB,coeffB,jump0,scale0]
    ring
  · rw [frozen,q',l,m,mul_comm (mu a),mul_left_comm (mu b),homB,baseB,jump0,scale0];ring

lemma angleLift (h : Far a b) :
    C0 (eps a b) (fun t => inc (angle a b) t / tick a b t) (dA a b) := by
  apply h.aTrans.src
  filter_upwards [h.coordsOld,h.coordsNew,h.positive,h.normed] with t h0 h1 z hn
  obtain ⟨e,f,g,x,y⟩ := h1
  obtain ⟨i,j,q',_,_⟩ := h0
  have o : angle a b t = k a b t*scale0 a b t^2*baseAngle a b t := by
    have g0 := homA (k a b t) (p a b t) (rad a b t) 1 (ratio0 a b t)
      (nx a b t) (ny a b t) (amp a) (amp b) (mu a*mu b) z.1
    simp only [mul_one,one_pow,one_mul,hn,div_one] at g0
    rw [angle,radius2,i,j]
    rw [k] at g0 ⊢
    rw [q'] at g0 ⊢
    exact g0
  have n : angle a b (t+1) = k a b t*scale0 a b t^2*coeffAngle a b t := by
    rw [angle,radius2,k,e,f,x,y]
    have l := homA (p a b t*facR a b t*(p a b t*(ratio0 a b t*facS a b t)))
      (p a b t) (rad a b t) (facR a b t) (ratio0 a b t*facS a b t)
      (tx a b t) (ty a b t) (amp a) (amp b) (mu a*mu b) z.1
    rw [l,scale0,coeffAngle,k,q'];ring
  have zp := z.2.1
  have zk := z.2.2.1
  rw [diffQ,inc,n,o,tick,jump0]
  field_simp;ring
end Far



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

end Restart
