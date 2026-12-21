import TwoPolyJet
noncomputable section
namespace Two
open Real Filter Topology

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
end Two
