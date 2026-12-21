import TwoTransverse
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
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
end Two
