import TwoTransport
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
lemma errZero {p q : Vec} {w : ℝ} (a : ℝ)
    (he : q = upd p w) (h : ∀ i, q i = p i + (index i-mix p true)*w) :
    err p w a = 0 := by
  have e (i : Bool) : excess p w i = 0 := by
    rw [excess, ← he,h];ring
  simp [err,projection,e]

lemma thirdRaw (a b : ℝ) (t : ℕ) (hv : V a b t = q a b t*v a b t) :
    thirdStep a b t = -(mu a/2*p a b t^2*rawX a b t*V a b t^2 +
      mu b/2*q a b t^2*rawY a b t*(-rawX a b t)^2) := by
  rw [hv]
  unfold thirdStep third rawX rawY linY linX k
  dsimp; ring

namespace Box
variable {a b d e : ℝ}
lemma noCut (h : Box a b d e) : ∀ᶠ t in atTop, cut a b t = 0 := by
  filter_upwards [stops h.op h.en h.row.lx h.col.lx] with t ht
  have hp := p_step (normal a b) t
  have hq := q_step (normal a b) t
  rw [formulaD] at hp
  rw [formulaE,← neg_sub] at hq
  rw [cut,V,U,errZero a hp ht.1,errZero b hq ht.2,zero_add]

lemma transportH (h : Box a b d e) :
    O (rad a b) 4 (fun t => inc (H a b) t - thirdStep a b t) := by
  have er := h.row.lossO h.hz h.ou h.ov
  have es := h.col.lossO h.hz h.ov h.ouNext.neg
  have fr := ((((Near.self h.nearP.b).sq.scale (mu a/2)).mul
    h.nextRawX).mul (Near.self h.ov).sq).e
  have fs := ((((Near.self h.nearQ.b).sq.scale (mu b/2)).mul
    h.nextRawY).mul h.nextRawX.neg.sq).e
  apply ((er.add es).sub (fr.add fs)).congr
  filter_upwards [h.pair,h.noCut] with t ht hc
  rw [energyStep,hc,thirdRaw _ _ _ ht.2.2.2,dx,dy,formulaD,formulaE]
  simp only [inc,L,dev,nxt,U,V,sc,p,q]
  ring

theorem fourth (h : Box a b d e) : O (rad a b) 4 (inc (J a b)) := by
  apply (h.transportH.add h.transportB).ringEq
  intro t
  unfold inc J
  ring
end Box
end Two
#print axioms Two.Box.fourth
