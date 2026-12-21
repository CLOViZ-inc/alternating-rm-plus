import TwoMove
noncomputable section
namespace Two
open Real Filter Topology
lemma Near.change {r f g f' g' : SeqR} {d : ℕ} (h : Near r d f g)
    (hu : ∀ᶠ t in atTop, f t = f' t) (hv : ∀ᶠ t in atTop, g t = g' t) : Near r d f' g' :=
  ⟨h.a.congr hu,h.b.congr hv,h.e.congr ((hu.and hv).mono fun _ e => by rw [e.1,e.2])⟩
lemma Near.neg {r f g : SeqR} {d : ℕ} (h : Near r d f g) :
    Near r d (fun t => -f t) (fun t => -g t) :=
  (h.scale (-1)).change (Eventually.of_forall fun _ => neg_one_mul _) (Eventually.of_forall fun _ => neg_one_mul _)

def slope (x a : ℝ) := 2*(x+a-1)/(radial x + radial a)
lemma slopeEq (x a : ℝ) : slope x a*(x-a) = radial x - radial a := by
  rw [slope,div_mul_eq_mul_div,div_eq_iff (add_pos (radpos x) (radpos a)).ne',
    mul_comm (radial x-radial a),← sq_sub_sq,radsq,radsq,AltRM.f,AltRM.f]
  ring

lemma slopeNear {x r : SeqR} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (ox : O r 1 (dev x a)) :
    Near r 0 (fun t => slope (x t) a) (fun _ => slope a a) := by
  have v : Near r 0 x (fun _ => a) := ⟨O.bd hx,O.cn _,ox⟩
  have s := (nearRadial hx ox).1.add (Near.const r (radial a))
  have z := s.inv ((radLim hx).add_const _) tendsto_const_nhds (add_pos (radpos _) (radpos _)).ne'
  exact ((((v.add (Near.const r a)).sub (Near.const r 1)).scale 2).mul z).change
    (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

lemma coeffEq (a R : ℝ) (hr : 0 < R) :
    AltRM.f a*(R+R)⁻¹*slope a a = mu a/2 * √(c a/R)^2 := by
  rw [sq_sqrt (div_pos (cpos a) hr).le,mu,cRad,slope]
  have hf := (fpos a).ne'
  have hd := (radpos a).ne'
  have h1 := (add_pos hr hr).ne'
  have h2 := (add_pos (radpos a) (radpos a)).ne'
  field_simp
  ring_nf
  simp only [show radial a ^ 2 = AltRM.f a from radsq a]
  ring

lemma lossExact (a x y R T w : ℝ) (ht : 0 < T)
    (hr : 0 < R) (hg : T-R=AltRM.f x/(T+R)*w^2)
    (hj : y-x=AltRM.f x*radial y/T*w) :
    radial a*(T-R)-w*(y-x)/2 =
    (T-R)^2*radial y/(2*T) - AltRM.f x/(T+R)*slope y a*(y-a)*w^2 := by
  have h := slopeEq y a
  have l : w*(y-x) = (T+R)*(T-R)*radial y/T := by
    rw [hj,hg];field_simp;ring
  rw [l, mul_assoc (AltRM.f x/(T+R)) (slope y a),h]
  have eq : (T-R)*radial y-(T+R)*(T-R)*radial y/T/2 -
      (T-R)^2*radial y/(2*T) = 0 := by field_simp;ring
  linear_combination (radial a-radial y)*hg + eq

namespace Move
variable {a D : ℝ} {x R w r : SeqR}

lemma lossO (h : Move a x R w D) (hz : Tendsto r atTop (𝓝 0))
    (ox : O r 1 (dev x a)) (ow : O r 1 w) :
    O r 4 (fun t => radial a * inc R t - w t*inc x t/2 +
      mu a/2*sc R a t^2*dev (nxt x) a t*w t^2) := by
  have hn := (h.nearR hz ow).add (Near.self (O.bd h.lr))
  have hd := hn.inv (h.nextLimit.add h.lr) (h.lr.add h.lr) (add_pos h.pos h.pos).ne'
  have e := ((nearRadial h.lx ox).2.mul hd).mul (slopeNear h.xnext (h.nextO ox ow))
  have eq : ∀ᶠ t in atTop, AltRM.f a*(R t+R t)⁻¹*slope a a = mu a/2*sc R a t^2 := by
    filter_upwards [(tendsto_order.1 h.lr).1 0 h.pos] with t ht using coeffEq a _ ht
  have b := ((e.e.mul (h.nextO ox ow)).mul ow.sq)
  have d := (((h.growO ow).sq.times (O.bd (radLim h.xnext))).div
    (h.nextLimit.const_mul 2) (mul_pos (by norm_num) h.pos).ne')
  apply (d.sub b).congr
  filter_upwards [eq,h.grow,h.jump,(tendsto_order.1 h.lr).1 0 h.pos,
    (tendsto_order.1 h.nextLimit).1 0 h.pos] with t et g j hr ht
  rw [et]
  unfold nxt at ht
  unfold inc dev nxt
  rw [lossExact _ _ _ _ _ _ ht hr g j,div_eq_mul_inv (AltRM.f (x t))]
  ring
end Move
end Two
