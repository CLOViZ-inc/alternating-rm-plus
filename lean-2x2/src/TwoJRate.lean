import TwoFourthLive
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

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
end Two
