import TwoFrame
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

def mr (a b : ℝ) := shiftCoef a (X (normal a b)) (R (normal a b))
def ms (a b : ℝ) := shiftCoef b (Y (normal a b)) (S (normal a b))
def lr0 (a b : ℝ) := linCoef a (X (normal a b)) (R (normal a b))
def ls0 (a b : ℝ) := linCoef b (Y (normal a b)) (S (normal a b))
def wx (a b : ℝ) (t : ℕ) := nx a b t + k a b t * mr a b t * ny a b t
def wy (a b : ℝ) (t : ℕ) := ny a b t - k a b t * ms a b t * wx a b t
def fx (a b : ℝ) (t : ℕ) := nx a b t + k a b t * ny a b t
def fy (a b : ℝ) (t : ℕ) := ny a b t - k a b t * fx a b t
def rel (R : SeqR) (t : ℕ) := inc R t/R t

structure SideData (e s k d F M x R A B i w W : SeqR) (a : ℝ) : Prop where
  lim : Tendsto e atTop (𝓝 0)
  se : C0 e s (con 0)
  ke : C0 e k (con 0)
  ie : C0 e i i
  ae : C0 e A A
  be : C0 e B A
  we : C0 e w W
  xe : Tendsto x atTop (𝓝 a)
  fe : Tendsto F atTop (𝓝 (1/2))
  me : Tendsto M atTop (𝓝 1)
  he : ∀ᶠ t in atTop, 0 < s t ∧ 0 < k t ∧ d t = (k t * s t)^2 ∧
    x t-a=s t*A t ∧ x (t+1)-a=s t*B t ∧
    rel R t=d t * (F t*i t^2/(radial a*c a)*w t^2) ∧
    F t = (AltRM.f (x t)/AltRM.f a)/(2+rel R t) ∧
    M t = (AltRM.f (x t)/AltRM.f a)*(radial (x (t+1))/radial a)/(1+rel R t)

lemma coeffIdentity (a : ℝ) (x R : SeqR) (t : ℕ) (hr : 0 < R t) (hr' : R t ≤ R (t+1)) :
    linCoef a x R t = (AltRM.f (x t)/AltRM.f a)/(2+rel R t) ∧
    shiftCoef a x R t = (AltRM.f (x t)/AltRM.f a)*(radial (x (t+1))/radial a)/(1+rel R t) := by
  have hc := radpos a
  have hf := fpos a
  have ht := hr.trans_le hr'
  have he : 2+rel R t = (R (t+1)+R t)/R t := by unfold rel inc;field_simp;ring
  have hg : 1+rel R t = R (t+1)/R t := by unfold rel inc;field_simp
  rw [he,hg,linCoef,shiftCoef,cRad,one_add_div ht.ne']
  constructor <;> field_simp <;> ring_nf; simp

namespace Far
variable {a b : ℝ}
lemma rLim (h : Far a b) : Tendsto (lr0 a b) atTop (𝓝 (1/2)) ∧
    Tendsto (mr a b) atTop (𝓝 1) := coefRate h.actual.hx h.slow.1
lemma sLim (h : Far a b) : Tendsto (ls0 a b) atTop (𝓝 (1/2)) ∧
    Tendsto (ms a b) atTop (𝓝 1) := coefRate h.actual.hy h.slow.2
lemma wxC (h : Far a b) : C0 (eps a b) (wx a b) (nx a b) :=
  (h.nxB.add ((h.kSmall.zleft (Near.self (O.bd h.rLim.2))).zleft h.nyB)).dst fun _ => add_zero _
lemma wyC (h : Far a b) : C0 (eps a b) (wy a b) (ny a b) :=
  (h.nyB.sub ((h.kSmall.zleft (Near.self (O.bd h.sLim.2))).zleft h.wxC)).dst fun _ => sub_zero _

lemma precise (h : Far a b) :
    let A := normal a b
    ∀ᶠ t in atTop,
      U a b t = scale0 a b t*nx a b t ∧ V a b t = scale0 a b t*(ratio0 a b t*ny a b t) ∧
      U a b (t+1) = scale0 a b t*wx a b t ∧
      V a b (t+1) = scale0 a b t*(ratio0 a b t*wy a b t) ∧
      radial a*inc (R A) t = lr0 a b t*p a b t^2*V a b t^2 ∧
      radial b*inc (S A) t = ls0 a b t*q a b t^2*(-U a b (t+1))^2 ∧
      inc (X A) t = mr a b t*p a b t^2*V a b t ∧
      inc (Y A) t = ms a b t*q a b t^2*(-U a b (t+1)) := by
  intro A
  filter_upwards [h.valid,h.positive,(tendsto_add_atTop_nat 1).eventually h.valid,
    stops h.op h.en h.actual.hx h.actual.hy] with t ht hz ht' hs
  have er := stepExact _ _ _ (posP A t) (posP A (t+1)) ht'.1 hs.1
  have es := stepExact _ _ _ (posQ A t) (posQ A (t+1)) ht'.2.1 hs.2
  have r := rateExact (a:=a) (x:=X A) (R:=R A) t (V a b t) ht.1 ht'.1 er.1 er.2
  have s := rateExact (a:=b) (x:=Y A) (R:=S A) t (-U a b (t+1)) ht.2.1 ht'.2.1 es.1 es.2
  have p' := ht.2.2.1
  have z := hz.1
  have u1 : U a b t = scale0 a b t*nx a b t := by
    rw [← ht.2.2.2.2.2.1,scale0,nx];field_simp;ring
  have v1 : V a b t = scale0 a b t*(ratio0 a b t*ny a b t) := by
    rw [← ht.2.2.2.2.2.2,scale0,ratio0,ny];field_simp
  have u2 : U a b (t+1) = scale0 a b t*wx a b t := by
    have e : inc (U a b) t = mr a b t*p a b t^2*V a b t := by
      simp only [inc,U,sub_sub_sub_cancel_right];exact r.2
    rw [inc,u1,v1,ratio0] at e
    rw [wx,k]
    rw [sub_eq_iff_eq_add.mp e];field_simp;ring
  refine ⟨u1,v1,u2,?_,r.1,s.1,r.2,s.2⟩
  have e : inc (V a b) t = ms a b t*q a b t^2*(-U a b (t+1)) := by
    simp only [inc,V,sub_sub_sub_cancel_right];exact s.2
  rw [inc,v1,u2] at e
  rw [sub_eq_iff_eq_add.mp e,wy,k,ratio0];field_simp;ring

lemma rowData (h : Far a b) :
    let A := normal a b
    SideData (eps a b) (scale0 a b) (k a b) (tick a b) (lr0 a b) (mr a b)
      (X A) (R A) (nx a b) (wx a b) (con 1) (ny a b) (ny a b) a := by
  intro A
  refine ⟨h.eps0,h.sSmall,h.kSmall,Near.const _ _,h.nxB,h.wxC,h.nyB,h.actual.hx,
    h.rLim.1,h.rLim.2,?_⟩
  filter_upwards [h.precise,h.valid,h.positive] with t g ht hz
  refine ⟨hz.2.1,hz.2.2.1,rfl,g.1,g.2.2.1,?_,coeffIdentity _ _ _ _ ht.1 (Rp _ _).1⟩
  have eq : c a = p a b t^2 * R A t := by
    rw [p,sq_sqrt (div_pos (cpos a) ht.1).le,div_mul_cancel₀ _ ht.1.ne']
  have f := g.2.2.2.2.1
  have r := ht.1
  have pp := ht.2.2.1
  have ra := radpos a
  unfold A
  rw [rel,eq,tick,jump0,k,con,← mul_div_cancel_left₀ (inc (R (normal a b)) t) ra.ne',f,g.2.1,ratio0]
  field_simp;ring

lemma colData (h : Far a b) :
    let A := normal a b
    SideData (eps a b) (scale0 a b) (k a b) (tick a b) (ls0 a b) (ms a b)
      (Y A) (S A) (fun t => ratio0 a b t*ny a b t) (fun t => ratio0 a b t*wy a b t)
      (ratio0 a b) (fun t => -wx a b t) (fun t => -nx a b t) b := by
  intro A
  refine ⟨h.eps0,h.sSmall,h.kSmall,h.ratioB,h.ratioB.mul h.nyB,h.ratioB.mul h.wyC,
    h.wxC.neg,h.actual.hy,h.sLim.1,h.sLim.2,?_⟩
  filter_upwards [h.precise,h.valid,h.positive] with t g ht hz
  refine ⟨hz.2.1,hz.2.2.1,rfl,g.2.1,g.2.2.2.1,?_,coeffIdentity _ _ _ _ ht.2.1 (Sp _ _).1⟩
  have eq : c b = q a b t^2 * S A t := by
    rw [q,sq_sqrt (div_pos (cpos b) ht.2.1).le,div_mul_cancel₀ _ ht.2.1.ne']
  have f := g.2.2.2.2.2.1
  have r := ht.2.1
  have pp := ht.2.2.1
  have qq := ht.2.2.2.1
  have ra := radpos b
  unfold A
  rw [rel,eq,tick,jump0,k,← mul_div_cancel_left₀ (inc (S (normal a b)) t) ra.ne',f,g.2.2.1,ratio0]
  field_simp;ring
end Far
end Two
