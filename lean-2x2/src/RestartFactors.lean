import RestartFrame
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]


def g1 (a : ℝ) (s A : SeqR) (t : ℕ) := 2*mu a*A t + 2/AltRM.f a*s t*A t^2
def rr (a : ℝ) (x : SeqR) (t : ℕ) := radial (x (t+1))/radial a
def root1 (a : ℝ) (s x B : SeqR) (t : ℕ) := g1 a s B t/(rr a x t+1)
def root2 (a : ℝ) (s x B : SeqR) (t : ℕ) :=
  (2/AltRM.f a*B t^2-root1 a s x B t^2)/2
def lenRate (a : ℝ) (F i w : SeqR) (t : ℕ) := F t*i t^2/(radial a*c a)*w t^2
def lenLead (a : ℝ) (i W : SeqR) (t : ℕ) := 1/2*i t^2/(radial a*c a)*W t^2
def loss2 (a : ℝ) (s F M B : SeqR) (t : ℕ) :=
  (F t-M t/2 + mu a/2*s t*B t)/s t^2
lemma fExpand (a x s A : ℝ) (h : x-a=s*A) :
    AltRM.f x / AltRM.f a = 1+s*(2*mu a*A + 2/AltRM.f a*s*A^2) := by
  rw [sub_eq_iff_eq_add.mp h,mu]
  have z := fpos a
  field_simp;unfold AltRM.f;ring
lemma rrExpand {a : ℝ} {s x B : SeqR} {t : ℕ} (h : x (t+1)-a=s t*B t) (hs : 0 < s t) :
    rr a x t = 1+s t*root1 a s x B t ∧
    root1 a s x B t = mu a*B t+s t*root2 a s x B t := by
  have pos : 0 < rr a x t := div_pos (radpos _) (radpos _)
  have eq : rr a x t^2 = 1+s t*g1 a s B t := by
    rw [rr,div_pow,radsq,radsq,fExpand _ _ _ _ h];rfl
  have u : rr a x t = 1+s t*root1 a s x B t := by
    rw [root1];field_simp;linarith only [eq]
  refine ⟨u,?_⟩
  rw [u,g1] at eq
  rw [root2]
  apply mul_left_cancel₀ hs.ne'
  linarith only [eq]

lemma ratioF (f r g s k v : ℝ) (hs : 0 < s) (hr : r = (k*s)^2*v) (hp : 0 < 2+r)
    (h : f=(1+s*g)/(2+r)) :
    (g-k^2*s*v/2)/(2+r)=(f-1/2)/s := by
  rw [h];field_simp;rw [hr];ring
lemma ratioM (m r g s k v x y : ℝ) (hs : 0 < s) (hr : r = (k*s)^2*v) (hp : 0 < 1+r)
    (h : m=(1+s*g)*x/(1+r)) (hx : x=1+s*y) :
    (g*x+y-k^2*s*v)/(1+r)=(m-1)/s := by
  rw [h];field_simp;rw [hr,hx];ring
lemma secondLoss (f m r s k v x y z g b a : ℝ) (hs : 0 < s)
    (hr : r = (k*s)^2*v) (hp : 0 < 1+r)
    (hf : f*(2+r)=g) (hm : m*(1+r)=g*x) (hx : x=1+s*y)
    (hy : y=a*b+s*z) :
    f*x*k^2*v/(2*(1+r)) - a*b*((f-1/2)/s) - f*z =
      (f-m/2+a/2*s*b)/s^2 := by
  have p : f*x*k^2*v/(2*(1+r))*s^2 = f*x-m/2 := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity : 2*(1+r) ≠ 0)]
    linear_combination -f*x*hr - x*hf + hm
  rw [eq_div_iff (pow_ne_zero 2 hs.ne'),sub_mul,sub_mul,p]
  rw [show a*b*((f-1/2)/s)*s^2 = a*b*(f-1/2)*s by field_simp;ring]
  linear_combination f*hx + f*s*hy

namespace SideData
variable {e s k d F M x R A B i w W : SeqR} {a : ℝ}
lemma lenB (h : SideData e s k d F M x R A B i w W a) :
    C0 e (lenRate a F i w) (lenRate a F i w) :=
  Near.self (((((O.bd h.fe).mul h.ie.a.sq).div (tendsto_const_nhds (x:=radial a*c a))
    (mul_pos (radpos _) (cpos _)).ne').mul h.we.a.sq))
lemma relC (h : SideData e s k d F M x R A B i w W a) :
    C0 e (rel R) (con 0) := by
  have z := ((h.ke.zleft h.se).sq.dst (a:=con 0) fun _ => by norm_num [con])
  apply (z.zleft h.lenB).src
  filter_upwards [h.he] with t ht
  rw [ht.2.2.2.2.2.1,ht.2.2.1];rfl
lemma relP (h : SideData e s k d F M x R A B i w W a) :
    ∀ᶠ t in atTop, 0 < 1+rel R t := by
  filter_upwards [(tendsto_order.1 (h.relC.tend h.lim)).1 (-1) (by norm_num)] with t ht;linarith
lemma gClose {D : SeqR} (h : SideData e s k d F M x R A B i w W a)
    (hd : C0 e D A) : C0 e (g1 a s D) (fun t => 2*mu a*A t) :=
  ((hd.scale (2*mu a)).add (((h.se.scale (2/AltRM.f a)).mul hd.sq))).dst
    fun _ => by simp [con]
lemma rrC (h : SideData e s k d F M x R A B i w W a) : C0 e (rr a x) (con 1) := by
  have ox : O e 1 (dev (nxt x) a) := by
    apply (h.se.zeroO.times h.be.a).congr
    filter_upwards [h.he] with t ht using ht.2.2.2.2.1.symm
  have hl := h.xe.comp (tendsto_add_atTop_nat 1)
  exact (((nearRadial (x:=nxt x) hl ox).1).byConst (radial a)).dst fun _ => div_self (radpos a).ne'
lemma rootC (h : SideData e s k d F M x R A B i w W a) :
    C0 e (root1 a s x B) (fun t => mu a*A t) := by
  have u : C0 e (fun t => rr a x t+1) (con 2) :=
    (h.rrC.add (Near.const e 1)).dst fun _ => by norm_num [con]
  exact ((h.gClose h.be).quot u h.lim (by norm_num)).dst fun _ => by ring
lemma fSlope (h : SideData e s k d F M x R A B i w W a) :
    C0 e (diffQ s F (con (1/2))) (fun t => mu a*A t) := by
  have u : C0 e (fun t => 2+rel R t) (con 2) :=
    ((Near.const e 2).add h.relC).dst fun _ => add_zero _
  have z := (((h.ke.sq.mul h.se).mul h.lenB).half)
  apply (((h.gClose h.ae).sub z).quot u h.lim (by norm_num)).both (a:=fun t =>
    (g1 a s A t-k t^2*s t*lenRate a F i w t/2)/(2+rel R t)) (fun _ => rfl) (fun _ => by simp [con];ring) |>.src
  filter_upwards [h.he,h.relP] with t ht hp
  obtain ⟨hs,_,hd,hx,_,hr,hf,_⟩ := ht
  rw [hd] at hr
  rw [fExpand _ _ _ _ hx] at hf
  exact ratioF _ _ _ _ _ _ hs hr (by linarith) hf
lemma mSlope (h : SideData e s k d F M x R A B i w W a) :
    C0 e (diffQ s M (con 1)) (fun t => 3*mu a*A t) := by
  have u : C0 e (fun t => 1+rel R t) (con 1) :=
    ((Near.const e 1).add h.relC).dst fun _ => add_zero _
  have z := (h.ke.sq.mul h.se).mul h.lenB
  have g := ((((h.gClose h.ae).mul h.rrC).add h.rootC).sub z).quot u h.lim one_ne_zero
  apply g.change
  · filter_upwards [h.he,h.relP] with t ht hp
    obtain ⟨hs,_,hd,hx,hy,hr,_,hm⟩ := ht
    rw [hd] at hr
    rw [fExpand _ _ _ _ hx] at hm
    exact ratioM _ _ _ _ _ _ _ _ hs hr hp hm (rrExpand hy hs).1
  · exact Eventually.of_forall fun t => by simp [con];ring
lemma fC (h : SideData e s k d F M x R A B i w W a) :
    C0 e F (con (1/2)) := by
  apply ((Near.const e (1/2)).add (h.se.zleft h.fSlope)).change
  · filter_upwards [h.he] with t ht
    rw [diffQ,mul_div_cancel₀ _ ht.1.ne',con];ring
  · exact Eventually.of_forall fun _ => add_zero _
lemma mC (h : SideData e s k d F M x R A B i w W a) : C0 e M (con 1) := by
  apply ((Near.const e 1).add (h.se.zleft h.mSlope)).change
  · filter_upwards [h.he] with t ht
    rw [diffQ,mul_div_cancel₀ _ ht.1.ne',con];ring
  · exact Eventually.of_forall fun _ => add_zero _
lemma relative (h : SideData e s k d F M x R A B i w W a) :
    C0 e (fun t => rel R t/d t) (lenLead a i W) := by
  apply ((((h.fC.mul h.ie.sq).byConst (radial a*c a)).mul h.we.sq)).src
  filter_upwards [h.he] with t ht
  have hd : 0 < d t := ht.2.2.1.symm ▸ pow_pos (mul_pos ht.2.1 ht.1) _
  rw [ht.2.2.2.2.2.1,mul_div_cancel_left₀ _ hd.ne']
lemma hC (h : SideData e s k d F M x R A B i w W a) :
    C0 e (loss2 a s F M B) (fun t => -(amp a)/2*A t^2) := by
  have u : C0 e (fun t => 1+rel R t) (con 1) :=
    ((Near.const e 1).add h.relC).dst fun _ => add_zero _
  have z := ((((h.fC.mul h.rrC).mul h.ke.sq).mul h.lenB).half).quot u h.lim one_ne_zero
  have g := (h.be.scale (mu a)).mul h.fSlope
  have j := h.fC.mul (((h.be.sq.scale (2/AltRM.f a)).sub h.rootC.sq).half)
  apply ((z.sub g).sub j).change
  · filter_upwards [h.he,h.relP] with t ht hp
    obtain ⟨hs,_,hd,_,hy,hr,hf,hm⟩ := ht
    rw [hd] at hr
    have r := secondLoss _ _ _ _ _ _ _ _ _ _ _ _ hs hr hp
      ((eq_div_iff (by linarith : 2+rel R t ≠ 0)).mp hf) ((eq_div_iff hp.ne').mp hm)
      (rrExpand hy hs).1 (rrExpand hy hs).2
    rw [← div_div] at r
    exact r
  · exact Eventually.of_forall fun t => by simp only [amp,con];ring
end SideData



def facR (a b : ℝ) (t : ℕ) := p a b (t+1)/p a b t
def facS (a b : ℝ) (t : ℕ) := q a b (t+1)/q a b t
def tx (a b : ℝ) (t : ℕ) := wx a b t / facR a b t
def ty (a b : ℝ) (t : ℕ) := wy a b t / facS a b t

lemma idFrom {e d f g : SeqR} {a : ℝ} (hd : C0 e d (con 0))
    (hp : ∀ᶠ n in atTop, 0 < d n) (h : C0 e (diffQ d f (con a)) g) : C0 e f (con a) := by
  apply ((Near.const e a).add (hd.zleft h)).change
  · filter_upwards [hp] with t ht
    rw [diffQ,mul_div_cancel₀ _ ht.ne',con];ring
  · exact Eventually.of_forall fun _ => add_zero _

lemma factorJet {e j z l R : SeqR} (_he : Tendsto e atTop (𝓝 0)) (hj : C0 e j (con 0))
    (h : ∀ᶠ n in atTop, 0 < j n ∧ 0 < R n ∧ 0 < R (n+1) ∧ 0 < z n ∧
      z n^2=R n/R (n+1)) (hl : C0 e (fun t => rel R t / j t^2) l)
    (hs : Tendsto (fun t => R t/R (t+1)) atTop (𝓝 1)) :
    Jet e j z (con 1) (con 1) (con 0) := by
  have b : Tendsto z atTop (𝓝 1) := by
    have g := hs.sqrt
    rw [sqrt_one] at g
    apply g.congr'
    filter_upwards [h] with t ht
    rw [← ht.2.2.2.2,sqrt_sq ht.2.2.2.1.le]
  have d : C0 e (diffQ j z (con 1)) (con 0) := by
    have c := O.bd (r:=e) ((b.pow 2).div (b.add_const 1) (by norm_num))
    apply (((hj.zleft hl).zleft (Near.self c)).neg.dst (a:=con 0) fun _ => neg_zero).src
    filter_upwards [h] with t ht
    obtain ⟨p,r,u,v,w⟩ := ht
    rw [diffQ,con,rel,inc]
    field_simp
    have g := (eq_div_iff u.ne').mp w
    linear_combination -(j t ^ 2) * g
  exact ⟨idFrom hj (h.mono fun _ t => t.1) d,Near.const _ _,d⟩

lemma scChange {z a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < √(c z/b)/√(c z/a) ∧ (√(c z/b)/√(c z/a))^2 = a/b := by
  have x := div_pos (cpos z) ha
  have y := div_pos (cpos z) hb
  have hc := cpos z
  refine ⟨div_pos (sqrt_pos.mpr y) (sqrt_pos.mpr x),?_⟩
  rw [div_pow,sq_sqrt y.le,sq_sqrt x.le];field_simp;ring

namespace Far
variable {a b : ℝ}
lemma jn (h : Far a b) : ∀ᶠ n in atTop, jump0 a b n ≠ 0 :=
  h.positive.mono fun _ ht => ht.2.2.2.1.ne'
lemma frJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (facR a b) (con 1) (con 1) (con 0) := by
  apply factorJet h.eps0 h.jumpSmall _ h.rowData.relative h.slow.1
  filter_upwards [h.positive,h.valid,(tendsto_add_atTop_nat 1).eventually h.valid] with n ht u v
  exact ⟨ht.2.2.2.1,u.1,v.1,scChange u.1 v.1⟩
lemma fsJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (facS a b) (con 1) (con 1) (con 0) := by
  apply factorJet h.eps0 h.jumpSmall _ h.colData.relative h.slow.2
  filter_upwards [h.positive,h.valid,(tendsto_add_atTop_nat 1).eventually h.valid] with n ht u v
  exact ⟨ht.2.2.2.1,u.2.1,v.2.1,scChange u.2.1 v.2.1⟩
lemma fxC (h : Far a b) : C0 (eps a b) (fx a b) (nx a b) :=
  (h.nxB.add (h.kSmall.zleft h.nyB)).dst fun _ => add_zero _
lemma fyC (h : Far a b) : C0 (eps a b) (fy a b) (ny a b) :=
  (h.nyB.sub (h.kSmall.zleft h.fxC)).dst fun _ => sub_zero _
lemma wxJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (wx a b) (fx a b) (nx a b)
      (fun t => 3*mu a*nx a b t*ny a b t) := by
  refine ⟨h.wxC,h.fxC,(h.rowData.mSlope.mul h.nyB).src ?_⟩
  filter_upwards [h.positive] with t ht
  have z := ht.2.1
  have q := ht.2.2.1
  rw [diffQ,diffQ,wx,fx,jump0,con];unfold mr; field_simp;ring
lemma wyJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (wy a b) (fy a b) (ny a b)
      (fun t => -(3*mu b*(ratio0 a b t*ny a b t)*nx a b t)) := by
  refine ⟨h.wyC,h.fyC,?_⟩
  have z := h.kSmall.zleft h.wxJet.slope
  apply ((h.colData.mSlope.mul h.wxC).neg.sub z).change
  · filter_upwards [h.positive] with t ht
    have z' := ht.2.1
    have q := ht.2.2.1
    rw [diffQ,diffQ,diffQ,wy,fy,jump0,con]
    unfold ms;field_simp;ring
  · exact Eventually.of_forall fun _ => sub_zero _
lemma txJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (tx a b) (fx a b) (nx a b)
      (fun t => 3*mu a*nx a b t*ny a b t) :=
  (h.wxJet.denom h.frJet h.eps0 one_ne_zero).change (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => div_one _) (Eventually.of_forall fun _ => div_one _)
    (Eventually.of_forall fun _ => by simp [con])
lemma tyJet (h : Far a b) :
    Jet (eps a b) (jump0 a b) (ty a b) (fy a b) (ny a b)
      (fun t => -(3*mu b*(ratio0 a b t*ny a b t)*nx a b t)) :=
  (h.wyJet.denom h.fsJet h.eps0 one_ne_zero).change (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => div_one _) (Eventually.of_forall fun _ => div_one _)
    (Eventually.of_forall fun _ => by simp [con])
lemma cosJet (h : Far a b) : Jet (eps a b) (k a b) (tx a b) (nx a b) (nx a b) (ny a b) := by
  have l := h.txJet.slower (s:=k a b) (Eventually.of_forall fun _ => rfl) h.jn h.sSmall
  refine ⟨l.left,h.nxB,(l.slope.add h.nyB).change ?_ (Eventually.of_forall fun _ => zero_add _)⟩
  filter_upwards [h.positive] with t ht
  have p := ht.2.2.1
  rw [diffQ,diffQ,fx];field_simp;ring
lemma sinJet (h : Far a b) :
    Jet (eps a b) (k a b) (ty a b) (ny a b) (ny a b) (fun t => -nx a b t) := by
  have l := h.tyJet.slower (s:=k a b) (Eventually.of_forall fun _ => rfl) h.jn h.sSmall
  refine ⟨l.left,h.nyB,(l.slope.sub h.fxC).change ?_ (Eventually.of_forall fun _ => zero_sub _)⟩
  filter_upwards [h.positive] with t ht
  have p := ht.2.2.1
  rw [diffQ,diffQ,fy];field_simp;ring
end Far


def block3 (k m n x y : ℝ) :=
  AltRM.cubic (polyA k m n) (polyE k m n) (polyF k m n) (polyG k m n) x y
abbrev Lock (e d f g a : SeqR) := Jet e d f g a (con 0)
namespace Jet
variable {e d f g a F G A : SeqR}
lemma lockMul (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t*F t) (fun t => g t*G t) (fun t => a t*A t) :=
  (h.mul l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockAdd (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t+F t) (fun t => g t+G t) (fun t => a t+A t) :=
  (h.add l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockSub (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t-F t) (fun t => g t-G t) (fun t => a t-A t) :=
  (h.sub l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockScale (h : Lock e d f g a) (c : ℝ) :
    Lock e d (fun t => c*f t) (fun t => c*g t) (fun t => c*a t) :=
  (h.scale c).lead (fun _ => rfl) (fun _ => mul_zero _)
lemma half (h : Lock e d f g a) :
    Lock e d (fun t => f t/2) (fun t => g t/2) (fun t => a t/2) :=
  (h.divC 2).lead (fun _ => rfl) (fun _ => zero_div _)
lemma lockSq (h : Lock e d f g a) :
    Lock e d (fun t => f t^2) (fun t => g t^2) (fun t => a t^2) :=
  (h.sq).lead (fun _ => rfl) (fun _ => mul_zero _)
lemma reduced (h : Lock e d f g a) (l : ∀ t, a t=A t) : Lock e d f g A :=
  h.lead l fun _ => rfl

variable {k K m M m₀ n N n₀ x X u v y Y w z : SeqR}

lemma coefs (he : Tendsto e atTop (𝓝 0))
    (hk : Lock e d k K (con 0)) (hm : Lock e d m M m₀) (hn : Lock e d n N n₀) :
    Lock e d (fun t => polyA (k t) (m t) (n t)) (fun t => polyA (K t) (M t) (N t))
      (fun t => n₀ t/6) ∧
    Lock e d (fun t => polyE (k t) (m t) (n t)) (fun t => polyE (K t) (M t) (N t)) (con 0) ∧
    Lock e d (fun t => polyF (k t) (m t) (n t)) (fun t => polyF (K t) (M t) (N t)) (con 0) ∧
    Lock e d (fun t => polyG (k t) (m t) (n t)) (fun t => polyG (K t) (M t) (N t))
      (fun t => -m₀ t/6) := by
  have den := (((cn e d 3).lockSub hk.lockSq).reduced (A:=con 3) fun _ => by norm_num [con])
  have a : Lock e d (fun t => polyA (k t) (m t) (n t)) (fun t => polyA (K t) (M t) (N t))
      (fun t => n₀ t/6) :=
    ((((hk.lockMul hm).half.lockAdd hn.half).denom den he (by norm_num))).lead
      (fun _ => by unfold con;ring) (fun _ => by simp [con])
  have negk : Lock e d (fun t => -k t) (fun t => -K t) (con 0) :=
    (hk.lockScale (-1)).change (Eventually.of_forall fun _ => neg_one_mul _)
      (Eventually.of_forall fun _ => neg_one_mul _) (Eventually.of_forall fun _ => mul_zero _)
      (Eventually.of_forall fun _ => rfl)
  have j := (((negk.lockMul hn).lockAdd hm.half).lockAdd (hk.lockMul hn).half)
  have g : Lock e d (fun t => polyG (k t) (m t) (n t)) (fun t => polyG (K t) (M t) (N t))
      (fun t => -m₀ t/6) := by
    apply ((j.lockScale (-1)).denom den he (by norm_num)).change
    · exact Eventually.of_forall fun _ => by simp [polyG,con]
    · exact Eventually.of_forall fun _ => by simp [polyG,con]
    · exact Eventually.of_forall fun _ => by unfold con;ring
    · exact Eventually.of_forall fun _ => by simp [con]
  refine ⟨a,?_,?_,g⟩
  · exact (((hm.half.lockAdd ((hk.lockScale 3).lockMul a)).lockAdd (g.lockScale 3)).half).reduced
      fun _ => by unfold con;ring
  · exact ((((a.lockScale 3).lockAdd ((hk.lockScale 3).lockMul g)).lockSub hn.half).half).reduced
      fun _ => by unfold con;ring

set_option maxHeartbeats 500000 in
lemma block (he : Tendsto e atTop (𝓝 0))
    (hk : Lock e d k K (con 0)) (hm : Lock e d m M m₀) (hn : Lock e d n N n₀)
    (hx : Jet e d x X u v) (hy : Jet e d y Y w z) :
    Jet e d (fun t => block3 (k t) (m t) (n t) (x t) (y t))
      (fun t => block3 (K t) (M t) (N t) (X t) (Y t))
      (fun t => (n₀ t*u t^3-m₀ t*w t^3)/6)
      (fun t => (n₀ t*u t^2*v t-m₀ t*w t^2*z t)/2) := by
  obtain ⟨a,b,c,g⟩ := coefs he hk hm hn
  exact ((((a.mul hx.cube).add ((b.mul hx.sq).mul hy)).add ((c.mul hx).mul hy.sq)).add (g.mul hy.cube)).lead
    (fun _ => by unfold con;ring) (fun _ => by unfold con;ring)

lemma circle (hx : Jet e d x u u w) (hy : Jet e d y w w (fun t => -u t))
    (hn : ∀ᶠ t in atTop, u t^2+w t^2=1) :
    Lock e d (fun t => x t^2+y t^2) (con 1) (con 1) := by
  have q := hx.sq.add hy.sq
  exact q.change (Eventually.of_forall fun _ => rfl) (by
    filter_upwards [hn] with t ht
    exact ht) hn (Eventually.of_forall fun _ => by unfold con;ring)
end Jet

end Restart
