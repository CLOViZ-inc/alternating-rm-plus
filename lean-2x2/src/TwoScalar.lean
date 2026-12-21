import TwoOrbitScale
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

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
end Two
