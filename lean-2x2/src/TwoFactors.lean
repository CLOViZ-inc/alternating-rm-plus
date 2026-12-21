import TwoScalar
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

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
end Two
