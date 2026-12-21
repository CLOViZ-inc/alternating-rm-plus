import TwoTail
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM

lemma quadLimit {f g h x y : SeqR} {d : ℝ} (hf : Tendsto f atTop (𝓝 d))
    (hg : Tendsto g atTop (𝓝 d)) (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < x t ^ 2 + y t ^ 2) :
    Tendsto (fun t => (f t * x t^2 + g t * y t^2 + h t*x t*y t)/(x t^2 + y t^2)) atTop (𝓝 d) := by
  have lim := (((hf.sub_const d).abs).add (hg.sub_const d).abs).add hh.abs
  simp only [sub_self,abs_zero,zero_add] at lim
  have l := lim.const_sub d
  have r := lim.const_add d
  rw [sub_zero] at l
  rw [add_zero] at r
  have e : ∀ᶠ t in atTop, |(f t * x t^2 + g t * y t^2 + h t*x t*y t) /
      (x t^2 + y t^2) - d| ≤ |f t-d| + |g t-d| + |h t| := by
    filter_upwards [hp] with t ht
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    have xy : |x t * y t| ≤ x t^2+y t^2 := by
      rw [abs_le];constructor <;> nlinarith [sq_nonneg (x t+y t),sq_nonneg (x t-y t)]
    rw [show f t*x t^2+g t*y t^2+h t*x t*y t - (x t^2+y t^2)*d =
      (f t-d)*x t^2+(g t-d)*y t^2+h t*(x t*y t) by ring,add_mul,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg (x t))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg (y t))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _)
    · rw [abs_mul];exact mul_le_mul_of_nonneg_left xy (abs_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
  · filter_upwards [e] with t ht;linarith only [(abs_le.mp ht).1]
  · filter_upwards [e] with t ht;linarith only [(abs_le.mp ht).2]

lemma smallFactor {x y : SeqR} (hx : Tendsto x atTop (𝓝 0))
    (hy : ∀ t, |y t| ≤ 1) : Tendsto (fun t => x t * y t) atTop (𝓝 0) := by
  have e := hx.abs
  rw [abs_zero] at e
  have l := e.neg
  rw [neg_zero] at l
  have b (t : ℕ) := abs_le.mp (show |x t * y t| ≤ |x t| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hy t))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (Eventually.of_forall fun t => (b t).1) (Eventually.of_forall fun t => (b t).2)

def cubicX (a b : ℝ) (t : ℕ) :=
  bx (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
def cubicY (a b : ℝ) (t : ℕ) :=
  byc (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
namespace Far
variable {a b : ℝ}
lemma ub (h : Far a b) (t : ℕ) : |U a b t| ≤ 1 := by
  have x : 0 ≤ X (normal a b) t ∧ X (normal a b) t ≤ 1 := in01 (stateX _ _)
  rw [U,abs_le];constructor <;> linarith [h.op.1,h.op.2.1]
lemma vb (h : Far a b) (t : ℕ) : |V a b t| ≤ 1 := by
  have y : 0 ≤ Y (normal a b) t ∧ Y (normal a b) t ≤ 1 := in01 (stateY _ _)
  rw [V,abs_le];constructor <;> linarith [h.op.2.2.1,h.op.2.2.2.1]
lemma uvb (h : Far a b) (t : ℕ) : |U a b t * V a b t| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (h.ub _) (abs_nonneg _) (h.vb _)
lemma ku0 (h : Far a b) : Tendsto (fun t => k a b t * u a b t) atTop (𝓝 0) := by
  have l := smallFactor h.q0 h.ub
  apply l.congr'
  filter_upwards [h.valid] with t ht
  rw [k,mul_comm (p a b t),mul_assoc,ht.2.2.2.2.2.1]
lemma kv0 (h : Far a b) : Tendsto (fun t => k a b t * v a b t) atTop (𝓝 0) := by
  have l := smallFactor h.p0 h.vb
  apply l.congr'
  filter_upwards [h.valid] with t ht
  rw [k,mul_assoc,ht.2.2.2.2.2.2]
lemma vanishCubic (h : Far a b) :
    Tendsto (cubicX a b) atTop (𝓝 0) ∧ Tendsto (cubicY a b) atTop (𝓝 0) := by
  have a' := h.k0
  have b' := h.p0.const_mul (mu a)
  have c' := h.q0.const_mul (mu b)
  have den := (tendsto_const_nhds (x:=(3:ℝ))).sub (a'.pow 2)
  have nn : (3:ℝ)-0^2 ≠ 0 := by norm_num
  have hA := (((a'.mul b').div_const 2).add (c'.div_const 2)).div den nn
  have hG := ((((a'.neg.mul c').add (b'.div_const 2)).add ((a'.mul c').div_const 2)).neg).div den nn
  have hE := (((b'.div_const 2).add ((a'.const_mul 3).mul hA)).add (hG.const_mul 3)).div_const 2
  have hF := (((hA.const_mul 3).add ((a'.const_mul 3).mul hG)).sub (c'.div_const 2)).div_const 2
  have f := (hA.mul h.ku0).add (hE.mul h.kv0)
  have g := (hF.mul h.ku0).add (hG.mul h.kv0)
  simp only [mul_zero,add_zero] at f g
  constructor
  · apply f.congr;intro t; simp only [Pi.div_apply,cubicX,bx,polyA,polyE,polyG];ring
  · apply g.congr;intro t; simp only [Pi.div_apply,cubicY,byc,polyA,polyF,polyG];ring
end Far
namespace Tail
variable {a b : ℝ}
lemma smallCubic (h : Tail a b) :
    Tendsto (jx a b) atTop (𝓝 (1/2)) ∧ Tendsto (jy a b) atTop (𝓝 (1/2)) := by
  have f := (hcoeffLimit h.hx).add h.vanishCubic.1
  have g := (hcoeffLimit h.hy).add h.vanishCubic.2
  rw [add_zero] at f g
  exact ⟨f,g⟩
lemma relativeJ (h : Tail a b) : Tendsto (fun t => J a b t/radius2 a b t) atTop (𝓝 (1/2)) := by
  have he := h.k0.div_const 2
  rw [zero_div] at he
  apply (quadLimit (x:=u a b) (y:=v a b) h.smallCubic.1 h.smallCubic.2 he
    (h.valid.mono fun _ t => t.2.2.2.2.1)).congr'
  filter_upwards [h.valid] with t ht
  rw [jExact h.op t ht.1 ht.2.1,radius2]
  ring
end Tail
end Two
