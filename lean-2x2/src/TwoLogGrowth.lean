import TwoGlobalStep
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
lemma logLower (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) (hg : y ≤ 2*x) :
    (y-x)/x ≤ 2*(log y-log x) := by
  have hp := hx.trans_le hy
  have e := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at e
  have g : (y-x)/x ≤ 2*((y-x)/y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx hp]
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hy)]
  rw [sub_div y x y,div_self hp.ne'] at g
  linarith
lemma twoScale {u x y D W : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (hd : u ≤ 2*D) (h : y ≤ 21*x) (e : D/y ≤ 2*W) : u/x ≤ 84*W := by
  have g : u/x ≤ 21*(u/y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
    linarith only [mul_le_mul_of_nonneg_left h hu]
  linarith only [g,e,div_le_div_of_nonneg_right hd hy.le,show 2*D/y=2*(D/y) by ring]

namespace Far
variable {a b : ℝ}
lemma logStepBound (h : Far a b) : ∀ᶠ n in atTop,
    inc (gEnergy a b) n ≤ 504000*logStep (L a b) n := by
  let A := normal a b
  filter_upwards [h.globalStep,h.balanced,h.hl.eventually (eventually_ge_atTop 8)] with n z t l
  have g := logLower _ _ (show 0 < L a b n by linarith only [l]) (strictL h.op n).le
    (by have y := stepCap a b h.op n;unfold inc at y;linarith only [l,y])
  have u : 0 ≤ inc (total A) n := sub_nonneg.mpr (totalMono _ (Nat.le_succ n))
  have f := (compareInc a b h.op n).1
  have r : L a b n ≤ 21*R A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.2.1])
  have s : L a b n ≤ 21*S A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.1])
  have lt : 0 < L a b n := by linarith
  change inc (L a b) n/L a b n ≤ 2*logStep (L a b) n at g
  linarith only [z,twoScale u t.1 lt f r g,twoScale u t.2.1 lt f s g]
lemma energyBound (h : Far a b) : ∃ C : ℝ, ∀ᶠ n in atTop,
    H a b n ≤ C+504000*log (L a b n) := by
  obtain ⟨B,hb⟩ := increments (fun t => 504000*log (L a b t)-gEnergy a b t) (by
    filter_upwards [h.logStepBound] with t ht
    unfold inc logStep at ht; linarith only [ht])
  refine ⟨4480-B,?_⟩
  filter_upwards [hb,h.corrBound] with t ht hv
  unfold gEnergy at ht
  linarith only [ht,(abs_le.mp hv).1]
theorem logGrowth (h : Far a b) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    L a b n*(U a b n^2+V a b n^2) ≤ K*(1+log (L a b n)) := by
  obtain ⟨C,hc⟩ := h.energyBound
  refine ⟨42*(|C|+504001),by positivity,?_⟩
  filter_upwards [h.balanced,hc,h.hl.eventually (eventually_ge_atTop 1)] with n t ht l
  let A := normal a b
  have r : L a b n ≤ 21*R A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.2.1])
  have s : L a b n ≤ 21*S A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.1])
  have f : R A n*U a b n^2 ≤ 2*loss a (P A n) :=
    (lossBounds _ _ ⟨h.op.1,h.op.2.1⟩ (posP A n)).1
  have g : S A n*V a b n^2 ≤ 2*loss b (Q A n) :=
    (lossBounds _ _ ⟨h.op.2.2.1,h.op.2.2.2.1⟩ (posQ A n)).1
  unfold H at ht
  linarith only [f,g,mul_le_mul_of_nonneg_right r (sq_nonneg (U a b n)),
    mul_le_mul_of_nonneg_right s (sq_nonneg (V a b n)),ht,(abs_le.mp (h.uvb n)).1,
    le_abs_self C,log_nonneg l,mul_nonneg (abs_nonneg C) (log_nonneg l)]
end Far

lemma smallSq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1/4:ℝ)))^2 = (√x)⁻¹ := by
  rw [← rpow_mul_natCast hx.le,Real.sqrt_eq_rpow,← Real.rpow_neg hx.le]
  norm_num
lemma logToSmall {x y C : ℝ} (hx : 1 ≤ x) (hc : 0 < C)
    (h : x*y^2 ≤ C*(1+log x)) : |y| ≤ √(2*C)*x^(-(1/4:ℝ)) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have l := Real.log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at l
  have z : x*y^2 ≤ 2*C*√x := h.trans (by linarith only [mul_le_mul_of_nonneg_left l hc.le,hc])
  have g : 0 ≤ √(2*C)*x^(-(1/4:ℝ)) := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) g).mp
  rw [sq_abs,mul_pow,smallSq hp,sq_sqrt (by positivity : 0 ≤ 2*C)]
  apply le_of_mul_le_mul_left _ hp
  apply z.trans_eq
  have t := sqrt_pos.mpr hp
  rw [← mul_assoc,← div_eq_mul_inv,eq_div_iff t.ne',mul_assoc,← sq,sq_sqrt hp.le,mul_comm]

def SmallDev (a b : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
  |U a b t| ≤ C * small (L a b) t ∧ |V a b t| ≤ C * small (L a b) t

lemma Far.smallDev {a b : ℝ} (h : Far a b) : SmallDev a b := by
  obtain ⟨C,hc,he⟩ := h.logGrowth
  refine ⟨√(2*C),by positivity,?_⟩
  filter_upwards [he,h.hl.eventually (eventually_ge_atTop 1)] with t g e
  have u : 0 ≤ L a b t := by linarith
  exact ⟨logToSmall e hc ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) u).trans g),
    logToSmall e hc ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) u).trans g)⟩

theorem Far.actual {a b : ℝ} (h : Far a b) : Tail a b := by
  obtain ⟨C,_,he⟩ := h.smallDev
  have e := (smallLimit h.hl).const_mul C
  rw [mul_zero] at e
  have l := e.neg
  rw [neg_zero] at l
  have f : Tendsto (U a b) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (he.mono fun _ z => (abs_le.mp z.1).1) (he.mono fun _ z => (abs_le.mp z.1).2)
  have g : Tendsto (V a b) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (he.mono fun _ z => (abs_le.mp z.2).1) (he.mono fun _ z => (abs_le.mp z.2).2)
  exact ⟨h,by simpa [U] using f.add_const a,by simpa [V] using g.add_const b⟩
end Two
#print axioms Two.Far.logGrowth
#print axioms Two.Far.actual
