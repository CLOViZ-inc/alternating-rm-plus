import TwoFourth
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

lemma fromGrowth {r f g : SeqR} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto g atTop (𝓝 a)) (h : ∀ᶠ t in atTop, g t * f t ^ 2 ≤ r t ^ 2) :
    O r 1 f := by
  have u := half_pos ha
  refine ⟨√((a/2)⁻¹),by positivity,?_⟩
  filter_upwards [h,(tendsto_order.1 hg).1 _ (half_lt_self ha)] with t ht he
  have q : f t^2 ≤ (a/2)⁻¹ * r t^2 :=
    (le_inv_mul_iff₀ u).mpr ((mul_le_mul_of_nonneg_right he.le (sq_nonneg _)).trans ht)
  have l := Real.sqrt_le_sqrt q
  rwa [Real.sqrt_mul (inv_nonneg.mpr u.le),sqrt_sq_eq_abs,sqrt_sq_eq_abs,← pow_one |r t|] at l

def rootInc (a b : ℝ) (t : ℕ) := √(inc (L a b) t)
lemma rootSq (a b : ℝ) (t : ℕ) : rootInc a b t^2 = inc (L a b) t :=
  sq_sqrt (sub_nonneg.mpr (Lmono _ _ (Nat.le_succ _)))

namespace Box
variable {a b d e : ℝ}
lemma control (h : Box a b d e) : O (rootInc a b) 2 (radius2 a b) := by
  let A := normal a b
  have ir (t : ℕ) := mul_nonneg (radpos a).le (sub_nonneg.mpr (Rp A t).1)
  have is' (t : ℕ) := mul_nonneg (radpos b).le (sub_nonneg.mpr (Sp A t).1)
  have hv : O (rootInc a b) 1 (V a b) := by
    apply fromGrowth (mul_pos (radpos a) (div_pos (fpos a) (add_pos h.row.pos h.row.pos)))
      (h.row.gLim.const_mul (radial a))
    filter_upwards [h.row.grow] with t g
    rw [rootSq,mul_assoc,← g]
    unfold inc L;linarith only [is' t]
  have hu' : O (rootInc a b) 1 (fun t => -U a b (t+1)) := by
    apply fromGrowth (mul_pos (radpos b) (div_pos (fpos b) (add_pos h.col.pos h.col.pos)))
      (h.col.gLim.const_mul (radial b))
    filter_upwards [h.col.grow] with t g
    rw [rootSq,mul_assoc,← g]
    unfold inc L;linarith only [ir t]
  have hu : O (rootInc a b) 1 (U a b) := by
    apply (hu'.neg.sub ((O.bd h.row.jLim).mul hv)).congr
    filter_upwards [h.row.jump] with t g
    unfold inc at g;unfold U;linarith only [g]
  have hx := hu.div h.row.scLim (sqrt_pos.mpr (div_pos (cpos _) h.row.pos)).ne'
  have hy := hv.div h.col.scLim (sqrt_pos.mpr (div_pos (cpos _) h.col.pos)).ne'
  exact hx.sq.add hy.sq

lemma localEstimate (h : Box a b d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, J a b n - J a b (n+1) ≤
      C * radius2 a b n * inc (L a b) n := by
  obtain ⟨A,ha,hi⟩ := h.fourth
  obtain ⟨B,hb,hb'⟩ := h.control
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [hi,hb'] with n u v
  rw [sq_abs,rootSq] at v
  have l := (le_abs_self _).trans v
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,radSq] at u
  have hr : 0 ≤ radius2 a b n := by rw [← radSq]; positivity
  have hi' := (neg_le_abs _).trans u
  unfold inc at hi'
  linarith only [hi',mul_le_mul_of_nonneg_left l (mul_nonneg ha.le hr)]
end Box

theorem lossBound {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    LocalLoss a b := by
  intro hb
  obtain ⟨d,e,h⟩ := boxOfBound ho hn hb
  exact h.localEstimate

theorem escape {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    ¬ Bounded (normal a b) := unboundedOfLocal ho hn (lossBound ho hn)

theorem growth {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    Tendsto (R (normal a b)) atTop atTop ∧ Tendsto (S (normal a b)) atTop atTop ∧
    Tendsto (L a b) atTop atTop := by
  have hh := escape ho hn
  obtain ⟨r,s⟩ := divergent _ hh
  refine ⟨r,s,(Lmono _ _).tendsto_atTop_atTop ?_⟩
  intro C
  by_contra! h
  exact hh ⟨2*C,fun n => (compare _ _ ho n).1.trans (by gcongr;exact (h n).le)⟩
end Two
#print axioms Two.growth
