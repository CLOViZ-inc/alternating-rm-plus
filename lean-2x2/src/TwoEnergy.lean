import TwoStrict
noncomputable section
namespace Two
open Orbit GlobalRM Real Filter Topology

def projection (a : ℝ) (p : Vec) := a*p true+(1-a)*p false
def loss (a : ℝ) (p : Vec) := radial a * len p - projection a p
def excess (p : Vec) (w : ℝ) (i : Bool) :=
  upd p w i - p i - (index i - mix p true)*w
def err (p : Vec) (w : ℝ) (a : ℝ) := projection a (excess p w)
def H (a b : ℝ) (t : ℕ) :=
  loss a (P (normal a b) t)+loss b (Q (normal a b) t)+ U a b t*V a b t/2
def cut (a b : ℝ) (t : ℕ) :=
  err (P (normal a b) t) (V a b t) a + err (Q (normal a b) t) (-U a b (t+1)) b

lemma excessNN (p : Vec) (w : ℝ) (i : Bool) : 0 ≤ excess p w i := by
  apply sub_nonneg.mpr
  rw [le_sub_iff_add_le']
  exact le_max_right _ _
lemma projNN (a : ℝ) (p : Vec) (h : 0 < a ∧ a < 1) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ projection a p :=
  add_nonneg (mul_nonneg h.1.le (hp _)) (mul_nonneg (sub_nonneg.mpr h.2.le) (hp _))
lemma cutNN {a b : ℝ} (h : OpenPair a b) (t : ℕ) : 0 ≤ cut a b t :=
  add_nonneg (projNN _ _ ⟨h.1,h.2.1⟩ (excessNN _ _))
    (projNN _ _ ⟨h.2.2.1,h.2.2.2.1⟩ (excessNN _ _))

lemma projStep (a : ℝ) (p : Vec) (w : ℝ) :
    projection a (upd p w) - projection a p =
      (a - mix p true)*w + err p w a := by
  simp only [err,projection,excess,index,if_true,Bool.false_eq_true,if_false]
  ring

theorem energyStep (a b : ℝ) (t : ℕ) :
    inc (H a b) t = inc (L a b) t -
      (dx (normal a b) t + dy (normal a b) t)/2 - cut a b t := by
  let A := normal a b
  have e₁ : projection a (P A (t+1))-projection a (P A t) =
      (a-X A t)*V a b t + err (P A t) (V a b t) a := by
    rw [p_step,formulaD]
    exact projStep _ _ _
  have e₂ : projection b (Q A (t+1))-projection b (Q A t) =
      (b-Y A t)*(-U a b (t+1)) + err (Q A t) (-U a b (t+1)) b := by
    rw [q_step,formulaE,U,neg_sub]
    exact projStep _ _ _
  unfold inc H loss L R S cut dx dy
  rw [formulaD,formulaE]
  unfold U V at *
  unfold A at e₁ e₂
  linarith only [e₁,e₂]

lemma determinant (a : ℝ) (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    loss a p * (radial a * len p + projection a p) =
      (p true+p false)^2*(mix p true-a)^2 := by
  rw [loss,mul_comm (radial a*len p-projection a p),← sq_sub_sq, mul_pow, lenSq,radsq, AltRM.f, ← mul_pow, mul_sub,
    ← (decomp p hp).1,projection]
  ring

theorem lossBounds (a : ℝ) (p : Vec) (ha : 0 < a ∧ a < 1) (hp : ∀ i, 0 ≤ p i) :
    len p * (mix p true-a)^2 ≤ 2*loss a p ∧
      loss a p ≤ 4*len p * (mix p true-a)^2 := by
  have hp0 := projNN a p ha hp
  have hn := lenNN p
  have hsum := len_le _ hp
  have h := determinant a p hp
  have hs : (p true+p false)^2 ≤ 2*len p^2 := by
    rw [lenSq];nlinarith only [sq_nonneg (p true-p false)]
  have hl : len p^2 ≤ (p true+p false)^2 := pow_le_pow_left₀ hn hsum _
  have e : projection a p ≤ len p := by
    unfold projection
    nlinarith only [mul_le_mul_of_nonneg_left (comp_le p true) ha.1.le,
      mul_le_mul_of_nonneg_left (comp_le p false) (sub_nonneg.mpr ha.2.le)]
  rcases hn.eq_or_lt with h0|h0
  · have ez : projection a p = 0 := by linarith
    simp [loss,← h0,ez]
  have g : len p / 2 ≤ radial a*len p+projection a p := by
    nlinarith only [mul_le_mul_of_nonneg_right (radialBounds a ha).1 hn,hp0]
  have u : radial a*len p+projection a p ≤ 2*len p := by
    nlinarith only [mul_le_mul_of_nonneg_right (radialBounds a ha).2 hn,e]
  have hpos : 0 ≤ loss a p := nonneg_of_mul_nonneg_left
    (h.symm ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  constructor
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg (mix p true-a)),
      mul_le_mul_of_nonneg_left u hpos]
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg (mix p true-a)),
      mul_le_mul_of_nonneg_left g hpos]
end Two
#print axioms Two.energyStep
#print axioms Two.lossBounds
