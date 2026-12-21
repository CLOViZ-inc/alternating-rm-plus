import Bridge
noncomputable section
namespace Links
open Filter Topology Finset GlobalRM
variable {I J : Type} [Fintype I] [Fintype J]

-- Theorem 3. No shift is left in the payoff tested here.
theorem preBound (P : Play I J) (M : I → J → ℝ)
    (x : ℕ → I → ℝ) (y : ℕ → J → ℝ)
    (hread : ∀ t, read (P.P t) P.f = x t) (hx : ∀ t, ∑ i, x t i = 1)
    (hr : ∀ t i, P.r t i = (∑ j, M i j * y t j) - pay M (x t) (y t))
    (hs : ∀ t j, P.s t j = pay M (x (t+1)) (y t) - ∑ i, x (t+1) i * M i j)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (n : ℕ) (i : I) (j : J) (B : ℝ) (hb : ∀ t, |∑ k, x t k * M k j| ≤ B) :
    ∑ t ∈ range n, w t*((∑ l, M i l * y t l) - ∑ k, x t k * M k j) ≤
      w (n-1)*(P.P n i + P.Q n j + 2*B) := by
  have a := matrixShift P M x y hread hx hr hs w hw hm n i j
  have b := (abs_le.mp (shift_cost (fun t => ∑ k, x t k * M k j) w B hb hw hm n)).2
  have q := add_le_add a b
  rw [← sum_add_distrib] at q
  convert q using 1
  · apply sum_congr rfl
    intro t _
    ring
  · ring

theorem fixedBounded (P : Play I J) (M : I → J → ℝ)
    (x : ℕ → I → ℝ) (y : ℕ → J → ℝ)
    (hread : ∀ t, read (P.P t) P.f = x t) (hx : ∀ t, ∑ i, x t i = 1)
    (hr : ∀ t i, P.r t i = (∑ j, M i j * y t j) - pay M (x t) (y t))
    (hs : ∀ t j, P.s t j = pay M (x (t+1)) (y t) - ∑ i, x (t+1) i * M i j)
    (w W G : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (B C : ℝ) (hc : 0 ≤ C) (hb : ∀ j t, |∑ k, x t k * M k j| ≤ B)
    (h : ∀ᶠ n in atTop, 0 ≤ G n ∧ 0 < W n ∧ (n:ℝ)*w (n-1) ≤ 2*W n ∧
       (∀ i j, P.P n i + P.Q n j + 2*B ≤ C) ∧
       ∃ i j, W n * G n = ∑ t ∈ range n, w t*((∑ l, M i l * y t l) - ∑ k, x t k * M k j)) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * G n) atTop (𝓝 0) := by
  apply Bridge.endpoint
  left
  refine ⟨W,fun n => w (n-1),C,hc,?_⟩
  filter_upwards [h] with n hn
  rcases hn with ⟨hg,hw',ht,hu,i,j,hij⟩
  refine ⟨hg,?_,hw',ht⟩
  rw [hij]
  exact (preBound P M x y hread hx hr hs w hw hm n i j B (hb j)).trans
    (mul_le_mul_of_nonneg_left (hu i j) (hw _))

-- Lemma 4. An upper envelope for the increment before the integral correction.
theorem tangentStep (s t v R : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < R) :
    (t*s^2-s^3)*v^2/(2*R) ≤ -t*(s^2-t^2)*v^2/(4*R) := by
  have q : s^2*(t-s) + t*(s^2-t^2)/2 ≤ 0 := by
    nlinarith only [mul_nonneg (sq_nonneg (s-t)) (show 0 ≤ s+t/2 by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg q (show 0 ≤ v^2 * R by positivity)]

-- The lower block and first coordinate of A y = 0 (and likewise for Aᵀ x = 0).
omit [Fintype I] in
theorem uniqueTail (a b y m : ℝ) (ha : a ≠ 1) (v : I → ℝ)
    (hf : (1-a)*(y-b) = 0)
    (hl : ∀ i, -a*(y-b) + v i - (1-y)/m = 0) :
    y = b ∧ ∀ i, v i = (1-b)/m := by
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr (Ne.symm ha)))
  subst y
  exact ⟨rfl,fun i => by simpa using sub_eq_zero.mp (hl i)⟩

-- Scale updates in Lemmas 5 and 6. Include the mixed product.
theorem ratioUpdate (R S T U d : ℝ) (hs : 0 < S) (hu : S ≤ U)
    (hr : 0 ≤ R) (ht : R ≤ T) (hd : T-R ≤ d*R) (he : U-S ≤ d*S) :
    |T/U-R/S| ≤ d*(R/S) := by
  have hpos : 0 < U := hs.trans_le hu
  have hp : 0 ≤ d := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hu).trans he) hs
  rw [abs_le, ← mul_div_assoc, ← neg_div]
  constructor
  · rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀ hs hpos]
    nlinarith only [mul_le_mul_of_nonneg_left he hr, mul_le_mul_of_nonneg_right ht hs.le,
      mul_le_mul_of_nonneg_left hu (mul_nonneg hp hr)]
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hpos hs]
    nlinarith only [mul_le_mul_of_nonneg_right hd hs.le,
      mul_le_mul_of_nonneg_left hu (add_nonneg (mul_nonneg hp hr) hr)]
-- Theorem 1. Summation with arbitrary clipping. P and Q here are two
-- components on ONE side. Z is the unprojected cumulative difference.
theorem clipSpan (P Q g h Z : ℕ → ℝ) (hp : P 0 = 0) (hq : Q 0 = 0)
    (hr : ∀ t, P (t+1) = max 0 (P t + g t))
    (hs : ∀ t, Q (t+1) = max 0 (Q t + h t))
    (hd : ∀ t, Z (t+1) = Z t + (g t - h t))
    (B : ℝ) (n : ℕ) (hb : ∀ t ≤ n, |Z t| ≤ B) :
    |P n - Q n| ≤ 2*B := by
  have env : ∀ k ≤ n, |P k - Q k - Z k| ≤ B := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [hp,hq] using hb 0 (Nat.zero_le n)
    | succ k ih =>
      intro hk
      obtain ⟨l,u⟩ := abs_le.mp (ih ((Nat.le_succ k).trans hk))
      obtain ⟨l',u'⟩ := abs_le.mp (hb (k+1) hk)
      have hh := hd k
      rw [hr,hs,abs_le]
      rcases le_total 0 (P k+g k) with a|a <;>
        rcases le_total 0 (Q k+h k) with b|b <;>
        simp only [max_eq_left, max_eq_right, a, b] <;> constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (env n le_rfl)).1,(abs_le.mp (env n le_rfl)).2,
    (abs_le.mp (hb n le_rfl)).1,(abs_le.mp (hb n le_rfl)).2]

-- The two normalizations in the third update are distinguishable.
theorem thirdClip (s r : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hr : r^2 = 65) :
    0 < s*(8-r)/24 + 1/56 := by
  have h : r < 81/10 := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_left h hs,hs1]
end Links
end
#print axioms Links.preBound
#print axioms Links.fixedBounded
#print axioms Links.tangentStep
#print axioms Links.uniqueTail
#print axioms Links.ratioUpdate
#print axioms Links.clipSpan
#print axioms Links.thirdClip
