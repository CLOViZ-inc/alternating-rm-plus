import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact algebra for alternating RM+. The checks below are local statements
and conditional bridges, not a formalization of the full asymptotic theorem.
Tested with Lean and mathlib v4.19.0. -/
namespace AltRM
noncomputable section
def f (x : ℝ) := x^2 + (1-x)^2
def prob (p q : ℝ) := if p+q=0 then (1:ℝ)/2 else p/(p+q)
def update (p q w : ℝ) : ℝ × ℝ :=
  (max 0 (p+(1-prob p q)*w), max 0 (q-prob p q*w))
def step (z : (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ) :=
  let (p,q) := z.1
  let (s,t) := z.2
  let y := prob s t
  let h := update p q (y-b)
  (h, update s t (a-prob h.1 h.2))

theorem initial :
    let z := step ((0,0),(0,0)) (1/4) (1/4)
    let w := step z (1/4) (1/4)
    z = ((1/8,0),(0,3/8)) ∧ w = ((1/8,1/4),(0,3/8)) ∧
    step w (1/4) (1/4) = ((0,1/3),(1/4,3/8)) := by
  norm_num [step,update,prob,max_def]

theorem margin (R S : ℝ) (hr : 1/3 ≤ R) (hs : 1/3 ≤ S) :
    f (1/4)^3 * f (1/4)^3 < 9 * (R^2*S^2) := by
  unfold f
  have h : (1:ℝ)/9 ≤ R*S := by nlinarith
  nlinarith [sq_nonneg (R*S-1/9)]

theorem posPart (r g : ℝ) (hr : 0 ≤ r) :
    let t := max 0 (r+g)
    t*(t-r-g)=0 ∧ 0 ≤ r*(t-r-g) := by
  dsimp
  rcases le_total 0 (r+g) with h|h
  · rw [max_eq_right h]; constructor <;> nlinarith
  · rw [max_eq_left h]; exact ⟨by ring, mul_nonneg hr (by linarith)⟩

-- m is the sum of the old regrets, M the new sum.
theorem clip_bridge (x w m : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) (hm : 0 ≤ m) :
    let p := m*x
    let q := m*(1-x)
    let P := max 0 (p+(1-x)*w)
    let Q := max 0 (q-x*w)
    let d := P^2+Q^2-p^2-q^2
    let z := w*(P-x*(P+Q))
    0 ≤ z ∧ z ≤ d ∧ d ≤ 2*z := by
  intro p q P Q d z
  have h := posPart p ((1-x)*w) (mul_nonneg hm hx)
  have i := posPart q (-(x*w)) (mul_nonneg hm (by linarith))
  simp only [← sub_eq_add_neg] at i
  have hp : P*(P-p-(1-x)*w) = 0 ∧ 0 ≤ p*(P-p-(1-x)*w) := h
  have hq : Q*(Q-q- -(x*w)) = 0 ∧ 0 ≤ q*(Q-q- -(x*w)) := i
  have hz : p*((1-x)*w) + q*(-(x*w)) = 0 := by unfold p q; ring
  have l : z ≤ d := by unfold z d; linarith only [hp.1,hp.2,hq.1,hq.2,hz]
  have u : d ≤ 2*z := by
    unfold z d
    linarith only [hp.1,hq.1,sq_nonneg (P-p),sq_nonneg (Q-q)]
  exact ⟨by linarith,l,u⟩

theorem norm_identity (m x w : ℝ) :
    (m*x+(1-x)*w)^2 + (m*(1-x)-x*w)^2 = (m*x)^2+(m*(1-x))^2+f x*w^2 := by
  unfold f; ring
theorem prob_identity (m x w : ℝ) :
    (m*x+(1-x)*w) - x*(m+(1-2*x)*w) = f x*w := by unfold f; ring

theorem exchange (u v U V : ℝ) :
    v*(U-u) - U*(v-V) = U*V-u*v := by ring

-- Quadratic energy and the cubic homological equation in (W,V) coordinates.
def quad (k x y : ℝ) := (x^2+y^2+k*x*y)/2
def cubic (a b c d x y : ℝ) := a*x^3+b*x^2*y+c*x*y^2+d*y^3
theorem invariant (k x y : ℝ) :
    quad k x (y-k*x) = quad k (x-k*y) y := by unfold quad; ring

theorem homological (k a b c d : ℝ) (h : 3-k^2 ≠ 0) :
    ∃ A B C D : ℝ, ∀ x y : ℝ,
      cubic A B C D x (y-k*x) - cubic A B C D (x-k*y) y =
        k*cubic a b c d x y := by
  let A := (2*d+k*c+b)/(3-k^2)
  let D := -(2*a+c+k*b)/(3-k^2)
  refine ⟨A,(c+3*k*A+3*D)/2,(3*A+3*k*D-b)/2,D,?_⟩
  intro x y
  unfold cubic A D
  field_simp
  ring

theorem imbalance (p q v w : ℝ) :
    (p^2+q^2)*(v^2+w^2) = 2*(p^2*v^2+q^2*w^2) - (p^2-q^2)*(v^2-w^2) := by ring

-- Global upper drift via a tangent at s0. Here s and s0 are positive square roots.
theorem tangent (s s0 : ℝ) (h : 0 ≤ s) (h0 : 0 ≤ s0) :
    s^2*(s0-s) ≤ -s0/2*(s^2-s0^2) := by
  nlinarith only [mul_nonneg (sq_nonneg (s-s0)) (show 0 ≤ s+s0/2 by linarith)]

-- Algebra for the two small-parameter orders.
theorem taylor_coeffs (m n z : ℝ) :
    let g := 1+2*m*z+2*n*z^2
    g*(1-(1+m*z+(n-m^2/2)*z^2)) =
    -m*z-(n+3*m^2/2)*z^2 + (m^3-4*m*n)*z^3+(n*m^2-2*n^2)*z^4 := by
  dsimp; ring

theorem exponent (a : ℝ) :
    (1/(f a)+3/2*((2*a-1)/(f a))^2)*(f a)^2/2 = 2*f a-3/4 := by
  have hp : 0 < f a := by unfold f; nlinarith [sq_nonneg (a-1/2)]
  field_simp
  unfold f
  ring

-- D = V∂U - U∂V. The first pair are the x,y derivatives of the leading cubic.
theorem cancel3 (m n x y : ℝ) :
    -(m*x*y^2+n*y*x^2)/2 + (n*x^2/2)*y - (-m*y^2/2)*x = 0 := by ring
theorem cross4 (m n x y : ℝ) :
    n*x^2/2*(3*m*x*y) + (-m*y^2/2)*(-3*n*x*y) =
      3/2*m*n*x*y*(x^2+y^2) := by ring

theorem angular (A B C x y : ℝ) :
    let r := x^2+y^2
    let dx := A*y^3/4 - 3*B*x^2*y/4 + 3*C*x*r + 3*C*x^3
    let dy := 3*A*x*y^2/4 - B*x^3/4 + 3*C*x^2*y
    y*dx - x*dy =
     -(A+B)*x^2*y^2 + (A*y^2+B*x^2)*r/4 + 3*C*x*y*r := by
  dsimp; ring

theorem fixed_rate :
    let α := 2*f (1/4)-3/4
    α = 1/2 ∧ 1/(3+α+α) = 1/4 ∧ 2*(1:ℝ)/4/(1+1/4) = 2/5 := by
  norm_num [f]

-- Abstract contradiction excluding bounded norms.
-- E is squared amplitude, F the corrected local energy, M the squared norm sum.
-- Constants apply on a tail. No infinite-product estimate is assumed.
theorem escape (E F M : ℕ → ℝ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (hM : Monotone M)
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < F n ∧ F n ≤ C*E n ∧
      c*E n ≤ M (n+1)-M n ∧ F n-F (n+1) ≤ C*E n*F n) :
    ¬ BddAbove (Set.range M) := by
  intro hb
  obtain ⟨n₀,h⟩ := h
  let L := sSup (Set.range M)
  have hu (n : ℕ) : M n ≤ L := le_csSup hb (Set.mem_range_self n)
  have near (ε : ℝ) (hε : 0 < ε) : ∃ n, L-ε < M n := by
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty M)
      (show L-ε < sSup (Set.range M) by change L-ε < L; linarith)
    exact ⟨n,hn⟩
  obtain ⟨i,hi⟩ := near (c/(2*C)) (by positivity)
  let N := max n₀ i
  have hN : n₀ ≤ N := le_max_left _ _
  have ht (n : ℕ) (hn : N ≤ n) : C*(M n-M N) < c/2 := by
    have hs : L-M N < c/(2*C) := by linarith [hM (show i ≤ N from le_max_right _ _)]
    have := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hs
    nlinarith [mul_le_mul_of_nonneg_left (hu n) hC.le]
  have hf := (h N hN).1
  have lower (n : ℕ) (hn : N ≤ n) :
      (c-C*(M n-M N))*F N ≤ c*F n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨hp,he,hm,hd⟩ := h n (hN.trans hn)
      have hstep : c*(F n-F (n+1)) ≤ C*(M (n+1)-M n)*F n := by
        nlinarith only [mul_le_mul_of_nonneg_left hd hc.le,
          mul_le_mul_of_nonneg_right hm (mul_nonneg hC.le hp.le)]
      rcases le_total (F n) (F N) with hfn|hfn
      · nlinarith only [hstep,ih,mul_le_mul_of_nonneg_left hfn
          (mul_nonneg hC.le (sub_nonneg.mpr (hM (Nat.le_succ n))))]
      · have hs : 0 ≤ c-C*(M (n+1)-M n) := by
          nlinarith [ht (n+1) (Nat.le.step hn),mul_le_mul_of_nonneg_left (hM hn) hC.le]
        nlinarith only [hstep,mul_le_mul_of_nonneg_left hfn hs,
          mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (hM hn))) hf.le]
  obtain ⟨j,hj⟩ := near (c*F N/(2*C)) (by positivity)
  let n := max N j
  have hn : N ≤ n := le_max_left _ _
  obtain ⟨_,he,hm,_⟩ := h n (hN.trans hn)
  have hsmall : M (n+1)-M n < c*F N/(2*C) := by
    linarith [hu (n+1),hM (show j ≤ n from le_max_right _ _)]
  have := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hsmall
  nlinarith only [this,mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left hm hC.le,lower n hn,
    mul_lt_mul_of_pos_right (ht n hn) hf]

-- Exact increment used before Taylor expansion, including the clipping costs.
theorem energy_step (a b x y X Y r s R S e₁ e₂ e₃ e₄ : ℝ) :
    let v := y-b
    let U := X-a
    let row := a*((1-x)*v+e₁)+(1-a)*(-x*v+e₂)
    let col := b*(-(1-y)*U+e₃)+(1-b)*(y*U+e₄)
    r*R+s*S-row-col+(U*(Y-b)-(x-a)*v)/2 =
       r*R+s*S-(v*(X-x)+U*(y-Y))/2 -
          (a*e₁+(1-a)*e₂+b*e₃+(1-b)*e₄) := by dsimp; ring

theorem quadratic_lower (k x y : ℝ) (hk : 0 ≤ k) :
    (2-k)*(x^2+y^2)/4 ≤ quad k x y := by
  unfold quad
  nlinarith only [mul_nonneg hk (sq_nonneg (x+y))]

-- P3 at arbitrary k, with m = m_a*p and n = m_b*q.
theorem cubic_target (k m n U V : ℝ) :
    let X := U+k*V;
    -(V^2*(-m*U-k*m*V)+X^2*(-n*V+k*n*X))/2 =
      cubic (-k*n/2) (n/2) (m/2) 0 X V := by unfold cubic; dsimp; ring

-- Multiplicative barrier for the last local interval, with reset outside it.
-- Turns the local bound on log differences into a polynomial barrier.
theorem barrier (F L : ℕ → ℝ) (K c : ℝ)
    (h₀ : c ≤ F 0 * (L 0)^K)
    (h : ∀ t, c ≤ F (t+1) * (L (t+1))^K ∨
      (0 < L t ∧ 0 < L (t+1) ∧ 0 < F t ∧ 0 < F (t+1) ∧
      Real.log (F t) - Real.log (F (t+1)) ≤
        K * (Real.log (L (t+1)) - Real.log (L t)))) :
    ∀ t, c ≤ F t * (L t)^K := by
  intro t
  induction t with
  | zero => exact h₀
  | succ t ih =>
    rcases h t with hd | ⟨hl,hl',hf,hf',hs⟩
    · exact hd
    · apply le_trans ih
      apply (Real.log_le_log_iff (mul_pos hf (Real.rpow_pos_of_pos hl K))
        (mul_pos hf' (Real.rpow_pos_of_pos hl' K))).mp
      rw [Real.log_mul hf.ne' (Real.rpow_pos_of_pos hl K).ne',
          Real.log_mul hf'.ne' (Real.rpow_pos_of_pos hl' K).ne',
          Real.log_rpow hl, Real.log_rpow hl']
      linarith

-- No asymptotic assumption on L. The premise is a lower bound on its increments.
theorem growth (L : ℕ → ℝ) (K c : ℝ) (hk : 0 ≤ K)
    (hl : ∀ t, 0 < L t) (hm : Monotone L)
    (h : ∀ t, c ≤ (L (t+1)-L t)*(L t)^(K+2)) :
    ∀ t, t * c ≤ (L t)^(K+3) := by
  intro t
  induction t with
  | zero => simpa using (Real.rpow_pos_of_pos (hl 0) (K+3)).le
  | succ t ih =>
    have m := Real.rpow_le_rpow (hl t).le (hm (Nat.le_succ t))
      (show 0 ≤ K+2 by linarith)
    have id (i : ℕ) : (L i)^(K+3) = L i * (L i)^(K+2) := by
      rw [show K+3=1+(K+2) by ring, Real.rpow_add (hl i), Real.rpow_one]
    rw [id] at ih ⊢
    rw [Nat.cast_succ]
    nlinarith only [ih,h t,mul_le_mul_of_nonneg_left m (hl (t+1)).le]

-- Weighted partial summation, using indices 0,...,n-1 with weights 1,...,n.
theorem abel (Z : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)+1)*(Z (i+1)-Z i)) =
      n*Z n - ∑ i ∈ Finset.range n, Z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

end
end AltRM
#print axioms AltRM.initial
#print axioms AltRM.margin
#print axioms AltRM.posPart
#print axioms AltRM.clip_bridge
#print axioms AltRM.norm_identity
#print axioms AltRM.prob_identity
#print axioms AltRM.exchange
#print axioms AltRM.invariant
#print axioms AltRM.homological
#print axioms AltRM.imbalance
#print axioms AltRM.tangent
#print axioms AltRM.taylor_coeffs
#print axioms AltRM.exponent
#print axioms AltRM.cancel3
#print axioms AltRM.cross4
#print axioms AltRM.angular
#print axioms AltRM.fixed_rate
#print axioms AltRM.escape
#print axioms AltRM.energy_step
#print axioms AltRM.quadratic_lower
#print axioms AltRM.cubic_target
#print axioms AltRM.barrier
#print axioms AltRM.growth
#print axioms AltRM.abel
