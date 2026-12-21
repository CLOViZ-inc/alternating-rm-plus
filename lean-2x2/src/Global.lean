import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent checks for the weighted dual gap, the bounded alternative,
and the power threshold. Index t=0 denotes the first round. -/
noncomputable section
open Filter Finset Topology
namespace GlobalRM
variable {I J : Type} [Fintype I] [Fintype J]

-- A fixed fallback handles a zero state, including equality of two zero states.
def read (p fallback : I → ℝ) (i : I) : ℝ :=
  if ∑ j, p j = 0 then fallback i else p i / ∑ j, p j

def dot (p r : I → ℝ) := ∑ i, p i * r i

lemma centered (p r f : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : dot (read p f) r = 0) : dot p r = 0 := by
  by_cases hz : ∑ i, p i = 0
  · have e := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hz
    exact sum_eq_zero fun i hi => by rw [e i hi, zero_mul]
  · have he : dot (read p f) r = dot p r / ∑ i, p i := by
      unfold dot
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [read,if_neg hz]; ring
    rw [he] at h
    exact (div_eq_zero_iff.mp h).resolve_right hz

lemma projection (p r : ℝ) (hp : 0 ≤ p) :
    (max 0 (p+r) - p)^2 ≤ (max 0 (p+r) - p)*r := by
  rcases le_total 0 (p+r) with h|h
  · rw [max_eq_right h]; exact le_of_eq (by ring)
  · rw [max_eq_left h]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp h]

theorem improves (p q r f : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, q i = max 0 (p i + r i))
    (hc : dot (read p f) r = 0) : 0 ≤ dot (read q f) r := by
  have hq (i : I) : 0 ≤ q i := by rw [hu]; exact le_max_left _ _
  have h : ∑ i, (q i-p i)^2 ≤ dot q r := by
    have hh : ∑ i, (q i-p i)^2 ≤ ∑ i, (q i-p i)*r i := by
      exact sum_le_sum fun i _ => by rw [hu]; exact projection _ _ (hp i)
    simp_rw [sub_mul] at hh
    rw [sum_sub_distrib] at hh
    change _ ≤ dot q r - dot p r at hh
    rwa [centered p r f hp hc,sub_zero] at hh
  by_cases hz : ∑ i, q i = 0
  · have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp hz
    have hd : dot q r = 0 := sum_eq_zero fun i hi => by rw [eq i hi,zero_mul]
    have hne (i : I) (_ : i ∈ univ) : 0 ≤ (q i-p i)^2 := sq_nonneg _
    have he := (sum_eq_zero_iff_of_nonneg hne).mp
      (le_antisymm (h.trans hd.le) (sum_nonneg hne))
    have heq : q = p := funext fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (he i (mem_univ i)))
    rw [heq,hc]
  · have he : dot (read q f) r = dot q r / ∑ i, q i := by
      unfold dot
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [read,if_neg hz]; ring
    rw [he]
    exact div_nonneg ((sum_nonneg fun i _ => sq_nonneg _).trans h) (sum_nonneg fun i _ => hq i)

-- Bounds one pure comparator, including zero weights and a zero first state.
theorem weighted (w p r : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (hp : ∀ t, 0 ≤ p t) (hr : ∀ t, p t + r t ≤ p (t+1)) (n : ℕ) :
    ∑ t ∈ range n, w t*r t ≤ w (n-1)*p n := by
  induction n with
  | zero => simpa using mul_nonneg (hw 0) (hp 0)
  | succ n ih =>
    rw [sum_range_succ, Nat.add_sub_cancel]
    have hl := mul_le_mul_of_nonneg_right (hm (Nat.sub_le n 1)) (hp n)
    nlinarith only [ih, hl, mul_le_mul_of_nonneg_left (hr n) (hw n)]

-- r_i = (Ay)_i - xAy, s_j = x'Ay - (x'A)_j.
-- gap i j = (Ay)_i - (x'A)_j. The dot product equals x'Ay - xAy.
structure Play (I J : Type) [Fintype I] [Fintype J] where
  P : ℕ → I → ℝ
  Q : ℕ → J → ℝ
  r : ℕ → I → ℝ
  s : ℕ → J → ℝ
  f : I → ℝ
  hp : ∀ t i, 0 ≤ P t i
  hq : ∀ t j, 0 ≤ Q t j
  row : ∀ t i, P (t+1) i = max 0 (P t i + r t i)
  col : ∀ t j, Q (t+1) j = max 0 (Q t j + s t j)
  ctr : ∀ t, dot (read (P t) f) (r t) = 0

def pair (M : Play I J) (t : ℕ) (i : I) (j : J) :=
  M.r t i + M.s t j - dot (read (M.P (t+1)) M.f) (M.r t)

theorem shifted (M : Play I J) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (n : ℕ) (i : I) (j : J) :
    ∑ t ∈ range n, w t*pair M t i j ≤ w (n-1)*(M.P n i + M.Q n j) := by
  have h1 := weighted w (fun t => M.P t i) (fun t => M.r t i) hw hm
    (fun t => M.hp t i) (fun t => by dsimp; rw [M.row t i]; exact le_max_right _ _) n
  have h2 := weighted w (fun t => M.Q t j) (fun t => M.s t j) hw hm
    (fun t => M.hq t j) (fun t => by dsimp; rw [M.col t j]; exact le_max_right _ _) n
  rw [mul_add]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (improves _ _ _ _ (M.hp t) (M.row t)
    (M.ctr t))) (hw t)

-- The pair expression instantiated at the two action payoffs.
theorem pair_identity (x u v rowPay colPay z : ℝ)
    :
    (rowPay-z) + (x*u+(1-x)*v-colPay) - (x*(u-z)+(1-x)*(v-z)) =
    rowPay-colPay := by ring

theorem bounded_product (R S : ℕ → ℝ) (hR : Monotone R) (hS : Monotone S)
    (m : ℕ) (hr : 0 < R m) (hs : 0 < S m)
    (B : ℝ) (h : ∀ t ≥ m, R t * S t ≤ B) (n : ℕ) (hn : m ≤ n) :
    R n ≤ B/S m ∧ S n ≤ B/R m := by
  constructor
  · apply (le_div_iff₀ hs).mpr
    exact (mul_le_mul_of_nonneg_left (hS hn) (hr.le.trans (hR hn))).trans (h n hn)
  · apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hR hn) (hs.le.trans (hS hn))).trans (h n hn)

def beta (a b : ℝ) := 1 - 1 / (7/2 + 4*(a-1/2)^2 + 4*(b-1/2)^2)

theorem beta_formula (a b : ℝ) :
    1-1/(3+(2*(a^2+(1-a)^2)-3/4)+(2*(b^2+(1-b)^2)-3/4)) = beta a b := by
  unfold beta
  congr 2
  ring

theorem strict_threshold (a b : ℝ) (h : a ≠ 1/2 ∨ b ≠ 1/2) :
    5/7 < beta a b := by
  have hd : 7/2 < 7/2 + 4*(a-1/2)^2 + 4*(b-1/2)^2 := by
    rcases h with ha|hb
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha),sq_nonneg (b-1/2)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hb),sq_nonneg (a-1/2)]
  unfold beta
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<7/2) hd]

-- Choose b=1/2-1/n with n a positive integer. No horizon appears.
theorem rational_family (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 4 < n ∧ 49/200 < (1:ℝ)/2 - 1/n ∧ (1:ℝ)/2 - 1/n < 1/2 ∧
      beta (1/2) (1/2 - 1/n) < 5/7 + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 4 (1/ε))
  have hn4 : (4:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnp : (0:ℝ) < n := by linarith
  have hu : (1:ℝ)/n < 1/4 := one_div_lt_one_div_of_lt (by norm_num) hn4
  have hp : (0:ℝ)<1/n := by positivity
  have he' : (1:ℝ)/n < ε :=
    (div_lt_iff₀ hnp).mpr (by linarith [(div_lt_iff₀ he).mp (show (1:ℝ)/ε < n from (le_max_right _ _).trans_lt hn)]) 
  refine ⟨n,by exact_mod_cast hn4,by linarith,by linarith,?_⟩
  set t : ℝ := 1/n
  unfold beta
  rw [show (1:ℝ)/2-1/2=0 by ring,show (1:ℝ)/2-t-1/2= -t by ring]
  have hden : 0 < 7/2+4*(0:ℝ)^2+4*(-t)^2 := by positivity
  suffices h : (1:ℝ) - (5/7 + t) < 1/(7/2+4*(0:ℝ)^2+4*(-t)^2) by linarith
  apply (lt_div_iff₀ hden).mpr
  nlinarith [mul_pos hp (sub_pos.mpr hu),mul_nonneg hp.le (sq_nonneg t)]

lemma powInfinity (y : ℝ) (hy : 0 < y) :
    Tendsto (fun n : ℕ => (n:ℝ)^y) atTop atTop := by
  have h : Tendsto (fun x : ℝ => x ^ y) atTop atTop := by
    rw [(atTop_basis' 0).tendsto_right_iff]
    intro b hb
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b^(1/y))] with x hx₀ hx
    simpa (disch := positivity) [Real.rpow_inv_le_iff_of_pos] using hx
  exact h.comp tendsto_natCast_atTop_atTop

-- Any O(n^(-d)) with d > 5/7 suffices, including d = 1.
theorem upper (G : ℕ → ℝ) (d C : ℝ) (hd : 5/7 < d)
    (hg : ∀ᶠ n in atTop, 0 ≤ G n ∧ (n:ℝ)^d * G n ≤ C) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * G n) atTop (𝓝 0) := by
  have h := (powInfinity (d-5/7) (by linarith)).inv_tendsto_atTop.mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hg] with n hn
    exact mul_nonneg (by positivity) hn.1
  · filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
    change _ ≤ ((n:ℝ)^(d-5/7:ℝ))⁻¹ * C
    rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _),← mul_assoc,← Real.rpow_add hp,
        sub_add_cancel]
    exact hn.2

theorem lower (G : ℕ → ℝ) (d e C : ℝ) (hd : d < e) (hc : 0 < C)
    (hg : ∀ᶠ (n : ℕ) in atTop, C ≤ (n:ℝ)^d * G n) :
    Tendsto (fun n : ℕ => (n:ℝ)^e * G n) atTop atTop := by
  have h := (powInfinity (e-d) (by linarith)).atTop_mul_const hc
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have ht := mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hp (e-d)).le
  rw [← mul_assoc,← Real.rpow_add hp,sub_add_cancel] at ht
  exact ht

-- Finite maximum representation. Instantiating the two functions by weighted
-- pure-action values gives the exact (unnormalized) shifted dual gap.
theorem shifted_max (M : Play I J) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (n : ℕ) (R S G : ℝ) (hr : ∀ i, M.P n i ≤ R) (hs : ∀ j, M.Q n j ≤ S)
    (hatt : ∃ i j, G = ∑ t ∈ range n, w t*pair M t i j) :
    G ≤ w (n-1)*(R+S) := by
  obtain ⟨i,j,rfl⟩ := hatt
  exact (shifted M w hw hm n i j).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hr i) (hs j)) (hw _))

-- A telescoping envelope suffices to prove the positive-limit step in Lemma 6.
theorem positive_limit (Y Ψ B : ℕ → ℝ)
    (hb : Tendsto B atTop (𝓝 0)) (hp : Tendsto Ψ atTop (𝓝 0))
    (hd : ∀ n, |(Y (n+1)-Ψ (n+1))-(Y n-Ψ n)| ≤ B n-B (n+1)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n => Real.exp (Y n)) atTop (𝓝 K) := by
  let Z := fun n => Y n-Ψ n
  have mono : Antitone B := antitone_nat_of_succ_le (fun n => by
    linarith only [(abs_nonneg _).trans (hd n)])
  have nn (n : ℕ) : 0 ≤ B n := le_of_tendsto hb
    (by filter_upwards [eventually_ge_atTop n] with m h; exact mono h)
  have bound (m n : ℕ) (h : m ≤ n) : dist (Z n) (Z m) ≤ B m - B n := by
    induction n,h using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have hs : dist (Z (n+1)) (Z n) ≤ B n-B (n+1) := by rw [Real.dist_eq]; exact hd n
      linarith only [hs,ih,dist_triangle (Z (n+1)) (Z n) (Z m)]
  have hc : CauchySeq Z := by
    apply cauchySeq_of_le_tendsto_0 B _ hb
    intro n m N hn hm
    rcases le_total m n with h|h
    · exact (bound m n h).trans ((sub_le_self _ (nn n)).trans (mono hm))
    · rw [dist_comm]
      exact (bound n m h).trans ((sub_le_self _ (nn m)).trans (mono hn))
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hy' : Tendsto Y atTop (𝓝 y) := by simpa [Z] using hy.add hp
  exact ⟨Real.exp y,Real.exp_pos _,Real.continuous_exp.continuousAt.tendsto.comp hy'⟩

-- Sharp threshold assuming the analytic dichotomy from the manuscript.
def PowerBound (G : ℕ → ℝ) (d : ℝ) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, 0 ≤ G n ∧ (n:ℝ)^d * G n ≤ C

theorem all_fixed (G : ℕ → ℝ)
    (cases : PowerBound G 1 ∨ ∃ a b : ℝ, (a ≠ 1/2 ∨ b ≠ 1/2) ∧ PowerBound G (beta a b)) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7) * G n) atTop (𝓝 0) := by
  rcases cases with ⟨C,h⟩|⟨a,b,hab,C,h⟩
  · exact upper G 1 C (by norm_num) h
  · exact upper G _ C (strict_threshold a b hab) h

theorem sharp_family (G H : ℕ → ℕ → ℝ)
    (h : ∀ m : ℕ, 4 < m → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ (t : ℕ) in atTop, c ≤ (t:ℝ)^(beta (1/2) (1/2-1/m))*G m t ∧
        c ≤ (t:ℝ)^(beta (1/2) (1/2-1/m))*H m t)
    (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, 4 < m ∧ Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε)*G m t) atTop atTop ∧
                       Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε)*H m t) atTop atTop := by
  obtain ⟨m,hm,_,_,hd⟩ := rational_family ε he
  obtain ⟨c,hc,hg⟩ := h m hm
  exact ⟨m,hm,lower _ _ _ _ hd hc (hg.mono fun _ h' => h'.1),
    lower _ _ _ _ hd hc (hg.mono fun _ h' => h'.2)⟩

-- Matrix interpretation, without a choice of maximizers or nonzero denominators.
def pay (M : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :=
  dot x (fun i => ∑ j, M i j * y j)

lemma dotOffset (x u : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    dot x (fun i => u i - c) = dot x u - c := by
  unfold dot
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,hx,one_mul]

-- A fixed pair of pure actions represents a lower envelope of the gap.
-- Taking the largest finite pair gives the gap itself.
theorem matrixShift (P : Play I J) (M : I → J → ℝ)
    (x : ℕ → I → ℝ) (y : ℕ → J → ℝ)
    (hread : ∀ t, read (P.P t) P.f = x t) (hx : ∀ t, ∑ i, x t i = 1)
    (hr : ∀ t i, P.r t i = (∑ j, M i j * y t j) - pay M (x t) (y t))
    (hs : ∀ t j, P.s t j = pay M (x (t+1)) (y t) - ∑ i, x (t+1) i * M i j)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (n : ℕ) (i : I) (j : J) :
    ∑ t ∈ range n, w t*((∑ l, M i l * y t l) - ∑ k, x (t+1) k * M k j) ≤
      w (n-1)*(P.P n i + P.Q n j) := by
  have ht (t : ℕ) : pair P t i j =
      (∑ l, M i l * y t l) - ∑ k, x (t+1) k * M k j := by
    have he : P.r t = fun i => (∑ j, M i j * y t j) - pay M (x t) (y t) := funext (hr t)
    unfold pair
    rw [hread,he,hs,dotOffset _ _ (hx _)]
    unfold pay
    ring
  simp_rw [← ht]
  exact shifted P w hw hm n i j

-- Weighted endpoint change for a fixed column's payoff, bounded by B.
theorem shift_cost (p w : ℕ → ℝ) (B : ℝ) (hp : ∀ n, |p n| ≤ B)
    (hw : ∀ n, 0 ≤ w n) (hm : Monotone w) (n : ℕ) :
    |∑ i ∈ range n, w i*(p (i+1)-p i)| ≤ 2*w (n-1)*B := by
  have h1 := weighted w (fun t => B+p t) (fun t => p (t+1)-p t) hw hm
    (fun t => by dsimp; linarith [(abs_le.mp (hp t)).1]) (fun t => by dsimp; linarith) n
  have h2 := weighted w (fun t => B-p t) (fun t => -(p (t+1)-p t)) hw hm
    (fun t => by dsimp; linarith [(abs_le.mp (hp t)).2]) (fun t => by dsimp; linarith) n
  simp_rw [mul_neg,sum_neg_distrib] at h2
  rw [abs_le]
  constructor
  · nlinarith only [h2,mul_le_mul_of_nonneg_left (abs_le.mp (hp n)).1 (hw (n-1))]
  · nlinarith only [h1,mul_le_mul_of_nonneg_left (abs_le.mp (hp n)).2 (hw (n-1))]

theorem bounded_average (G W w : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, 0 ≤ G n ∧ W n*G n ≤ w n*C ∧
      0 < W n ∧ (n:ℝ)*w n ≤ 2*W n) : PowerBound G 1 := by
  refine ⟨2*C,?_⟩
  filter_upwards [h] with n hn
  rcases hn with ⟨hnn,hg,hw,hr⟩
  refine ⟨hnn,?_⟩
  rw [Real.rpow_one]
  apply le_of_mul_le_mul_left _ hw
  nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hr hc]

-- Cleanup of the two error scales in the fourth order estimate.
theorem scales (k t : ℝ) :
    k^3*t^2 + k^2*t^3 = (k+t)*(k^2*t^2) := by ring

-- Generalization for a permutation-symmetric block of size m.
def grouped (m x : ℝ) := x^2+(1-x)^2/m

theorem group_update (m x b r : ℝ) (hm : 0 < m) :
    (r*x+(1-x)*b)-x*(r+(1-(m+1)*x)*b)=m*grouped m x*b := by
  unfold grouped
  field_simp
  ring

theorem group_exponent (m x : ℝ) (hm : 0 < m) (hf : 0 < grouped m x) :
    let f := grouped m x
    let z := ((m+1)*x-1)/(m*f)
    let v := (m+1)/(2*m*f)
    m*f^2*(v+3*z^2/2)/2 = (m+1)*f-3/4 := by
  dsimp
  field_simp
  unfold grouped
  field_simp
  ring

theorem group_delta (m t : ℝ) (hm : 0 < m) :
    3 + ((m+1)*grouped m (1/(m+1))-3/4) +
      ((m+1)*grouped m (1/(m+1)-t)-3/4) =
      7/2 + (m+1)^2*t^2/m := by
  have : 0 < m+1 := by linarith
  unfold grouped
  field_simp
  ring

end GlobalRM
end
#print axioms GlobalRM.centered
#print axioms GlobalRM.projection
#print axioms GlobalRM.improves
#print axioms GlobalRM.weighted
#print axioms GlobalRM.shifted
#print axioms GlobalRM.pair_identity
#print axioms GlobalRM.bounded_product
#print axioms GlobalRM.beta_formula
#print axioms GlobalRM.strict_threshold
#print axioms GlobalRM.rational_family
#print axioms GlobalRM.powInfinity
#print axioms GlobalRM.upper
#print axioms GlobalRM.lower
#print axioms GlobalRM.shifted_max
#print axioms GlobalRM.positive_limit
#print axioms GlobalRM.all_fixed
#print axioms GlobalRM.sharp_family
#print axioms GlobalRM.dotOffset
#print axioms GlobalRM.matrixShift
#print axioms GlobalRM.shift_cost
#print axioms GlobalRM.bounded_average
#print axioms GlobalRM.scales
#print axioms GlobalRM.group_update
#print axioms GlobalRM.group_exponent
#print axioms GlobalRM.group_delta
