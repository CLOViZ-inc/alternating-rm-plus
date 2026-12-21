import TwoBase
noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology

def cap (A : Game) := |A true true| + |A true false| + |A false true| + |A false false|
lemma cap0 (A : Game) : 0 ≤ cap A := by unfold cap; positivity
lemma entryCap (A : Game) (i j : Bool) : |A i j| ≤ cap A := by
  unfold cap; cases i <;> cases j <;> linarith [abs_nonneg (A true true),
    abs_nonneg (A true false),abs_nonneg (A false true),abs_nonneg (A false false)]
def value (A : Game) (n : ℕ) := pay A (x A n) (y A n)
def dx (A : Game) (n : ℕ) := D A n * (X A (n+1)-X A n)
def dy (A : Game) (n : ℕ) := E A n * (Y A (n+1)-Y A n)
lemma vCap (A : Game) (n : ℕ) : |value A n| ≤ cap A := by
  unfold value
  rw [Orbit.transpose]
  have e := fun j => abs_le.mp (uniformPay A _ (entryCap A) j n)
  rw [abs_le]
  refine ⟨?_,expect _ _ (stateY A n) _ (fun j => (e j).2)⟩
  have l := expect _ (fun j => -(∑ i, x A n i * A i j)) (stateY A n) (cap A)
    (fun j => neg_le.mp (e j).1)
  simp_rw [mul_neg,sum_neg_distrib] at l
  exact neg_le.mp l

lemma exchange (A : Game) (n : ℕ) :
    value A (n+1) - value A n = dx A n - dy A n := by
  simp only [value,pay,dot,Fintype.sum_bool,xf,yf,dx,dy,D,E,r,s,interp,X,Y]
  ring

lemma Rp (A : Game) (n : ℕ) : R A n ≤ R A (n+1) ∧
    R A (n+1)-R A n ≤ 4*dx A n ∧ dx A n ≤ 4*(R A (n+1)-R A n) := by
  unfold R dx X x
  rw [p_step]
  exact progress _ _ (posP A n)
lemma Sp (A : Game) (n : ℕ) : S A n ≤ S A (n+1) ∧
    S A (n+1)-S A n ≤ 4*dy A n ∧ dy A n ≤ 4*(S A (n+1)-S A n) := by
  unfold S dy Y y
  rw [q_step]
  exact progress _ _ (posQ A n)
lemma monoR (A : Game) : Monotone (R A) := monotone_nat_of_le_succ (fun n => (Rp A n).1)
lemma monoS (A : Game) : Monotone (S A) := monotone_nat_of_le_succ (fun n => (Sp A n).1)
lemma R0 (A : Game) : R A 0 = 0 := by simp [R,len,P,state]
lemma S0 (A : Game) : S A 0 = 0 := by simp [S,len,Q,state]

theorem balance (A : Game) (n : ℕ) :
    R A n ≤ 16*S A n + 8*cap A ∧ S A n ≤ 16*R A n + 8*cap A := by
  have a := Bridge.balance (R A) (S A) (value A) (dx A) (dy A) 4 (cap A)
    (by norm_num) (vCap A) (exchange A) (fun t => (Rp A t).2.1) (fun t => (Sp A t).2.2) n
  have b := Bridge.balance (S A) (R A) (fun t => -value A t) (dy A) (dx A) 4 (cap A)
    (by norm_num) (fun t => by rw [abs_neg];exact vCap A t)
    (fun t => by dsimp; linarith only [exchange A t]) (fun t => (Sp A t).2.1) (fun t => (Rp A t).2.2) n
  rw [R0,S0] at a b
  constructor <;> linarith

def Bounded (A : Game) : Prop := ∃ C : ℝ, ∀ n, R A n + S A n ≤ C
lemma boundedR (A : Game) (C : ℝ) (h : ∀ n, R A n ≤ C) : Bounded A :=
  ⟨17*C+8*cap A,fun n => by linarith only [(balance A n).2,h n]⟩
lemma boundedS (A : Game) (C : ℝ) (h : ∀ n, S A n ≤ C) : Bounded A :=
  ⟨17*C+8*cap A,fun n => by linarith only [(balance A n).1,h n]⟩
theorem divergent (A : Game) (h : ¬ Bounded A) :
    Tendsto (R A) atTop atTop ∧ Tendsto (S A) atTop atTop := by
  constructor
  · apply (monoR A).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h (boundedR A C fun n => (he n).le)
  · apply (monoS A).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h (boundedS A C fun n => (he n).le)
theorem productEventually (A : Game) (h : ¬ Bounded A) (K : ℝ) :
    ∀ᶠ n in atTop, 0 < R A n ∧ 0 < S A n ∧ K < R A n * S A n := by
  obtain ⟨hr,hs⟩ := divergent A h
  filter_upwards [hr.eventually (eventually_gt_atTop (max 0 K)),
    hs.eventually (eventually_gt_atTop 1)] with n hn hm
  obtain ⟨hp,hk⟩ := max_lt_iff.mp hn
  exact ⟨hp,by linarith,hk.trans_le (le_mul_of_one_le_right hp.le hm.le)⟩

def Gap (A : Game) (l : Bool) := gap A (wt l)
def Fast (A : Game) : Prop := ∀ l, PowerBound (Gap A l) 1
def EndPoint (A : Game) : Prop :=
  ∀ l, Tendsto (fun t : ℕ => (t:ℝ)^((5:ℝ)/7) * Gap A l t) atTop (𝓝 0)
theorem fastBounded (A : Game) (h : Bounded A) : Fast A := by
  obtain ⟨C,hc⟩ := h
  have h0 := hc 0
  rw [R0,S0] at h0
  intro l
  obtain ⟨hw,hm,hw'⟩ := admissible l
  apply bounded_average _ (weight (wt l)) (fun n => wt l (n-1)) (C+2*cap A)
    (by linarith [cap0 A])
  filter_upwards [hw'] with n hn
  obtain ⟨i,j,hij⟩ := Orbit.finite A _ (entryCap A) _ hw hm n hn.1
  refine ⟨gapNN A _ n hw hn.1, hij.trans ?_,hn⟩
  apply mul_le_mul_of_nonneg_left _ (hw _)
  have p : P A n i ≤ R A n := comp_le _ _
  have q : Q A n j ≤ S A n := comp_le _ _
  linarith [hc n]
lemma fastEnd (A : Game) (h : Fast A) : EndPoint A :=
  fun l => all_fixed _ (.inl (h l))
theorem productBound (A : Game) (K : ℝ) (h : ∀ n, R A n*S A n ≤ K) : Fast A := by
  apply fastBounded
  by_contra ha
  obtain ⟨n,_,_,hn⟩ := (productEventually A ha K).exists
  exact not_lt_of_ge (h n) hn
end Two
#print axioms Two.balance
#print axioms Two.divergent
#print axioms Two.productBound
