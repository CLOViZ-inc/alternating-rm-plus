import Links
noncomputable section
namespace Orbit
open Finset Filter Topology GlobalRM
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def uni (I : Type) [Fintype I] : I → ℝ := fun _ => 1 / Fintype.card I
def mix (p : I → ℝ) := GlobalRM.read p (uni I)
def valid (x : I → ℝ) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

omit [Nonempty I] in
lemma sdiv (p : I → ℝ) (d : ℝ) : (∑ i, p i / d) = (∑ i, p i) / d := by
  simp only [div_eq_mul_inv,sum_mul]

lemma prob (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) : valid (mix p) := by
  unfold valid mix GlobalRM.read uni
  by_cases e : ∑ i, p i = 0
  · simp only [if_pos e]
    have h : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    exact ⟨fun i => by positivity, by simp [h.ne']⟩
  · simp only [if_neg e]
    exact ⟨fun i => div_nonneg (hp i) (sum_nonneg fun j _ => hp j),
      by rw [sdiv, div_self e]⟩

def row (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (i : I) :=
  (∑ j, A i j*y j) - pay A x y
def col (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (j : J) :=
  pay A x y - ∑ i, x i*A i j

variable (A : I → J → ℝ)
def state : ℕ → (I → ℝ) × (J → ℝ)
  | 0 => (fun _ => 0,fun _ => 0)
  | t+1 =>
    let (p,q) := state t
    let x := mix p
    let y := mix q
    let p' := fun i => max 0 (p i + row A x y i)
    (p',fun j => max 0 (q j + col A (mix p') y j))

def P (t : ℕ) := (state A t).1
def Q (t : ℕ) := (state A t).2
def x (t : ℕ) := mix (P A t)
def y (t : ℕ) := mix (Q A t)

omit [Nonempty I] [Nonempty J] in
lemma posP (t : ℕ) (i : I) : 0 ≤ P A t i := by
  cases t with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _
omit [Nonempty I] [Nonempty J] in
lemma posQ (t : ℕ) (j : J) : 0 ≤ Q A t j := by
  cases t with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

def trajectory : Play I J where
  P := P A
  Q := Q A
  f := uni I
  r t := row A (x A t) (y A t)
  s t := col A (x A (t+1)) (y A t)
  hp := posP A
  hq := posQ A
  row := by intros; rfl
  col := by intros; rfl
  ctr := by
    intro t
    change dot (x A t) (row A (x A t) (y A t)) = 0
    unfold row
    have hx : ∑ i, x A t i = 1 := (prob _ (posP A t)).2
    rw [dotOffset _ _ hx]
    exact sub_self _

def weight (w : ℕ → ℝ) (n : ℕ) := ∑ t ∈ range n, w t
def avg (w : ℕ → ℝ) (n : ℕ) (z : ℕ → I → ℝ) (i : I) :=
  (∑ t ∈ range n, w t*z t i) / weight w n
def reward (A : I → J → ℝ) (X : I → ℝ) (Y : J → ℝ) (ij : I × J) :=
  (∑ j, A ij.1 j*Y j) - ∑ i, X i*A i ij.2
def gap (w : ℕ → ℝ) (n : ℕ) :=
  univ.sup' univ_nonempty (reward A (avg w n (x A)) (avg w n (y A)))

omit [Nonempty I] in
lemma avgValid (w : ℕ → ℝ) (n : ℕ) (z : ℕ → I → ℝ)
    (hw : ∀ t, 0 ≤ w t) (h : 0 < weight w n) (hz : ∀ t, valid (z t)) :
    valid (avg w n z) := by
  constructor
  · exact fun i => div_nonneg (sum_nonneg fun t _ => mul_nonneg (hw t) ((hz t).1 i)) h.le
  · unfold avg
    rw [sdiv, sum_comm]
    simp_rw [← mul_sum,fun t => (hz t).2,mul_one]
    exact div_self h.ne'

omit [Nonempty I] [Nonempty J] in
lemma transpose (X : I → ℝ) (Y : J → ℝ) :
    pay A X Y = ∑ j, Y j * (∑ i, X i * A i j) := by
  unfold pay dot
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Nonempty I] in
lemma expect (z u : I → ℝ) (hz : valid z) (c : ℝ) (hu : ∀ i, u i ≤ c) :
    ∑ i, z i * u i ≤ c := by
  apply le_trans (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hu i) (hz.1 i))
  rw [← sum_mul,hz.2,one_mul]

lemma gapNN (w : ℕ → ℝ) (n : ℕ) (hw : ∀ t, 0 ≤ w t) (h : 0 < weight w n) :
    0 ≤ gap A w n := by
  let X := avg w n (x A)
  let Y := avg w n (y A)
  have hx : valid X := avgValid w n _ hw h fun t => prob _ (posP A t)
  have hy : valid Y := avgValid w n _ hw h fun t => prob _ (posQ A t)
  have step (j : J) : pay A X Y ≤ gap A w n + ∑ k, X k * A k j := by
    apply expect X _ hx
    intro i
    have e : reward A X Y (i,j) ≤ gap A w n := le_sup' (f:=reward A X Y) (mem_univ _)
    exact sub_le_iff_le_add.mp e
  have s := expect Y (fun j => -(∑ i, X i*A i j)) hy (gap A w n - pay A X Y)
    (fun j => by dsimp; linarith [step j])
  simp_rw [mul_neg,sum_neg_distrib, ← transpose] at s
  linarith

lemma gapIdentity (w : ℕ → ℝ) (n : ℕ) (h : 0 < weight w n) :
    ∃ i j, weight w n * gap A w n =
      ∑ t ∈ range n, w t*((∑ l, A i l * y A t l) - ∑ k, x A t k * A k j) := by
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (reward A (avg w n (x A)) (avg w n (y A)))
  refine ⟨i,j,?_⟩
  unfold gap
  rw [he]
  unfold reward avg
  simp only [mul_sub,sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm, mul_div_cancel₀ _ h.ne', mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne', sum_mul]
    exact sum_congr rfl fun _ _ => by ring

omit [Nonempty J] in
lemma uniformPay (B : ℝ) (hb : ∀ i j, |A i j| ≤ B) (j : J) (t : ℕ) :
    |∑ k, x A t k * A k j| ≤ B := by
  have hx : valid (x A t) := prob _ (posP A t)
  rw [abs_le]
  constructor
  · have l := expect (x A t) (fun i => -A i j) hx B (fun i => neg_le.mp (abs_le.mp (hb i j)).1)
    simp_rw [mul_neg,sum_neg_distrib] at l
    linarith
  · exact expect _ _ hx B fun i => (abs_le.mp (hb i j)).2

theorem boundedCase (B C : ℝ) (hb : ∀ i j, |A i j| ≤ B) (hc : 0 ≤ C)
    (bc : ∀ᶠ n in atTop, ∀ i j, P A n i + Q A n j + 2*B ≤ C)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (hs : ∀ᶠ n in atTop, 0 < weight w n ∧ (n:ℝ)*w (n-1) ≤ 2*weight w n) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7)*gap A w n) atTop (𝓝 0) := by
  apply Links.fixedBounded (trajectory A) A (x A) (y A) (fun _ => rfl)
    (fun t => (prob _ (posP A t)).2) (fun _ _ => rfl) (fun _ _ => rfl)
    w (weight w) (gap A w) hw hm B C hc (uniformPay A B hb)
  filter_upwards [bc,hs] with n hn h
  exact ⟨gapNN A w n hw h.1,h.1,h.2,hn,gapIdentity A w n h.1⟩

-- No abstract trajectory, normalization, payoff, attainment or centering hypotheses.
theorem finite (B : ℝ) (hb : ∀ i j, |A i j| ≤ B)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Monotone w)
    (n : ℕ) (h : 0 < weight w n) :
    ∃ i j, weight w n * gap A w n ≤ w (n-1)*(P A n i + Q A n j + 2*B) := by
  obtain ⟨i,j,eq⟩ := gapIdentity A w n h
  refine ⟨i,j,?_⟩
  rw [eq]
  exact Links.preBound (trajectory A) A (x A) (y A) (fun _ => rfl)
    (fun t => (prob _ (posP A t)).2) (fun _ _ => rfl) (fun _ _ => rfl)
    w hw hm n i j B (uniformPay A B hb j)

def wt (linear : Bool) (t : ℕ) : ℝ := if linear then (t:ℝ)+1 else 1
lemma admissible (linear : Bool) : (∀ t, 0 ≤ wt linear t) ∧ Monotone (wt linear) ∧
    ∀ᶠ n in atTop, 0 < weight (wt linear) n ∧ (n:ℝ)*wt linear (n-1) ≤ 2*weight (wt linear) n := by
  cases linear
  · refine ⟨fun _ => zero_le_one, fun _ _ _ => le_rfl, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [weight,wt,hn]
  · have l (n : ℕ) : 2*weight (wt true) n = (n:ℝ)*((n:ℝ)+1) := by
      induction n with
      | zero => simp [weight]
      | succ n ih =>
        unfold weight at *
        rw [sum_range_succ,Nat.cast_succ]
        simp only [wt,if_true] at *
        linarith
    refine ⟨fun t => by simp [wt]; positivity, ?_, ?_⟩
    · intro i j h
      simpa [wt] using h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    constructor
    · linarith [l n,show (0:ℝ)< n*((n:ℝ)+1) by positivity]
    · rw [l]
      apply mul_le_mul_of_nonneg_left _ hn'.le
      simp [wt]

theorem endpointFromLength (B : ℝ) (hb : ∀ i j, |A i j| ≤ B)
    (L : ℕ → ℝ) (hl : ∀ᶠ n in atTop, ∀ i j, P A n i + Q A n j + 2*B ≤ L n)
    (hg : Tendsto (fun n => L n / (n:ℝ)^((2:ℝ)/7)) atTop (𝓝 0)) (linear : Bool) :
    Tendsto (fun n : ℕ => (n:ℝ)^((5:ℝ)/7)*gap A (wt linear) n) atTop (𝓝 0) := by
  obtain ⟨hw,hm,hs⟩ := admissible linear
  have lim := hg.const_mul 2
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [hs] with n h
    exact mul_nonneg (by positivity) (gapNN A _ n hw h.1)
  filter_upwards [hs,hl,eventually_gt_atTop (0:ℕ)] with n h hn hn'
  have p : (0:ℝ) < n := by exact_mod_cast hn'
  obtain ⟨i,j,hi⟩ := finite A B hb _ hw hm n h.1
  have h0 := hn i j
  have hh := hi.trans (mul_le_mul_of_nonneg_left h0 (hw _))
  have hB := (abs_nonneg _).trans (hb i j)
  have nonneg : 0 ≤ L n := by linarith [posP A n i,posQ A n j]
  have eq : (n:ℝ)^((5:ℝ)/7)*(n:ℝ)^((2:ℝ)/7) = (n:ℝ) := by
    rw [← Real.rpow_add p,show (5:ℝ)/7+2/7 = 1 by norm_num,Real.rpow_one]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,eq]
  apply le_of_mul_le_mul_left _ h.1
  nlinarith only [mul_le_mul_of_nonneg_left hh p.le,mul_le_mul_of_nonneg_right h.2 nonneg]

end Orbit
end
#print axioms Orbit.finite
#print axioms Orbit.boundedCase
#print axioms Orbit.endpointFromLength
