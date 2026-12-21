import TwoDelay
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM Finset
section
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (A : I → J → ℝ)
def shiftedGap (w : ℕ → ℝ) (n : ℕ) :=
  univ.sup' univ_nonempty (reward A (avg w n (fun t => x A (t+1))) (avg w n (y A)))

lemma shiftIdentity (w : ℕ → ℝ) (n : ℕ) (h : 0 < weight w n) :
    ∃ i j, weight w n * shiftedGap A w n =
      ∑ t ∈ range n, w t*((∑ l, A i l * y A t l) - ∑ k, x A (t+1) k * A k j) := by
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (reward A (avg w n (fun t => x A (t+1))) (avg w n (y A)))
  refine ⟨i,j,?_⟩
  unfold shiftedGap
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

theorem shiftedCertificate (w : ℕ → ℝ) (n : ℕ) (hw : ∀ t, 0 ≤ w t)
    (hm : Monotone w) (hn : 0 < weight w n) :
    weight w n*shiftedGap A w n ≤ w (n-1)*
      (univ.sup' univ_nonempty (P A n) + univ.sup' univ_nonempty (Q A n)) := by
  obtain ⟨i,j,he⟩ := shiftIdentity A w n hn
  rw [he]
  apply (matrixShift (trajectory A) A (x A) (y A) (fun _ => rfl)
    (fun t => (prob _ (posP A t)).2) (fun _ _ => rfl) (fun _ _ => rfl) w hw hm n i j).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (le_sup' (f:=P A n) (mem_univ i))
    (le_sup' (f:=Q A n) (mem_univ j))) (hw _)
end

/-- Two successive decision nodes. Player 2 observes no action. One information set per player. -/
def blindStep (A : Game) (p q : Vec) : Vec × Vec :=
  let y := mix q
  let vr := fun i => ∑ j, y j*A i j
  let p' := fun i => max 0 (p i + (vr i - ∑ h, mix p h*vr h))
  let vc := fun j => ∑ i, mix p' i*(-A i j)
  (p',fun j => max 0 (q j + (vc j - ∑ h, y h*vc h)))

def blindCFR (A : Game) : ℕ → Vec × Vec
  | 0 => (fun _ => 0, fun _ => 0)
  | n+1 => blindStep A (blindCFR A n).1 (blindCFR A n).2

theorem cfrState (A : Game) (n : ℕ) : blindCFR A n = Orbit.state A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blindCFR,ih]
    let p := P A n
    let q := Q A n
    let p' := fun i => max 0 (p i + row A (mix p) (mix q) i)
    have e (i : Bool) : (∑ j, mix q j*A i j) = ∑ j, A i j*mix q j := by
      exact sum_congr rfl fun j _ => mul_comm _ _
    change blindStep A p q = (p',fun j => max 0 (q j+col A (mix p') (mix q) j))
    simp only [blindStep]
    simp_rw [e]
    refine Prod.ext rfl ?_
    funext j
    change max 0 (q j+((∑ i, mix p' i*(-A i j)) - ∑ h, mix q h*(∑ i, mix p' i*(-A i h)))) = _
    simp only [col,Orbit.transpose,mul_neg,sum_neg_distrib,sub_neg_eq_add,neg_add_eq_sub]

def blindGap (A : Game) (l sx sy : Bool) (k : ℝ) (n : ℕ) :=
  univ.sup' univ_nonempty (reward A
    (avg (policy l k) n (sample sx (fun t => mix (blindCFR A t).1)))
    (avg (policy l k) n (sample sy (fun t => mix (blindCFR A t).2))))

theorem cfrGap (A : Game) (l sx sy : Bool) (k : ℝ) (n : ℕ) :
    blindGap A l sx sy k n = recordedGap A l sx sy k n := by
  simp only [blindGap,cfrState];rfl

theorem cfrCounter : ∃ C : ℝ, 0 < C ∧ ∀ (l sx sy : Bool) (k : ℝ),
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*blindGap counter l sx sy k n)
      atTop (𝓝 (factor l (1/4)*C)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*blindGap counter l sx sy k n) atTop atTop := by
  have h : Far (1/4) (1/4) := ⟨by norm_num [OpenPair],counterN⟩
  obtain ⟨C,hc,e⟩ := h.recorded
  refine ⟨C,hc,fun l sx sy k => ?_⟩
  have g := e l sx sy k
  rw [show delta (1/4) (1/4) = 1/4 by norm_num [delta,power],show (1:ℝ)-1/4=3/4 by norm_num] at g
  simp only [cfrGap,counter]
  have hp := mul_pos (factorPos l _ (by norm_num : (0:ℝ)<1/4)) hc
  refine ⟨g,?_⟩
  have lim := lower (recordedGap counter l sx sy k) (3/4) 1 _ (by norm_num) (half_pos hp)
    (((tendsto_order.1 g).1 _ (half_lt_self hp)).mono fun _ u => u.le)
  simpa only [Real.rpow_one,counter] using lim

theorem polynomialLower {a b : ℝ} (op : OpenPair a b) (en : N (normal a b) a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ l : Bool, ∃ c₀ : ℝ, 0 < c₀ ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(1-η)*Gap (normal a b) l n) atTop (𝓝 c₀) := by
  obtain ⟨C,hc,g⟩ := result.1 _ _ op en
  exact ⟨_,deltaPos a b,fun l => ⟨_,mul_pos (factorPos l _ (deltaPos a b)) hc,g l⟩⟩
end Two
#print axioms Two.shiftedCertificate
#print axioms Two.cfrCounter
#print axioms Two.polynomialLower
