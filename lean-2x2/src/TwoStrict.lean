import TwoJoin
noncomputable section
namespace Two
open Orbit GlobalRM Real Filter Topology

lemma noMove (p : Vec) (hp : ∀ i, 0 ≤ p i) : upd p 0 = p := by
  funext i
  simp only [upd,mul_zero,add_zero,max_eq_right (hp i)]
lemma rowRest (a b : ℝ) (t : ℕ) (h : Y (normal a b) t = b) :
    X (normal a b) (t+1) = X (normal a b) t := by
  unfold X x
  rw [p_step,formulaD,h,sub_self,noMove _ (posP _ _)]
lemma colRest (a b : ℝ) (t : ℕ) (h : X (normal a b) (t+1) = a) :
    Y (normal a b) (t+1) = Y (normal a b) t := by
  unfold Y y
  rw [q_step,formulaE,h,sub_self,noMove _ (posQ _ _)]

theorem unattainable {a b : ℝ} (h : OpenPair a b) (t : ℕ)
    (hx : X (normal a b) t = a) (hy : Y (normal a b) t = b) : False := by
  induction t with
  | zero =>
    rw [zeroX] at hx
    rw [zeroY] at hy
    exact h.2.2.2.2.elim (fun g => g hx.symm) (fun g => g hy.symm)
  | succ n ih =>
    have he := (colRest _ _ n hx).symm.trans hy
    exact ih ((rowRest _ _ n he).symm.trans hx) he

lemma currentPos {a b : ℝ} (h : OpenPair a b) (t : ℕ) :
    0 < phi a b (U a b (t+1)) (V a b t) := by
  apply phiPos _ _ _ _ h
  by_contra! hz
  have ee := sub_eq_zero.mp hz.2
  exact unattainable h t ((rowRest _ _ t ee).symm.trans (sub_eq_zero.mp hz.1)) ee

theorem strictL {a b : ℝ} (h : OpenPair a b) (t : ℕ) : L a b t < L a b (t+1) := by
  let A := normal a b
  have hc : 0 < cost A t := (currentPos h t).trans_le (currentGap a b t)
  have ht : 0 < inc (total A) t := by
    by_contra! hn
    unfold inc total at hn
    have hr : R A (t+1) = R A t := by linarith [(Rp A t).1,(Sp A t).1]
    have hs : S A (t+1) = S A t := by linarith [(Rp A t).1,(Sp A t).1]
    simp only [cost,hr,hs,sub_self,sqrt_zero,zero_add,lt_self_iff_false] at hc
  have hi := ht.trans_le (compareInc _ _ h t).1
  exact sub_pos.mp (pos_of_mul_pos_right hi (by norm_num))

theorem fluxPositive {a b : ℝ} (h : OpenPair a b) (p : ℝ) (t : ℕ) (ht : 0 < t) :
    0 < flux (L a b) p t :=
  mul_pos (sub_pos.mpr (strictL h t))
    (Real.rpow_pos_of_pos ((Lnonneg _ _ 0).trans_lt ((strictL h 0).trans_le (Lmono a b ht))) _)

lemma probDiff (A : Game) (n t : ℕ) :
    |X A n-X A t| ≤ 1 ∧ |Y A n-Y A t| ≤ 1 := by
  unfold X Y
  have p := in01 (stateX A n)
  have q := in01 (stateX A t)
  have u := in01 (stateY A n)
  have v := in01 (stateY A t)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma stepCap (a b : ℝ) (h : OpenPair a b) (n : ℕ) : inc (L a b) n ≤ 8 := by
  let A := normal a b
  have hd : |D A n| ≤ 1 := by
    rw [formulaD,abs_le]
    obtain ⟨p,q⟩ := in01 (stateY A n)
    change -1 ≤ Y A n-b ∧ Y A n-b ≤ 1
    change 0 ≤ Y A n at p
    change Y A n ≤ 1 at q
    constructor <;> linarith [h.2.2.1,h.2.2.2.1]
  have he : |E A n| ≤ 1 := by
    rw [formulaE,abs_le]
    obtain ⟨p,q⟩ := in01 (stateX A (n+1))
    change -1 ≤ a-X A (n+1) ∧ a-X A (n+1) ≤ 1
    change 0 ≤ X A (n+1) at p
    change X A (n+1) ≤ 1 at q
    constructor <;> linarith [h.1,h.2.1]
  have u : dx A n ≤ 1 := (le_abs_self _).trans (by
    rw [dx,abs_mul];exact mul_le_one₀ hd (abs_nonneg _) (probDiff A (n+1) n).1)
  have v : dy A n ≤ 1 := (le_abs_self _).trans (by
    rw [dy,abs_mul];exact mul_le_one₀ he (abs_nonneg _) (probDiff A (n+1) n).2)
  apply (compareInc _ _ h n).2.trans
  change R A (n+1)+S A (n+1)-(R A n+S A n) ≤ 8
  linarith only [u,v,(Rp A n).2.1,(Sp A n).2.1]
end Two
#print axioms Two.strictL
#print axioms Two.stepCap
