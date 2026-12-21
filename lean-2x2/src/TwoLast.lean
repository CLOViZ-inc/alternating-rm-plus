import TwoDrift
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit

/-- The individual regret increments are bounded by the increase of squared
length, including clipped rounds. No large-n approximation. -/
lemma gain (p : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i) (i : Bool) :
    (index i - mix p true)*w ≤ Real.sqrt (len (upd p w)^2 - len p^2) := by
  let q := upd p w
  have h (j : Bool) : (index j - mix p true)*w ≤ q j-p j :=
    le_sub_iff_add_le'.mpr (le_max_right _ _)
  have he : p true*((index true-mix p true)*w) + p false*((index false-mix p true)*w) = 0 := by
    simp only [index,if_true,if_false,Bool.false_eq_true]
    linear_combination w * (decomp p hp).1
  have hn : 0 ≤ p true*(q true-p true)+p false*(q false-p false) := by
    rw [← he]
    exact add_le_add (mul_le_mul_of_nonneg_left (h true) (hp _))
      (mul_le_mul_of_nonneg_left (h false) (hp _))
  apply (h i).trans
  have hh : (q i-p i)^2 ≤ len q^2 - len p^2 := by
    rw [lenSq,lenSq]
    cases i <;> nlinarith only [hn,sq_nonneg (q true-p true),sq_nonneg (q false-p false)]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))

def cost (A : Game) (t : ℕ) :=
  Real.sqrt (R A (t+1)^2-R A t^2) + Real.sqrt (S A (t+1)^2-S A t^2)

theorem currentGap (a b : ℝ) (t : ℕ) :
    phi a b (U a b (t+1)) (V a b t) ≤ cost (normal a b) t := by
  let A := normal a b
  obtain ⟨i,hi⟩ := best a (V a b t)
  obtain ⟨j,hj⟩ := best b (-U a b (t+1))
  have h1 : (index i-X A t)*V a b t ≤ Real.sqrt (R A (t+1)^2-R A t^2) := by
    unfold R
    rw [p_step,formulaD]
    exact gain _ _ (posP A t) i
  have h2 : (index j-Y A t)*(-U a b (t+1)) ≤ Real.sqrt (S A (t+1)^2-S A t^2) := by
    unfold S
    rw [q_step,formulaE,U,neg_sub]
    exact gain _ _ (posQ A t) j
  have hm : 0 ≤ D A t*(X A (t+1)-X A t) := by
    change 0 ≤ dx A t
    linarith only [(Rp A t).1,(Rp A t).2.1]
  rw [formulaD] at hm
  rw [phi,hi,hj]
  unfold A at *
  unfold cost U V at *
  linarith only [h1,h2,hm]

lemma sqStep (r s u v : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : r ≤ u) (hv : s ≤ v) :
    0 ≤ u^2-r^2 ∧ u^2-r^2 ≤ (u+v)^2-(r+s)^2 := by
  constructor <;> nlinarith [mul_le_mul hu hv hs (hr.trans hu)]
lemma costLimit {a b : ℝ} (hab : OpenPair a b) (p : ℝ) (hp : 2 < p) (h : Drift (L a b) p) :
    Tendsto (cost (normal a b)) atTop (𝓝 0) := by
  let A := normal a b
  obtain ⟨ha,hb⟩ := smallTotal hab hp h
  have ht' : Tendsto (fun t => total A (t+1)^2-total A t^2) atTop (𝓝 0) := by
    have he := (ha.const_mul 2).add (hb.pow 2)
    norm_num at he
    apply he.congr'
    filter_upwards with t
    unfold inc;ring
  have l : Tendsto (fun t => R A (t+1)^2-R A t^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    · exact Eventually.of_forall fun t => (sqStep _ _ _ _ (lenNN _) (lenNN _) (Rp A t).1 (Sp A t).1).1
    · exact Eventually.of_forall fun t => (sqStep _ _ _ _ (lenNN _) (lenNN _) (Rp A t).1 (Sp A t).1).2
  have r : Tendsto (fun t => S A (t+1)^2-S A t^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    · exact Eventually.of_forall fun t => (sqStep _ _ _ _ (lenNN _) (lenNN _) (Sp A t).1 (Rp A t).1).1
    · filter_upwards with t
      unfold total
      rw [add_comm (R A (t+1)),add_comm (R A t)]
      exact (sqStep _ _ _ _ (lenNN _) (lenNN _) (Sp A t).1 (Rp A t).1).2
  simpa only [Real.sqrt_zero,zero_add] using l.sqrt.add r.sqrt

lemma sideLimit (z : ℕ → ℝ) (a : ℝ) (h : 0 < a ∧ a < 1)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (hz : ∀ t, side a (z t) ≤ g t) :
    Tendsto z atTop (𝓝 0) := by
  have hl := (hg.neg).div_const a
  have hu := hg.div_const (1-a)
  rw [neg_zero,zero_div] at hl
  rw [zero_div] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with t
    apply (div_le_iff₀ h.1).mpr
    have e := (le_max_right _ _).trans (hz t)
    linarith only [e]
  · filter_upwards with t
    rw [le_div_iff₀ (sub_pos.mpr h.2),mul_comm]
    exact (le_max_left _ _).trans (hz t)
theorem lastLimit {a b : ℝ} (h : OpenPair a b) (p : ℝ) (hp : 2 < p)
    (hd : Drift (L a b) p) :
    Tendsto (X (normal a b)) atTop (𝓝 a) ∧ Tendsto (Y (normal a b)) atTop (𝓝 b) := by
  have hc := costLimit h p hp hd
  obtain ⟨a₁,a₂,b₁,b₂,_⟩ := h
  have hv := sideLimit (V a b) a ⟨a₁,a₂⟩ _ hc fun t =>
    (le_add_of_nonneg_right (sideNonneg b (-U a b (t+1)) ⟨b₁,b₂⟩)).trans (currentGap a b t)
  have hu := sideLimit (fun t => -U a b (t+1)) b ⟨b₁,b₂⟩ _ hc fun t =>
    (le_add_of_nonneg_left (sideNonneg a (V a b t) ⟨a₁,a₂⟩)).trans (currentGap a b t)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [Function.comp_def,U] using hu.neg.add_const a
  · simpa [V] using hv.add_const b
end Two
#print axioms Two.currentGap
#print axioms Two.lastLimit
