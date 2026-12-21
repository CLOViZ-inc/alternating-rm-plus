import TwoGap
noncomputable section
namespace Two
open Orbit Filter Topology Finset GlobalRM

def radial (z : ℝ) := Real.sqrt (AltRM.f z)
def coeff (z : ℝ) := (2*z-1)/radial z
def diff (p : Vec) := p true-p false
lemma fpos (z : ℝ) : 0 < AltRM.f z := by
  unfold AltRM.f; nlinarith [sq_nonneg (2*z-1)]
lemma radpos (z : ℝ) : 0 < radial z := Real.sqrt_pos.mpr (fpos z)
lemma radsq (z : ℝ) : radial z ^ 2 = AltRM.f z := Real.sq_sqrt (fpos z).le
lemma radialEq (p : Vec) (h : ∀ i, 0 ≤ p i) :
    len p = (p true+p false)*radial (mix p true) := by
  have hm := add_nonneg (h true) (h false)
  have h' : len p ^ 2 = ((p true+p false)*radial (mix p true)) ^ 2 := by
    rw [lenSq,mul_pow,radsq,AltRM.f,mul_add,← mul_pow,← mul_pow,
        ← (decomp p h).1,← (decomp p h).2]
  exact (sq_eq_sq₀ (lenNN _) (mul_nonneg hm (radpos _).le)).mp h'
lemma diffEq (p : Vec) (h : ∀ i, 0 ≤ p i) : diff p = len p * coeff (mix p true) := by
  rw [radialEq p h,coeff,mul_assoc,mul_div_cancel₀ _ (radpos _).ne']
  unfold diff
  linarith only [(decomp p h).1,(decomp p h).2]
lemma radLim {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => radial (x n)) atTop (𝓝 (radial a)) :=
  ((h.pow 2).add (((tendsto_const_nhds (x:=(1:ℝ))).sub h).pow 2)).sqrt
lemma coeffLim {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => coeff (x n)) atTop (𝓝 (coeff a)) :=
  ((h.const_mul 2).sub_const 1).div (radLim h) (radpos _).ne'
lemma diffLim (p : ℕ → Vec) {a d L : ℝ} (hp : ∀ t i, 0 ≤ p t i)
    (hx : Tendsto (fun n => mix (p n) true) atTop (𝓝 a))
    (hl : Scaled (fun n => len (p n)) d L) :
    Scaled (fun n => diff (p n)) d (L*coeff a) := by
  unfold Scaled at *
  apply (hl.mul (coeffLim hx)).congr'
  filter_upwards with t
  rw [diffEq _ (hp t)]
  ring
lemma unclip (p : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < len p)
    (hu : 0 < mix p true) (hv : mix p true < 1)
    (q : Vec) (he : p = upd q w) :
    diff p - diff q = w := by
  have h0 := h.trans_le (len_le p hp)
  have h1 := mul_pos h0 hu
  have h2 := mul_pos h0 (sub_pos.mpr hv)
  rw [← (decomp p hp).1] at h1
  rw [← (decomp p hp).2] at h2
  rw [he] at h1 h2 ⊢
  simp only [diff,upd,if_true,Bool.false_eq_true,if_false] at h1 h2 ⊢
  rw [max_eq_right (lt_of_not_ge (fun h' => by rwa [max_eq_left h',lt_self_iff_false] at h1)).le,
      max_eq_right (lt_of_not_ge (fun h' => by rwa [max_eq_left h',lt_self_iff_false] at h2)).le]
  ring

theorem componentLimit (p : ℕ → Vec) (w : ℕ → ℝ) {a d L : ℝ}
    (ha : 0 < a ∧ a < 1) (hd : 0 < d) (hL : 0 < L)
    (hp : ∀ t i, 0 ≤ p t i) (he : ∀ t, p (t+1) = upd (p t) (w t))
    (hx : Tendsto (fun n => mix (p n) true) atTop (𝓝 a))
    (hl : Scaled (fun n => len (p n)) d L) :
    Scaled (partialSum w) d (L*coeff a) := by
  apply fromDiff w _ hd (diffLim p hp hx hl)
  have h1 := (tendsto_order.1 hx).1 0 ha.1
  have h2 := (tendsto_order.1 hx).2 1 ha.2
  have h3 := (tendsto_order.1 hl).1 0 hL
  have hs := tendsto_add_atTop_nat 1
  filter_upwards [hs.eventually h1,hs.eventually h2,hs.eventually h3] with t h' h'' h'''
  have ht : 0 < len (p (t+1)) / ((t+1:ℕ):ℝ)^d := h'''
  have hpos := (div_pos_iff_of_pos_right (by positivity : 0 < ((t+1:ℕ):ℝ)^d)).mp ht
  exact unclip _ _ (hp _) hpos h' h'' _ (he t)

def Regime (a b d : ℝ) : Prop :=
  Tendsto (X (normal a b)) atTop (𝓝 a) ∧ Tendsto (Y (normal a b)) atTop (𝓝 b) ∧
  ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Scaled (R (normal a b)) d L ∧ Scaled (S (normal a b)) d M

def Rate (a b d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l, Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*Gap (normal a b) l n)
    atTop (𝓝 (factor l d * C))
lemma coeffNE (z : ℝ) (h : z ≠ 1/2) : coeff z ≠ 0 :=
  div_ne_zero (by intro hz;apply h;linarith) (radpos z).ne'
theorem readout {a b d : ℝ} (h : OpenPair a b) (hd : 0 < d)
    (reg : Regime a b d) : Rate a b d := by
  obtain ⟨hx,hy,L,M,hL,hM,hl,hm⟩ := reg
  let A := normal a b
  have hv := componentLimit (P A) (V a b) ⟨h.1,h.2.1⟩ hd hL (posP A)
    (fun t => by rw [p_step,formulaD];rfl) hx hl
  have hu := componentLimit (Q A) (fun t => -U a b (t+1)) ⟨h.2.2.1,h.2.2.2.1⟩ hd hM (posQ A)
    (fun t => by simp only [A,q_step,formulaE,U,neg_sub]) hy hm
  have hu' : Scaled (partialSum (fun t => U a b (t+1))) d (-(M*coeff b)) := by
    unfold Scaled at *
    apply hu.neg.congr'
    filter_upwards with n
    simp [partialSum,sum_neg_distrib,neg_div]
  have hs := shiftPrefix (U a b) _ _ hd hu' (a-a) (hx.sub_const a)
  refine ⟨_,phiPos a b _ _ h ?_,gapLimit hd hs hv⟩
  rcases h.2.2.2.2 with ha|hb
  · exact .inr (mul_ne_zero hL.ne' (coeffNE a ha))
  · exact .inl (neg_ne_zero.mpr (mul_ne_zero hM.ne' (coeffNE b hb)))
end Two
#print axioms Two.componentLimit
#print axioms Two.readout
