import TwoClassify
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM
structure Far (a b : ℝ) : Prop where
  op : OpenPair a b
  en : N (normal a b) a b
structure Tail (a b : ℝ) : Prop extends Far a b where
  hx : Tendsto (X (normal a b)) atTop (𝓝 a)
  hy : Tendsto (Y (normal a b)) atTop (𝓝 b)

lemma slowStep {f : SeqR} (hf : Tendsto f atTop atTop) (hm : Monotone f)
    (h : ∀ n, inc f n ≤ 16) : Tendsto (fun t => f t / f (t+1)) atTop (𝓝 1) := by
  have hr := hf.comp (tendsto_add_atTop_nat 1)
  have g := boundedRatio (u:=inc f) (B:=16) (fun t => by
    rw [abs_of_nonneg (show 0 ≤ inc f t from sub_nonneg.mpr (hm (Nat.le_succ t)))];exact h t) hr
  have l := g.const_sub 1
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with t ht
  change 1-(f (t+1)-f t)/f (t+1) = _
  rw [sub_div,div_self (show 0 < f (t+1) from ht).ne',sub_sub_cancel]

namespace Far
variable {a b : ℝ}
lemma hr (h : Far a b) : Tendsto (R (normal a b)) atTop atTop := (growth h.op h.en).1
lemma hs (h : Far a b) : Tendsto (S (normal a b)) atTop atTop := (growth h.op h.en).2.1
lemma hl (h : Far a b) : Tendsto (L a b) atTop atTop := (growth h.op h.en).2.2
lemma p0 (h : Far a b) : Tendsto (p a b) atTop (𝓝 0) := by
  simpa [p,div_eq_mul_inv] using (h.hr.inv_tendsto_atTop.const_mul (c a)).sqrt
lemma q0 (h : Far a b) : Tendsto (q a b) atTop (𝓝 0) := by
  simpa [q,div_eq_mul_inv] using (h.hs.inv_tendsto_atTop.const_mul (c b)).sqrt
lemma k0 (h : Far a b) : Tendsto (k a b) atTop (𝓝 0) := by
  simpa [k] using h.p0.mul h.q0
lemma slow (h : Far a b) :
    Tendsto (fun t => R (normal a b) t/R (normal a b) (t+1)) atTop (𝓝 1) ∧
    Tendsto (fun t => S (normal a b) t/S (normal a b) (t+1)) atTop (𝓝 1) := by
  have hg (n : ℕ) : inc (total (normal a b)) n ≤ 16 :=
    (compareInc _ _ h.op n).1.trans (by linarith only [stepCap _ _ h.op n])
  unfold inc total at hg
  exact ⟨slowStep h.hr (monoR _) (fun n => by unfold inc;linarith only [hg n,(Sp (normal a b) n).1]),
    slowStep h.hs (monoS _) (fun n => by unfold inc;linarith only [hg n,(Rp (normal a b) n).1])⟩
lemma valid (h : Far a b) : ∀ᶠ t in atTop, 0 < R (normal a b) t ∧ 0 < S (normal a b) t ∧
    0 < p a b t ∧ 0 < q a b t ∧ 0 < radius2 a b t ∧
    p a b t * u a b t = U a b t ∧ q a b t * v a b t = V a b t := by
  obtain ⟨_,_,e⟩ := coords h.op h.en
  filter_upwards [h.hr.eventually (eventually_gt_atTop 0),h.hs.eventually (eventually_gt_atTop 0),
    e] with n r s j
  exact ⟨r,s,j.1,j.2.1,j.2.2.2,mul_div_cancel₀ _ j.1.ne',mul_div_cancel₀ _ j.2.1.ne'⟩
end Far
namespace Tail
variable {a b : ℝ}
theorem split (h : Tail a b) :
    Tendsto (fun n => R (normal a b) n / L a b n) atTop (𝓝 (1/(2*radial a))) ∧
    Tendsto (fun n => S (normal a b) n / L a b n) atTop (𝓝 (1/(2*radial b))) := by
  let A := normal a b
  let f (t : ℕ) := radial a * R A t
  let g (t : ℕ) := radial b * S A t
  have hp := radpos a
  have hq := radpos b
  have lr := (facLim _ _ h.hx h.slow.1).div_const (radial a)
  have ls := (facLim _ _ h.hy h.slow.2).div_const (radial b)
  rw [mul_div_cancel_right₀ _ hp.ne'] at lr
  rw [mul_div_cancel_right₀ _ hq.ne'] at ls
  have z : Tendsto (fun n => f n / L a b n) atTop (𝓝 (2/(2+2))) := by
    refine splitLimit f g (value A) 2 2 (by norm_num) (by norm_num) _ _ lr ls
      (fun _ _ e => mul_le_mul_of_nonneg_left (monoR _ e) hp.le)
      (fun _ _ e => mul_le_mul_of_nonneg_left (monoS _ e) hq.le)
      h.hl (valueZero h.hx h.hy) (Eventually.of_forall (strictL h.op)) ?_
    filter_upwards [eventuallyIn h.hx h.op.1 h.op.2.1,eventuallyIn h.hy h.op.2.2.1 h.op.2.2.2.1,
      (tendsto_add_atTop_nat 1).eventually h.valid] with n ix iy pq
    have a1 : dx A n = fac (R A) (X A) n * inc (R A) n :=
      coefficient _ _ _ (posP A n) (posP A (n+1)) (p_step A n) pq.1 ix.1 ix.2
    have b1 : dy A n = fac (S A) (Y A) n * inc (S A) n :=
      coefficient _ _ _ (posQ A n) (posQ A (n+1)) (q_step A n) pq.2.1 iy.1 iy.2
    rw [inc,exchange,a1,b1]
    simp only [inc,f,g,A]
    field_simp;ring
  have w : Tendsto (fun n => g n / L a b n) atTop (𝓝 (1-2/(2+2))) := by
    apply (z.const_sub 1).congr'
    filter_upwards [h.hl.eventually (eventually_gt_atTop 0)] with t ht
    rw [eq_div_iff ht.ne',sub_mul,one_mul,div_mul_cancel₀ _ ht.ne',L]
    unfold f g A;ring
  constructor
  · have l := z.div_const (radial a)
    rw [show 2/(2+2)/radial a = 1/(2*radial a) by field_simp;ring] at l
    apply l.congr
    intro n
    dsimp only [f,A]
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  · have l := w.div_const (radial b)
    rw [show (1-2/(2+2))/radial b = 1/(2*radial b) by field_simp;ring] at l
    apply l.congr
    intro n
    dsimp only [g,A]
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
end Tail
end Two
#print axioms Two.Tail.split
