import TwoLast
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit
lemma coefficient (p q : Vec) (w : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (he : q = upd p w) (hl : 0 < len q) (hx : 0 < mix q true) (hy : mix q true < 1) :
    w * (mix q true-mix p true) =
      radial (mix q true) * (1+len p/len q) * (len q-len p) := by
  have h0 := hl.trans_le (len_le q hq)
  have h1 := mul_pos h0 hx
  have h2 := mul_pos h0 (sub_pos.mpr hy)
  rw [← (decomp q hq).1] at h1
  rw [← (decomp q hq).2] at h2
  have qt : q true = p true + (1-mix p true)*w := by
    rw [he] at h1 ⊢
    exact max_eq_right (le_of_not_ge fun a => by rw [show upd p w true = 0 from max_eq_left a] at h1; exact (lt_irrefl _) h1)
  have qf : q false = p false - mix p true*w := by
    rw [he] at h2 ⊢
    simp only [upd,if_false,Bool.false_eq_true,zero_sub,neg_mul,← sub_eq_add_neg] at h2 ⊢
    exact max_eq_right (le_of_not_ge fun a => by rw [max_eq_left a] at h2; exact (lt_irrefl _) h2)
  have eq : (q true+q false)*(w * (mix q true - mix p true)) = len q^2-len p^2 := by
    rw [lenSq,lenSq]
    linear_combination -w * (decomp q hq).1 - w * (decomp p hp).1 -
      (q true+p true) * qt - (q false+p false) * qf
  apply mul_left_cancel₀ h0.ne'
  rw [eq,← mul_assoc,← mul_assoc,← radialEq q hq, mul_add,mul_one,mul_div_cancel₀ _ hl.ne']
  ring

lemma ratioSucc (f g : ℕ → ℝ) (hf : Tendsto f atTop atTop) (hm : Monotone f)
    (hb : ∀ t, inc f t ≤ inc g t) (hg : Tendsto (inc g) atTop (𝓝 0)) :
    Tendsto (fun n => f n/f (n+1)) atTop (𝓝 1) := by
  have he : Tendsto (inc f) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun n => sub_nonneg.mpr (hm (Nat.le_succ n))) (Eventually.of_forall hb)
  have hpos := hf.comp (tendsto_add_atTop_nat 1)
  have e := (tendsto_const_nhds (x:=(1:ℝ))).sub (he.mul hpos.inv_tendsto_atTop)
  rw [mul_zero,sub_zero] at e
  apply e.congr'
  filter_upwards [hpos.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < f (n+1) at hn
  change 1-(f (n+1)-f n)*(f (n+1))⁻¹ = _
  rw [← div_eq_mul_inv,sub_div,div_self hn.ne',sub_sub_cancel]

def fac (f v : ℕ → ℝ) (t : ℕ) := radial (v (t+1))*(1+f t/f (t+1))
lemma facLim (f v : ℕ → ℝ) {a : ℝ} (hv : Tendsto v atTop (𝓝 a))
    (h : Tendsto (fun n => f n/f (n+1)) atTop (𝓝 1)) :
    Tendsto (fac f v) atTop (𝓝 (2*radial a)) := by
  have hs := (radLim hv).comp (tendsto_add_atTop_nat 1)
  rw [show 2*radial a = radial a*(1+1) by ring]
  exact hs.mul (h.const_add 1)

lemma splitLimit (f g V : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hf : Monotone f) (hg : Monotone g)
    (htop : Tendsto (fun n => f n+g n) atTop atTop)
    (hv : Tendsto V atTop (𝓝 0))
    (hi : ∀ᶠ t in atTop, f t+g t < f (t+1)+g (t+1))
    (he : ∀ᶠ t in atTop, inc V t = x t * inc f t - y t * inc g t) :
    Tendsto (fun n => f n/(f n+g n)) atTop (𝓝 (b/(a+b))) := by
  let F := fun n => (a+b)*f n - b*(f n+g n) - V n
  let G := fun n => f n+g n
  have hr : Tendsto (fun n => F n / G n) atTop (𝓝 0) := by
    apply stolz _ _ _ htop hi
    have hlim := ((hx.sub_const a).abs).add ((hy.sub_const b).abs)
    simp only [sub_self,abs_zero,add_zero] at hlim
    have low := hlim.neg
    rw [neg_zero] at low
    have bound : ∀ᶠ n in atTop, |(F (n+1)-F n)/(G (n+1)-G n)| ≤ |x n-a|+|y n-b| := by
      filter_upwards [hi,he] with n hn hen
      have eq : F (n+1)-F n = (a-x n)*inc f n + (y n-b)*inc g n := by
        unfold F inc at *
        linarith only [hen]
      have h₁ : 0 ≤ inc f n := sub_nonneg.mpr (hf (Nat.le_succ n))
      have h₂ : 0 ≤ inc g n := sub_nonneg.mpr (hg (Nat.le_succ n))
      rw [abs_div,abs_of_pos (show 0 < G (n+1)-G n from sub_pos.mpr hn),
        div_le_iff₀ (show 0 < G (n+1)-G n from sub_pos.mpr hn),eq]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,abs_sub_comm a (x n),
          show G (n+1)-G n = inc f n + inc g n by unfold G inc;ring]
      nlinarith only [mul_nonneg (abs_nonneg (x n-a)) h₂,mul_nonneg (abs_nonneg (y n-b)) h₁]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low hlim
      (bound.mono fun _ hh => (abs_le.mp hh).1) (bound.mono fun _ hh => (abs_le.mp hh).2)
  have l := (((hr.add (hv.mul htop.inv_tendsto_atTop)).add_const b).div_const (a+b))
  rw [mul_zero,zero_add,zero_add] at l
  apply l.congr'
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with n hn
  have hp := add_pos ha hb
  change (((a+b)*f n-b*(f n+g n)-V n)/(f n+g n)+V n*(f n+g n)⁻¹+b)/(a+b) = _
  field_simp
  ring
end Two
