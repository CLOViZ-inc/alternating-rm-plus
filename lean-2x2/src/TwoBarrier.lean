import TwoCoercive
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit

lemma quadBounds (c d x y k : ℝ) (hc : 15/32 ≤ c ∧ c ≤ 1)
    (hd : 15/32 ≤ d ∧ d ≤ 1) (hk : 0 ≤ k ∧ k^2 ≤ 3) :
    (x^2+y^2)/32 ≤ c*x^2+d*y^2+k*x*y/2 ∧
    c*x^2+d*y^2+k*x*y/2 ≤ 2*(x^2+y^2) := by
  have hb : 0 ≤ 7/4-k := by nlinarith [hk.1,hk.2]
  have h1 := mul_nonneg hb (add_nonneg (sq_nonneg x) (sq_nonneg y))
  constructor
  · linarith only [h1,mul_nonneg hk.1 (sq_nonneg (x+y)),
      mul_le_mul_of_nonneg_right hc.1 (sq_nonneg x),mul_le_mul_of_nonneg_right hd.1 (sq_nonneg y)]
  · linarith only [h1,mul_nonneg hk.1 (sq_nonneg (x-y)),sq_nonneg x,sq_nonneg y,
      mul_le_mul_of_nonneg_right hc.2 (sq_nonneg x),mul_le_mul_of_nonneg_right hd.2 (sq_nonneg y)]

theorem compactEnergy {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) :
    Tendsto (J a b) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, 0 < radius2 a b t ∧ radius2 a b t / 32 ≤ J a b t ∧ J a b t ≤ 2*radius2 a b t := by
  obtain ⟨p₀,q₀,_,_,hk,hp,hq,hu,hv⟩ := boundedCoord ho hn hb
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  obtain ⟨bx',by'⟩ := polyLimit hk (hp.mul hq) (hp.const_mul (mu a)) (hq.const_mul (mu b)) hu hv
  have f : Tendsto (jx a b) atTop (𝓝 (1/2)) := by
    have g := (hcoeffLimit hx).add bx'
    rw [add_zero] at g; exact g
  have g : Tendsto (jy a b) atTop (𝓝 (1/2)) := by
    have g := (hcoeffLimit hy).add by'
    rw [add_zero] at g; exact g
  have bounds {z : ℕ → ℝ} (h : Tendsto z atTop (𝓝 (1/2))) :
      ∀ᶠ t in atTop, 15/32 ≤ z t ∧ z t ≤ 1 := by
    filter_upwards [(tendsto_order.1 h).1 (15/32) (by norm_num),
      (tendsto_order.1 h).2 1 (by norm_num)] with n u v
    exact ⟨u.le,v.le⟩
  obtain ⟨M,hM,hh⟩ := coords ho hn
  obtain ⟨n,hr,hs,_⟩ := hn
  have he : ∀ᶠ t in atTop,
      0 < radius2 a b t ∧ radius2 a b t/32 ≤ J a b t ∧ J a b t ≤ 2*radius2 a b t := by
    filter_upwards [hh,eventually_ge_atTop n,bounds f,bounds g] with t h ht fc gc
    rw [jExact ho _ (hr.trans_le (monoR _ ht)) (hs.trans_le (monoS _ ht))]
    exact ⟨h.2.2.2,quadBounds _ _ _ _ _ fc gc ⟨(mul_pos h.1 h.2.1).le,h.2.2.1.trans hM.le⟩⟩
  have hz := ((hu.pow 2).add (hv.pow 2)).const_mul 2
  norm_num at hz
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (he.mono fun _ h => (div_pos h.1 (by norm_num)).le.trans h.2.1)
    (he.mono fun _ h => h.2.2),he⟩

lemma barrierZero (f z : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hm : Monotone z) (hb : ∃ B, ∀ n, z n ≤ B)
    (hz : Tendsto z atTop (𝓝 (⨆ i, z i)))
    (hf : Tendsto f atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < f n)
    (he : ∀ᶠ n in atTop, f n - f (n+1) ≤ C*f n*inc z n) : False := by
  have hi : Tendsto (inc z) atTop (𝓝 0) := by
    have e := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
    rw [sub_self] at e;exact e
  have hsmall := hi.const_mul C
  rw [mul_zero] at hsmall
  obtain ⟨l,hl⟩ := increments (fun t => log (f t) + 2*C*z t) (by
    filter_upwards [he,hp,(tendsto_order.1 hsmall).2 (1/2) (by norm_num)] with n h hn hd
    have hh : f n ≤ 2*f (n+1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hd.le hn.le,h]
    have hn' : 0 < f (n+1) := by linarith
    have hy := Real.log_le_sub_one_of_pos (div_pos hn hn')
    rw [Real.log_div hn.ne' hn'.ne'] at hy
    have hq : f n/f (n+1) ≤ 1+2*C*inc z n := by
      rw [div_le_iff₀ hn']
      have hnz : 0 ≤ inc z n := sub_nonneg.mpr (hm (Nat.le_succ n))
      linarith only [h,mul_le_mul_of_nonneg_left hh (mul_nonneg hc hnz)]
    unfold inc at hq
    linarith only [hy,hq])
  obtain ⟨B,hB⟩ := hb
  obtain ⟨n,hn,hn',hs⟩ :=
    (hl.and (hp.and ((tendsto_order.1 hf).2 _ (exp_pos (l-2*C*B))))).exists
  have e : l-2*C*B ≤ log (f n) := by nlinarith only [hn,mul_le_mul_of_nonneg_left (hB n) hc]
  exact not_lt_of_ge ((exp_le_exp.mpr e).trans_eq (exp_log hn')) hs

/-- The local estimate needed to rule out a bounded orbit. It requires
only a one-sided bound, without a limit or an explicit growth rate. -/
def LocalLoss (a b : ℝ) : Prop := Bounded (normal a b) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, J a b n - J a b (n+1) ≤
    C * radius2 a b n * inc (L a b) n

theorem unboundedOfLocal {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (h : LocalLoss a b) : ¬ Bounded (normal a b) := by
  intro hb
  obtain ⟨C,hc,hstep⟩ := h hb
  obtain ⟨hl,hpos⟩ := compactEnergy ho hn hb
  obtain ⟨B,hB⟩ := hb
  have bound (n : ℕ) : L a b n ≤ B := (compare a b ho n).2.trans (hB n)
  have limit := tendsto_atTop_ciSup (Lmono a b) (show BddAbove (Set.range (L a b))
    from ⟨B, by rintro _ ⟨i,rfl⟩;exact bound i⟩)
  apply barrierZero (J a b) (L a b) (32*C) (by positivity) (Lmono a b) ⟨B,bound⟩ limit hl
  · exact hpos.mono fun _ e => lt_of_lt_of_le (by linarith [e.1]) e.2.1
  · filter_upwards [hpos,hstep] with n e g
    have hi : 0 ≤ inc (L a b) n := sub_nonneg.mpr (Lmono a b (Nat.le_succ n))
    exact g.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left e.2.1 hc]) hi)
end Two
#print axioms Two.compactEnergy
#print axioms Two.unboundedOfLocal
