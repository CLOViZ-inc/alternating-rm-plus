import TwoTheorem
noncomputable section
namespace Two
open Filter Topology Real GlobalRM
def inc (z : ℕ → ℝ) (n : ℕ) := z (n+1)-z n
def flux (z : ℕ → ℝ) (p : ℝ) (n : ℕ) := inc z n * z n ^ (p-1)
def total (A : Game) (n : ℕ) := R A n + S A n
def Drift (z : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (flux z p) atTop (𝓝 C)
def L (a b : ℝ) (n : ℕ) :=
  radial a * R (normal a b) n + radial b * S (normal a b) n
def DriftLaw : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b →
  Drift (L a b) (power a b)

lemma totalNN (A : Game) (n : ℕ) : 0 ≤ total A n := add_nonneg (lenNN _) (lenNN _)
lemma totalMono (A : Game) : Monotone (total A) :=
  fun _ _ h => add_le_add (monoR A h) (monoS A h)
lemma eventuallyPositive {z : ℕ → ℝ} {p C : ℝ} (hn : ∀ t, 0 ≤ z t) (hp : 1 < p)
    (hc : 0 < C) (h : Tendsto (flux z p) atTop (𝓝 C)) :
    ∀ᶠ n in atTop, 0 < z n ∧ z n < z (n+1) := by
  filter_upwards [(tendsto_order.1 h).1 0 hc] with n hf
  have h₀ := pos_of_mul_pos_left hf (rpow_nonneg (hn n) (p-1))
  have h₁ := pos_of_mul_pos_right hf h₀.le
  refine ⟨lt_of_le_of_ne (hn _) ?_,sub_pos.mp h₀⟩
  intro eq
  rw [← eq, Real.zero_rpow (sub_pos.mpr hp).ne'] at h₁
  exact (lt_irrefl _) h₁

lemma genericTop (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n) (hmn : Monotone z)
    (p : ℝ) (hp : 1 < p) (h : Drift z p) :
    ¬ ∃ B : ℝ, ∀ n, z n ≤ B := by
  rintro ⟨B,hb⟩
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 _ (half_lt_self hc))
  let K := (B+1)^(p-1)
  have bp : 0 < B+1 := by linarith [show 0 ≤ B from (hz 0).trans (hb 0)]
  have kp : 0 < K := rpow_pos_of_pos bp _
  have step (t : ℕ) (ht : m ≤ t) : C/2/K ≤ z (t+1)-z t := by
    rw [div_le_iff₀ kp]
    have e : z t ≤ B := hb t
    exact (hm t ht).le.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (hz t) (show z t ≤ B+1 by linarith) (by linarith))
      (sub_nonneg.mpr (hmn (Nat.le_succ t))))
  have bnd (t : ℕ) : (t:ℝ)*(C/2/K) ≤ z (m+t) := by
    induction t with
    | zero => simpa using hz m
    | succ t ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [ih,step (m+t) (Nat.le_add_right m t)]
  have pos := div_pos (half_pos hc) kp
  obtain ⟨n,hn⟩ := exists_nat_gt (B/(C/2/K))
  exact not_lt_of_ge ((bnd n).trans (hb _)) ((div_lt_iff₀ pos).mp hn)

lemma driftSmall {z : ℕ → ℝ} {p C : ℝ} (hz : Tendsto z atTop atTop)
    (hp : 2 < p) (h : Tendsto (flux z p) atTop (𝓝 C)) :
    Tendsto (fun t => inc z t*z t) atTop (𝓝 0) ∧ Tendsto (inc z) atTop (𝓝 0) ∧
    Tendsto (fun t => z (t+1)/z t) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => z n ^ (p-2)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have h2 : 0 < p-2 := by linarith
    filter_upwards [hz.eventually (eventually_ge_atTop 0),
      hz.eventually (eventually_ge_atTop ((max b 0)^(1/(p-2))))] with t h₀ h₁
    exact (le_max_left b 0).trans ((Real.rpow_inv_le_iff_of_pos
      (le_max_right _ _) h₀ h2).mp (by simpa only [one_div] using h₁))
  have l := h.mul ht.inv_tendsto_atTop
  rw [mul_zero] at l
  have a : Tendsto (fun t => inc z t*z t) atTop (𝓝 0) := by
    apply l.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t he
    change inc z t * z t ^ (p-1) * (z t ^ (p-2))⁻¹ = _
    rw [mul_assoc,← div_eq_mul_inv,← Real.rpow_sub he,
      show p-1-(p-2) = 1 by ring,Real.rpow_one]
  have b : Tendsto (inc z) atTop (𝓝 0) := by
    have h1 := a.mul hz.inv_tendsto_atTop
    rw [mul_zero] at h1
    apply h1.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t he
    exact mul_inv_cancel_right₀ he.ne' _
  refine ⟨a,b,?_⟩
  have c := (b.mul hz.inv_tendsto_atTop).add_const 1
  rw [mul_zero,zero_add] at c
  apply c.congr'
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t he
  change (z (t+1)-z t)*(z t)⁻¹+1 = _
  rw [← div_eq_mul_inv,sub_div,div_self he.ne',sub_add_cancel]

lemma driftPower {z : ℕ → ℝ} {p C : ℝ} (hz : Tendsto z atTop atTop)
    (hp : 2 < p) (h : Tendsto (flux z p) atTop (𝓝 C)) :
    Tendsto (fun n => z (n+1)^p-z n^p) atTop (𝓝 (p*C)) := by
  have h1 := (driftSmall hz hp h).2.2
  have h2 := powCont h1 zero_lt_one p
  have low := (h.const_mul p).mul (h1.inv₀ one_ne_zero)
  have high := (h.const_mul p).mul h2
  rw [inv_one,mul_one] at low
  rw [one_rpow,mul_one] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  all_goals
    filter_upwards [hz.eventually (eventually_gt_atTop 0),
      (hz.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)] with n ha hb
    change 0 < z (n+1) at hb
    obtain ⟨l,u⟩ := powInc _ _ p ha hb (by linarith)
    have eq : z n ^ (p-1) = z n ^ p / z n := by rw [rpow_sub ha,Real.rpow_one]
    simp only [flux,inc,eq,inv_div,div_rpow hb.le ha.le]
  · rw [← mul_div_assoc,div_le_div_iff₀ hb (rpow_pos_of_pos ha _)] at l
    rw [show p * ((z (n+1)-z n)*(z n^p/z n))*(z n/z (n+1)) =
         p*(z (n+1)-z n)*z n^p/z (n+1) by field_simp; ring,div_le_iff₀ hb]
    linarith only [l]
  · rw [← mul_div_assoc,div_le_div_iff₀ (rpow_pos_of_pos hb _) ha] at u
    have hnp := rpow_pos_of_pos ha p
    rw [show p * ((z (n+1)-z n)*(z n^p/z n))*(z (n+1)^p/z n^p) =
         p*(z (n+1)-z n)*z (n+1)^p/z n by field_simp; ring,le_div_iff₀ ha]
    exact u

theorem driftLimit (z : ℕ → ℝ) (hn : ∀ t, 0 ≤ z t) (hz : Tendsto z atTop atTop)
    (p : ℝ) (hp : 2 < p) (h : Drift z p) :
    ∃ C : ℝ, 0 < C ∧ Scaled z (1/p) C := by
  obtain ⟨C,hC,lim⟩ := h
  have hh : Tendsto (fun n : ℕ => (z n)^p / (n:ℝ)) atTop (𝓝 (p*C)) := by
    apply stolz _ _ _ tendsto_natCast_atTop_atTop
    · exact Eventually.of_forall fun n => by norm_num
    · simpa using driftPower hz hp lim
  have pp : 0 < p := by linarith
  refine ⟨(p*C)^(1/p),by positivity,?_⟩
  apply (powCont hh (by positivity) (1/p)).congr'
  filter_upwards with n
  rw [Real.div_rpow (rpow_nonneg (hn n) _) (by positivity),← Real.rpow_mul (hn n),
      mul_one_div_cancel pp.ne',Real.rpow_one]

lemma radialBounds (z : ℝ) (hz : 0 < z ∧ z < 1) : 1/2 ≤ radial z ∧ radial z ≤ 1 := by
  have h := radsq z
  unfold AltRM.f at h
  constructor <;> nlinarith [radpos z,sq_nonneg (2*z-1),mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)]
lemma compareL {a b : ℝ} (h : OpenPair a b) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x+y ≤ 2*(radial a*x+radial b*y) ∧ radial a*x+radial b*y ≤ x+y := by
  obtain ⟨l,r⟩ := radialBounds a ⟨h.1,h.2.1⟩
  obtain ⟨u,v⟩ := radialBounds b ⟨h.2.2.1,h.2.2.2.1⟩
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right l hx,mul_le_mul_of_nonneg_right r hx,
    mul_le_mul_of_nonneg_right u hy,mul_le_mul_of_nonneg_right v hy]
lemma Lnonneg (a b : ℝ) (n : ℕ) : 0 ≤ L a b n :=
  add_nonneg (mul_nonneg (radpos _).le (lenNN _)) (mul_nonneg (radpos _).le (lenNN _))
lemma Lmono (a b : ℝ) : Monotone (L a b) := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left (monoR _ h) (radpos _).le)
    (mul_le_mul_of_nonneg_left (monoS _ h) (radpos _).le)
lemma compare (a b : ℝ) (h : OpenPair a b) (n : ℕ) :
    total (normal a b) n ≤ 2*L a b n ∧ L a b n ≤ total (normal a b) n :=
  compareL h _ _ (lenNN _) (lenNN _)
lemma compareInc (a b : ℝ) (h : OpenPair a b) (n : ℕ) :
    inc (total (normal a b)) n ≤ 2*inc (L a b) n ∧
    inc (L a b) n ≤ inc (total (normal a b)) n := by
  have e := compareL h _ _ (sub_nonneg.mpr (Rp (normal a b) n).1)
    (sub_nonneg.mpr (Sp (normal a b) n).1)
  unfold inc total L
  constructor <;> linarith only [e.1,e.2]
lemma driftTop {a b p : ℝ} (hab : OpenPair a b) (hp : 1 < p)
    (h : Drift (L a b) p) : ¬ Bounded (normal a b) := by
  rintro ⟨C,hc⟩
  exact genericTop _ (Lnonneg _ _) (Lmono _ _) _ hp h ⟨C,fun n => (compare _ _ hab n).2.trans (hc n)⟩
lemma Ltop {a b p : ℝ} (hp : 1 < p) (h : Drift (L a b) p) : Tendsto (L a b) atTop atTop := by
  apply (Lmono _ _).tendsto_atTop_atTop
  intro c
  by_contra! bad
  exact genericTop _ (Lnonneg _ _) (Lmono _ _) _ hp h ⟨c,fun n => (bad n).le⟩
lemma smallTotal {a b p : ℝ} (hab : OpenPair a b) (hp : 2 < p) (h : Drift (L a b) p) :
    let z := total (normal a b)
    Tendsto (fun n => inc z n * z n) atTop (𝓝 0) ∧ Tendsto (inc z) atTop (𝓝 0) := by
  have top := Ltop (by linarith) h
  obtain ⟨c,_,e⟩ := h
  obtain ⟨u,v,_⟩ := driftSmall top hp e
  have h1 := u.const_mul 4
  have h2 := v.const_mul 2
  rw [mul_zero] at h1 h2
  let z := total (normal a b)
  have hn (n : ℕ) : 0 ≤ inc z n := sub_nonneg.mpr (totalMono _ (Nat.le_succ n))
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    · exact Eventually.of_forall fun n => mul_nonneg (hn n) (totalNN _ n)
    · filter_upwards with n
      have aux := mul_le_mul (compareInc _ _ hab n).1 (compare _ _ hab n).1 (totalNN _ n)
        ((hn n).trans (compareInc _ _ hab n).1)
      exact aux.trans (by linarith)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall hn) (Eventually.of_forall fun n => (compareInc _ _ hab n).1)
end Two
#print axioms Two.driftLimit
#print axioms Two.smallTotal
