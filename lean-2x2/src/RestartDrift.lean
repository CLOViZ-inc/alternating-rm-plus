import RestartBase
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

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
    exact gain _ _ (seedposP A t) i
  have h2 : (index j-Y A t)*(-U a b (t+1)) ≤ Real.sqrt (S A (t+1)^2-S A t^2) := by
    unfold S
    rw [q_step,formulaE,U,neg_sub]
    exact gain _ _ (seedposQ A t) j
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

lemma valueZero {a b : ℝ} (h : Tendsto (X (normal a b)) atTop (𝓝 a))
    (g : Tendsto (Y (normal a b)) atTop (𝓝 b)) :
    Tendsto (value (normal a b)) atTop (𝓝 0) := by
  have e := (h.sub_const a).mul (g.sub_const b)
  simp only [sub_self,mul_zero] at e
  apply e.congr'
  filter_upwards with n
  simp only [value,pay,dot,Fintype.sum_bool,xf,yf,normal,index,if_true,if_false,Bool.false_eq_true,X,Y]
  ring
lemma eventuallyIn {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a))
    (ha : 0 < a) (hb : a < 1) :
    ∀ᶠ t in atTop, 0 < f (t+1) ∧ f (t+1) < 1 :=
  (tendsto_add_atTop_nat 1).eventually (((tendsto_order.1 h).1 0 ha).and ((tendsto_order.1 h).2 1 hb))

theorem ratioFromDrift {a b p : ℝ} (hab : OpenPair a b) (hp : 2 < p)
    (h : Drift (L a b) p) :
    Tendsto (fun t => R (normal a b) t / total (normal a b) t) atTop
      (𝓝 (2*radial b/(2*radial a+2*radial b))) := by
  let A := normal a b
  obtain ⟨hx,hy⟩ := lastLimit hab p hp h
  obtain ⟨hr,hs⟩ := divergent A (driftTop hab (by linarith) h)
  have ht : Tendsto (total A) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (lenNN _)) hr
  obtain ⟨C,hC,lim⟩ := h
  have hdt := (smallTotal hab hp ⟨C,hC,lim⟩).2
  have ht' := eventuallyPositive (Lnonneg _ _) (show 1 < p by linarith) hC lim
  have hstrict : ∀ᶠ t in atTop, total A t < total A (t+1) := by
    filter_upwards [ht'] with t ht
    exact sub_pos.mp ((sub_pos.mpr ht.2).trans_le (compareInc _ _ hab t).2)
  have lr := ratioSucc (R A) (total A) hr (monoR _) (fun t => by
    unfold inc total;linarith only [(Sp A t).1]) hdt
  have ls := ratioSucc (S A) (total A) hs (monoS _) (fun t => by
    unfold inc total;linarith only [(Rp A t).1]) hdt
  refine splitLimit (R A) (S A) (value A) _ _ (mul_pos (by norm_num) (radpos _))
    (mul_pos (by norm_num) (radpos _)) _ _ (facLim _ _ hx lr) (facLim _ _ hy ls)
    (monoR A) (monoS A) ht (valueZero hx hy) hstrict ?_
  filter_upwards [eventuallyIn hx hab.1 hab.2.1,eventuallyIn hy hab.2.2.1 hab.2.2.2.1,
    (tendsto_add_atTop_nat 1).eventually (hr.eventually (eventually_gt_atTop 0)),
    (tendsto_add_atTop_nat 1).eventually (hs.eventually (eventually_gt_atTop 0))] with n ix iy rp sp
  have a1 : dx A n = fac (R A) (X A) n * inc (R A) n :=
    coefficient _ _ _ (seedposP A n) (seedposP A (n+1)) (p_step A n) rp ix.1 ix.2
  have b1 : dy A n = fac (S A) (Y A) n * inc (S A) n :=
    coefficient _ _ _ (seedposQ A n) (seedposQ A (n+1)) (q_step A n) sp iy.1 iy.2
  exact (exchange A n).trans (by rw [a1,b1])

theorem regimeFromDrift {a b p : ℝ} (hab : OpenPair a b) (hp : 2 < p)
    (h : Drift (L a b) p) :
    Regime a b (1/p) := by
  let A := normal a b
  obtain ⟨hx,hy⟩ := lastLimit hab p hp h
  have hr := (divergent A (driftTop hab (by linarith) h)).1
  have ht : Tendsto (total A) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (lenNN _)) hr
  obtain ⟨D,dp,ld⟩ := driftLimit _ (Lnonneg _ _) (Ltop (by linarith) h) p hp h
  have hrat := ratioFromDrift hab hp h
  let r := 2*radial b/(2*radial a+2*radial b)
  have hp1 := radpos a
  have hp2 := radpos b
  have rp : 0 < r := by unfold r;positivity
  have rq : 0 < 1-r := sub_pos.mpr ((div_lt_one (by positivity :
    0 < 2*radial a+2*radial b)).mpr (by linarith))
  let u := radial a*r + radial b*(1-r)
  have up : 0 < u := add_pos (mul_pos hp1 rp) (mul_pos hp2 rq)
  have ul : Tendsto (fun n => L a b n / total A n) atTop (𝓝 u) := by
    apply ((hrat.const_mul (radial a)).add
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hrat).const_mul (radial b))).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have e : 1 - R A n / total A n = S A n / total A n := by
      apply (eq_div_iff hn.ne').mpr
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',total,add_sub_cancel_left]
    change radial a * (R A n / total A n) + radial b * (1-R A n / total A n) = _
    rw [e,← mul_div_assoc,← mul_div_assoc,← add_div]
    rfl
  let C := D/u
  have cp := div_pos dp up
  have lc : Scaled (total A) (1/p) C := by
    unfold Scaled at *
    apply (ld.div ul up.ne').congr'
    filter_upwards [(Ltop (by linarith) h).eventually (eventually_gt_atTop 0)] with n hn
    change L a b n / (n:ℝ)^(1/p) / (L a b n / total A n) = _
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
  refine ⟨hx,hy,r*C,(1-r)*C,mul_pos rp cp,mul_pos rq cp,?_,?_⟩
  · unfold Scaled at *
    apply (hrat.mul lc).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change R A n / total A n * (total A n / _) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  · unfold Scaled at *
    apply (((tendsto_const_nhds (x:=(1:ℝ))).sub hrat).mul lc).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change (1-R A n / total A n) * (total A n / _) = _
    rw [← mul_div_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',total,add_sub_cancel_left]



lemma noMove (p : Vec) (hp : ∀ i, 0 ≤ p i) : upd p 0 = p := by
  funext i
  simp only [upd,mul_zero,add_zero,max_eq_right (hp i)]
lemma rowRest (a b : ℝ) (t : ℕ) (h : Y (normal a b) t = b) :
    X (normal a b) (t+1) = X (normal a b) t := by
  unfold X seedx
  rw [p_step,formulaD,h,sub_self,noMove _ (seedposP _ _)]
lemma colRest (a b : ℝ) (t : ℕ) (h : X (normal a b) (t+1) = a) :
    Y (normal a b) (t+1) = Y (normal a b) t := by
  unfold Y seedy
  rw [q_step,formulaE,h,sub_self,noMove _ (seedposQ _ _)]

theorem unattainable {a b : ℝ} (h : OpenPair a b) (t : ℕ)
    (hx : X (normal a b) t = a) (hy : Y (normal a b) t = b) : False := by
  induction t with
  | zero =>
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



def projection (a : ℝ) (p : Vec) := a*p true+(1-a)*p false
def loss (a : ℝ) (p : Vec) := radial a * len p - projection a p
def excess (p : Vec) (w : ℝ) (i : Bool) :=
  upd p w i - p i - (index i - mix p true)*w
def err (p : Vec) (w : ℝ) (a : ℝ) := projection a (excess p w)
def H (a b : ℝ) (t : ℕ) :=
  loss a (seedP (normal a b) t)+loss b (seedQ (normal a b) t)+ U a b t*V a b t/2
def cut (a b : ℝ) (t : ℕ) :=
  err (seedP (normal a b) t) (V a b t) a + err (seedQ (normal a b) t) (-U a b (t+1)) b

lemma excessNN (p : Vec) (w : ℝ) (i : Bool) : 0 ≤ excess p w i := by
  apply sub_nonneg.mpr
  rw [le_sub_iff_add_le']
  exact le_max_right _ _
lemma projNN (a : ℝ) (p : Vec) (h : 0 < a ∧ a < 1) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ projection a p :=
  add_nonneg (mul_nonneg h.1.le (hp _)) (mul_nonneg (sub_nonneg.mpr h.2.le) (hp _))
lemma cutNN {a b : ℝ} (h : OpenPair a b) (t : ℕ) : 0 ≤ cut a b t :=
  add_nonneg (projNN _ _ ⟨h.1,h.2.1⟩ (excessNN _ _))
    (projNN _ _ ⟨h.2.2.1,h.2.2.2.1⟩ (excessNN _ _))

lemma projStep (a : ℝ) (p : Vec) (w : ℝ) :
    projection a (upd p w) - projection a p =
      (a - mix p true)*w + err p w a := by
  simp only [err,projection,excess,index,if_true,Bool.false_eq_true,if_false]
  ring

theorem energyStep (a b : ℝ) (t : ℕ) :
    inc (H a b) t = inc (L a b) t -
      (dx (normal a b) t + dy (normal a b) t)/2 - cut a b t := by
  let A := normal a b
  have e₁ : projection a (seedP A (t+1))-projection a (seedP A t) =
      (a-X A t)*V a b t + err (seedP A t) (V a b t) a := by
    rw [p_step,formulaD]
    exact projStep _ _ _
  have e₂ : projection b (seedQ A (t+1))-projection b (seedQ A t) =
      (b-Y A t)*(-U a b (t+1)) + err (seedQ A t) (-U a b (t+1)) b := by
    rw [q_step,formulaE,U,neg_sub]
    exact projStep _ _ _
  unfold inc H loss L R S cut dx dy
  rw [formulaD,formulaE]
  unfold U V at *
  unfold A at e₁ e₂
  linarith only [e₁,e₂]

lemma determinant (a : ℝ) (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    loss a p * (radial a * len p + projection a p) =
      (p true+p false)^2*(mix p true-a)^2 := by
  rw [loss,mul_comm (radial a*len p-projection a p),← sq_sub_sq, mul_pow, lenSq,radsq, AltRM.f, ← mul_pow, mul_sub,
    ← (decomp p hp).1,projection]
  ring

theorem lossBounds (a : ℝ) (p : Vec) (ha : 0 < a ∧ a < 1) (hp : ∀ i, 0 ≤ p i) :
    len p * (mix p true-a)^2 ≤ 2*loss a p ∧
      loss a p ≤ 4*len p * (mix p true-a)^2 := by
  have hp0 := projNN a p ha hp
  have hn := lenNN p
  have hsum := len_le _ hp
  have h := determinant a p hp
  have hs : (p true+p false)^2 ≤ 2*len p^2 := by
    rw [lenSq];nlinarith only [sq_nonneg (p true-p false)]
  have hl : len p^2 ≤ (p true+p false)^2 := pow_le_pow_left₀ hn hsum _
  have e : projection a p ≤ len p := by
    unfold projection
    nlinarith only [mul_le_mul_of_nonneg_left (comp_le p true) ha.1.le,
      mul_le_mul_of_nonneg_left (comp_le p false) (sub_nonneg.mpr ha.2.le)]
  rcases hn.eq_or_lt with h0|h0
  · have ez : projection a p = 0 := by linarith
    simp [loss,← h0,ez]
  have g : len p / 2 ≤ radial a*len p+projection a p := by
    nlinarith only [mul_le_mul_of_nonneg_right (radialBounds a ha).1 hn,hp0]
  have u : radial a*len p+projection a p ≤ 2*len p := by
    nlinarith only [mul_le_mul_of_nonneg_right (radialBounds a ha).2 hn,e]
  have hpos : 0 ≤ loss a p := nonneg_of_mul_nonneg_left
    (h.symm ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  constructor
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg (mix p true-a)),
      mul_le_mul_of_nonneg_left u hpos]
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg (mix p true-a)),
      mul_le_mul_of_nonneg_left g hpos]

end Restart
