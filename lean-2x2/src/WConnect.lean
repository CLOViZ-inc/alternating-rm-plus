import WReach
import RestartFinal
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
lemma plusZero (m : ℕ) (p : Vec) (hp : ∀ i, 0 ≤ p i) : plusM m p 0 = p := by
  funext i
  simp [plusM,max_eq_right (hp i)]
lemma avoid (_hm : 0 < m) (ha : a=1/(1+m:ℝ)) (ht : b<a) (n : ℕ) :
    ¬ (Xm m a b n=a ∧ Ym m a b n=b) := by
  induction n with
  | zero =>
    rintro ⟨_,h⟩
    change readM m (fun _ => 0) true=b at h
    rw [readTop] at h
    simp only [mul_zero,add_zero,if_true] at h
    exact ht.ne (h.symm.trans ha.symm)
  | succ t ih =>
    rintro ⟨x,y⟩
    have q := stepQ m a b t
    rw [x,sub_self,plusZero m _ (qmPos _ _ _ _)] at q
    unfold Ym at y;rw [q] at y
    have v : Ym m a b t=b := y
    have p := stepP m a b t
    rw [v,sub_self,plusZero m _ (pmPos _ _ _ _)] at p
    unfold Xm at x;rw [p] at x
    exact ih ⟨x,v⟩
lemma radNorm (hm : 0 < m) (p q : Vec) (h : rad m p ≤ rad m q) :
    normM m p ≤ normM m q := by
  have r : (0:ℝ) < m := by exact_mod_cast hm
  have z := pow_le_pow_left₀ (radNN _ _) h 2
  rw [radSq,radSq] at z
  apply sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ r
  linarith only [z]
def scaleM (m : ℕ) := massScale m*√((1+(m:ℝ))/2)
lemma scalePos (hm : 0 < m) : 0 < scaleM m := by unfold scaleM massScale;positivity
lemma rotateLength (hm : 0 < m) (p : Vec) : len (rotate m p) = scaleM m*normM m p := by
  have e : len (rotate m p)^2 = (scaleM m*normM m p)^2 := by
    rw [rnorm hm,scaleM,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have t := mul_nonneg (scalePos hm).le (show 0 ≤ normM m p from sqrt_nonneg _)
  nlinarith only [e,t,lenNN (rotate m p)]
lemma rotateCoeff (hm : 0 < m) (x : ℝ) : c (rho m x) = scaleM m*cm m x := by
  have r : (0:ℝ) < m := by exact_mod_cast hm
  have g : 0 ≤ grouped m x := by unfold grouped;positivity
  have f : AltRM.f (rho m x) = (1+(m:ℝ))/2*grouped m x := by
    have e := alphaR hm x;unfold alpha at e;linarith
  have e : c (rho m x)^2 = (scaleM m*cm m x)^2 := by
    rw [c,sq_sqrt (by rw [f];positivity),f,scaleM,cm,mul_pow,mul_pow,mul_pow,mul_pow,
      sq_sqrt (by positivity),sq_sqrt (by positivity),massScale]
    field_simp;ring
  have t := mul_nonneg (scalePos hm).le (show 0 ≤ cm m x by unfold cm;positivity)
  nlinarith only [e,t,(cpos (rho m x)).le]
lemma rotatedEntry (hm : 0 < m) (en : entryM m a b) :
    ∀ᶠ t in atTop, 0 < len (lifts m a b t) ∧ 0 < len (liftq m a b t) ∧
      c (rho m a)*c (rho m b) < 3*len (lifts m a b t)*len (liftq m a b t) := by
  obtain ⟨n,hp,hq,z⟩ := en
  filter_upwards [eventually_ge_atTop n] with t ht
  have p := radNorm hm _ _ (incR hm a b ht)
  have q := radNorm hm _ _ (incS hm a b ht)
  have u := scalePos hm
  have v := hp.trans_le p
  have w := hq.trans_le q
  rw [lifts,liftq,rotateLength hm,rotateLength hm,rotateCoeff hm,rotateCoeff hm]
  refine ⟨mul_pos u v,mul_pos u w,?_⟩
  have l := mul_le_mul p q hq.le v.le
  linarith only [mul_lt_mul_of_pos_left z (sq_pos_of_pos u),mul_le_mul_of_nonneg_left l (sq_nonneg (scaleM m))]
lemma untranslated {z : ℕ → ℝ} {n : ℕ} {d L : ℝ} (h : Scaled (fun i => z (n+i)) d L) :
    Scaled z d L := by
  have g : Tendsto (fun i : ℕ => ((i+n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
  have r := boundedRatio (u:=fun _ => (n:ℝ)) (B:=|(n:ℝ)|) (fun _ => le_rfl) g
  have l : Tendsto (fun i : ℕ => (i:ℝ)/((i+n:ℕ):ℝ)) atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).sub r
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    push_cast;field_simp
  have a := powCont l one_pos d
  rw [one_rpow] at a
  unfold Scaled at *
  apply (tendsto_add_atTop_iff_nat n).mp
  have t := h.mul a
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Real.div_rpow (by positivity) (by positivity),Nat.add_comm n i]
  have v : 0 < (i:ℝ)^d := Real.rpow_pos_of_pos (by positivity) _
  field_simp

end Two.Weighted
