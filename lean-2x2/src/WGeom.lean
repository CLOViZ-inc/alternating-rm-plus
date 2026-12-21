import TwoRotation
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def rad (m : ℕ) (p : Vec) := √((m:ℝ)*p true^2+(m:ℝ)^2*p false^2)
def pol (m : ℕ) (x : ℝ) := (m:ℝ)*x^2+(1-x)^2
def root (m : ℕ) (x : ℝ) := √(pol m x)
def vel (m : ℕ) (x : ℝ) := root m x * pol m x
def K (m : ℕ) : ℝ := 4*m
lemma oneM (hm : 0 < m) : 1 ≤ (m:ℝ) := by exact_mod_cast hm
lemma radNN (m : ℕ) (p : Vec) : 0 ≤ rad m p := sqrt_nonneg _
lemma radSq (m : ℕ) (p : Vec) :
    rad m p^2 = (m:ℝ)*p true^2+(m:ℝ)^2*p false^2 := sq_sqrt (by positivity)
lemma polLow (hm : 0 < m) (x : ℝ) : 1/2 ≤ pol m x := by
  unfold pol
  nlinarith only [sq_nonneg (2*x-1),le_mul_of_one_le_left (sq_nonneg x) (oneM hm)]
lemma rootSq (hm : 0 < m) (x : ℝ) : root m x ^2 = pol m x :=
  sq_sqrt (by linarith [polLow hm x])
lemma rootLow (hm : 0 < m) (x : ℝ) : 1/2 ≤ root m x := by
  have h : 0 ≤ root m x := sqrt_nonneg _
  nlinarith [rootSq hm x,polLow hm x]
lemma velLow (hm : 0 < m) (x : ℝ) : 1/4 ≤ vel m x :=
  (by norm_num : (1:ℝ)/4 ≤ 1/2*(1/2)).trans
    (mul_le_mul (rootLow hm x) (polLow hm x) (by norm_num) (by linarith [rootLow hm x]))
lemma upper (hm : 0 < m) {x : ℝ} (hx : UnitI x) : pol m x ≤ m ∧ root m x ≤ m := by
  have u : pol m x ≤ m := by
    unfold pol
    nlinarith only [le_mul_of_one_le_left (sq_nonneg (1-x)) (oneM hm),
      mul_le_mul_of_nonneg_left (show x^2+(1-x)^2 ≤ 1 by nlinarith [hx.1,hx.2])
        (Nat.cast_nonneg (α:=ℝ) m)]
  exact ⟨u,by nlinarith [oneM hm,rootSq hm x]⟩
lemma coords (_hm : 0 < m) (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    totalM m p * readM m p true = p true ∧
    totalM m p * (1-readM m p true) = m*p false := by
  have u : totalM m p * readM m p true = p true := by
    unfold totalM;rw [readTop];split
    · rename_i h
      rw [h,zero_mul];linarith [hp true,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (hp false)]
    · exact mul_div_cancel₀ _ (by assumption)
  exact ⟨u,by rw [mul_sub,mul_one,u];unfold totalM;ring⟩
lemma totalNN (m : ℕ) (p : Vec) (hp : ∀ i, 0 ≤ p i) : 0 ≤ totalM m p :=
  add_nonneg (hp _) (mul_nonneg (Nat.cast_nonneg _) (hp _))
lemma radEq (hm : 0 < m) (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    rad m p = totalM m p * root m (readM m p true) := by
  have e : rad m p ^ 2 = (totalM m p * root m (readM m p true))^2 := by
    rw [radSq,mul_pow,rootSq hm,pol,mul_add,← mul_assoc,mul_comm (totalM m p^2),mul_assoc,
      ← mul_pow (totalM m p) (readM m p true),← mul_pow (totalM m p) (1-readM m p true),(coords hm p hp).1,(coords hm p hp).2,mul_pow]
  have h := mul_nonneg (totalNN m p hp) (show 0 ≤ root m (readM m p true) from sqrt_nonneg _)
  nlinarith only [e,h,radNN m p]
lemma flat (p w : ℝ) : max 0 (p+w)*(max 0 (p+w)-p) = max 0 (p+w)*w := by
  rcases le_total 0 (p+w) with e|e
  · rw [max_eq_right e];ring
  · rw [max_eq_left e];ring
lemma scalarM {R T r d v : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) (hp : 1 ≤ r)
    (hv : T ≤ v) (hu : v ≤ 2*r*T) (hd : 0 ≤ v*d)
    (hl : v*d ≤ T^2-R^2) (hb : T^2-R^2 ≤ 2*(v*d)) (hz : T=0 → d=0) :
    R ≤ T ∧ T-R ≤ 4*r*d ∧ d ≤ 4*r*(T-R) ∧ 0 ≤ d := by
  have rt : R ≤ T := by nlinarith
  rcases ht.eq_or_lt with h|h
  · rw [hz h.symm];have : R = T := by linarith
    rw [this];simp
  have dn := nonneg_of_mul_nonneg_right hd (h.trans_le hv)
  refine ⟨rt,?_,?_,dn⟩
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [hb,mul_le_mul_of_nonneg_right hu dn,mul_le_mul_of_nonneg_left rt hr]
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [hl,mul_le_mul_of_nonneg_right hv dn,sq_nonneg (T-R),
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sub_nonneg.mpr rt) hp) ht,
      mul_nonneg ht (sub_nonneg.mpr rt)]
structure Move (m : ℕ) (p q : Vec) (w : ℝ) : Prop where
  mono : rad m p ≤ rad m q
  lo : rad m q-rad m p ≤ K m*(w*(readM m q true-readM m p true))
  hi : w*(readM m q true-readM m p true) ≤ K m*(rad m q-rad m p)
  pos : 0 ≤ w*(readM m q true-readM m p true)
  gain : ∀ i, (index i-readM m p true)*w ≤ √(rad m q^2-rad m p^2)
  cost : 2*rad m p*(rad m q-rad m p) ≤ m*pol m (readM m p true)*w^2

lemma maxSquare (u : ℝ) : max 0 u ^ 2 ≤ u^2 := by
  rcases le_total 0 u with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h];simpa using sq_nonneg u
set_option maxHeartbeats 800000 in
lemma moveM (hm : 0 < m) (p q : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : q = plusM m p w) : Move m p q w := by
  let x := readM m p true
  let y := readM m q true
  let f := fun i => (index i-x)*w
  let d := w*(y-x)
  let r : ℝ := m
  have r1 : 1 ≤ r := oneM hm
  have r0 : 0 ≤ r := by linarith
  have r2 := sq_nonneg r
  have hq : ∀ i, 0 ≤ q i := by rw [e];intro;exact le_max_left _ _
  have l (i : Bool) : f i ≤ q i-p i := by
    rw [e];exact le_sub_iff_add_le'.mpr (le_max_right _ _)
  have g (i : Bool) : q i*(q i-p i) = q i*f i := by rw [e];exact flat _ _
  have orth : r*(p true*f true)+r^2*(p false*f false) = 0 := by
    simp only [f,index,if_true,Bool.false_eq_true,if_false]
    change r*(p true*((1-x)*w))+r^2*(p false*((0-x)*w)) = 0
    have z : (p true+r*p false)*x=p true := (coords hm p hp).1
    linear_combination -r*w*z
  have u : 0 ≤ r*(p true*(q true-p true))+r^2*(p false*(q false-p false)) := by
    rw [← orth]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l _) (hp _)) r0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l _) (hp _)) r2)
  have dot : r*(q true*(q true-p true))+r^2*(q false*(q false-p false)) =
      r*totalM m q*d := by
    rw [g,g];simp only [f,index,if_true,Bool.false_eq_true,if_false,d]
    have z : (q true+r*q false)*y=q true := (coords hm q hq).1
    change _ = r*(q true+r*q false)*(w*(y-x))
    linear_combination -r*w*z
  have dt := mul_nonneg r0 (sq_nonneg (q true-p true))
  have df := mul_nonneg r2 (sq_nonneg (q false-p false))
  have rp : rad m p ^ 2 = r*p true^2+r^2*p false^2 := radSq _ _
  have rq : rad m q ^ 2 = r*q true^2+r^2*q false^2 := radSq _ _
  have dn : 0 ≤ r*totalM m q*d := by linarith only [dot,u,dt,df]
  have lo : r*totalM m q*d ≤ rad m q^2-rad m p^2 := by linarith only [dot,u,rp,rq]
  have hi : rad m q^2-rad m p^2 ≤ 2*(r*totalM m q*d) := by linarith only [dot,dt,df,rp,rq]
  have z : rad m q=0 → d=0 := by
    intro h
    have j : rad m p=0 := by nlinarith only [lo,dn,h]
    have zz (v : Vec) (hv : ∀ i, 0 ≤ v i) (hz : rad m v=0) : readM m v true=1/(1+m:ℝ) := by
      rw [radEq hm v hv] at hz
      have hv' := (mul_eq_zero.mp hz).resolve_right (by linarith [rootLow hm (readM m v true)])
      unfold totalM at hv';rw [readTop,if_pos hv']
    simp [d,y,x,zz q hq h,zz p hp j]
  have ma : rad m q ≤ r*totalM m q := by
    rw [radEq hm q hq,mul_comm r]
    exact mul_le_mul_of_nonneg_left (upper hm (in01 (readValid m q hq))).2 (totalNN m q hq)
  have mb : r*totalM m q ≤ 2*r*rad m q := by
    rw [radEq hm q hq]
    linarith only [mul_le_mul_of_nonneg_left (rootLow hm (readM m q true))
      (mul_nonneg r0 (totalNN m q hq))]
  obtain ⟨i,j,k,o⟩ := scalarM (radNN _ _) (radNN _ _) r1 ma mb dn lo hi z
  refine ⟨i,j,k,o,?_,?_⟩
  · intro a
    have e' : (q a-p a)^2 ≤ rad m q^2-rad m p^2 := by
      cases a
      · linarith only [rp,rq,u,dt,le_mul_of_one_le_left (sq_nonneg (q false-p false))
          (one_le_pow₀ r1 (n:=2))]
      · linarith only [rp,rq,u,df,le_mul_of_one_le_left (sq_nonneg (q true-p true)) r1]
    exact (l a).trans ((le_abs_self _).trans
      ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt e')))
  · have bnd (a : Bool) : q a^2 ≤ (p a+f a)^2 := by rw [e];exact maxSquare _
    have mul := add_le_add (mul_le_mul_of_nonneg_left (bnd true) r0)
      (mul_le_mul_of_nonneg_left (bnd false) r2)
    simp only [f,index,if_true,Bool.false_eq_true,if_false] at mul orth
    change _ ≤ r*(r*x^2+(1-x)^2)*w^2
    linarith only [mul,orth,rp,rq,sq_nonneg (rad m q-rad m p)]
end Two.Weighted
