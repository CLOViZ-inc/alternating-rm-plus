import WPath
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def cutM (m : ℕ) (p : Vec) (w : ℝ) (i : Bool) :=
  plusM m p w i - (p i+(index i-readM m p true)*w)
def trimM (m : ℕ) (p : Vec) (w : ℝ) := cutM m p w true + cutM m p w false
lemma cutNN (m : ℕ) (p : Vec) (w : ℝ) (i : Bool) : 0 ≤ cutM m p w i :=
  sub_nonneg.mpr (le_max_right _ _)
def J (m : ℕ) := (m:ℝ)^2*K m
lemma jNN (m : ℕ) : 0 ≤ J m := mul_nonneg (sq_nonneg _) (kNN m)
structure SweepM (m : ℕ) (R T x y w E : ℝ) : Prop where
  hx : UnitI x
  hy : UnitI y
  he : 0 ≤ E
  ht : R ≤ T
  size : 2*R*(T-R) ≤ m*pol m x*w^2
  prog : |w*(y-x)| ≤ K m*(T-R)
  move : R*(y-x)^2 ≤ J m*(T-R)
  approx : |R*(y-x)-vel m x*w| ≤ J m*(T-R)+(m:ℝ)^2*E

set_option maxHeartbeats 650000 in
lemma sweepM (hm : 0 < m) (p q : Vec) (x y w : ℝ)
    (h : q = plusM m p w) (hp : ∀ i, 0 ≤ p i)
    (hx : x = readM m p true) (hy : y = readM m q true) :
    SweepM m (rad m p) (rad m q) x y w (trimM m p w) := by
  have hq : ∀ i, 0 ≤ q i := by rw [h];intro;exact le_max_left _ _
  have px : UnitI x := hx.symm ▸ (show UnitI (readM m p true) from in01 (readValid m p hp))
  have py : UnitI y := hy.symm ▸ (show UnitI (readM m q true) from in01 (readValid m q hq))
  have hr := moveM hm p q w hp h
  have z := hr.pos
  have hi := hr.hi
  have sz := hr.cost
  rw [← hx,← hy] at z hi
  rw [← hx] at sz
  have d : totalM m p*(y-x) = (1-y)*(q true-p true)-y*m*(q false-p false) := by
    have t := (coords hm p hp).1
    have u := (coords hm q hq).1
    rw [← hx] at t
    rw [← hy] at u
    unfold totalM at t u ⊢;linarith
  have t : q true = max 0 (p true+(1-x)*w) := by simp [h,hx,plusM,index]
  have u : q false = max 0 (p false+(-x)*w) := by simp [h,hx,plusM,index]
  have e1 : q true - p true = (1-x)*w + cutM m p w true := by
    simp [cutM,h,hx,index];ring
  have e2 : q false - p false = -x*w + cutM m p w false := by
    simp [cutM,h,hx,index];ring
  have e : 0 ≤ trimM m p w := add_nonneg (cutNN m p w true) (cutNN m p w false)
  have s := (upper hm px).2
  have r0 := Nat.cast_nonneg (α:=ℝ) m
  have ym := mul_nonneg py.1 r0
  have ym' := mul_le_of_le_one_left r0 py.2
  have yn : 1-y ≤ (m:ℝ) := by linarith [oneM hm,py.1]
  have g : 0 ≤ root m x := sqrt_nonneg _
  refine ⟨px,py,e,hr.mono,sz,by rw [abs_of_nonneg z];exact hi,?_,?_⟩
  · have c1 : |q true - p true| ≤ |w| := by
      rw [t];apply clippedMove _ _ _ (hp _)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr px.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [px.1])
    have c2 : |q false - p false| ≤ |w| := by
      rw [u];apply clippedMove _ _ _ (hp _)
      rw [abs_mul,abs_neg,abs_of_nonneg px.1]
      exact mul_le_of_le_one_left (abs_nonneg _) px.2
    have l : |totalM m p*(y-x)| ≤ (m:ℝ)*|w| := by
      rw [d];apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ym,abs_of_nonneg (sub_nonneg.mpr py.2)]
      linarith only [mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr py.2),
        mul_le_mul_of_nonneg_left c2 ym,mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (sub_nonneg.mpr py.2) (oneM hm)) (abs_nonneg w)]
    have j := mul_le_mul s l (abs_nonneg _) r0
    rw [abs_mul,abs_of_nonneg (totalNN m p hp)] at j
    have l' := mul_le_mul_of_nonneg_right j (abs_nonneg (y-x))
    rw [radEq hm p hp,← hx,J]
    have z' : |w| * |y-x| ≤ K m*(rad m q-rad m p) := by rw [← abs_mul,abs_of_nonneg z];exact hi
    have a := mul_le_mul_of_nonneg_left z' (sq_nonneg (m:ℝ))
    rw [← sq_abs (y-x)]
    rw [radEq hm p hp,← hx] at a
    linarith only [a,l']
  · have a : |((m+1)*x-1)*(w*(y-x))| ≤ (m:ℝ)*(K m*(rad m q-rad m p)) := by
      rw [abs_mul,abs_of_nonneg z]
      exact mul_le_mul (by rw [abs_le];constructor <;> nlinarith [px.1,px.2,oneM hm]) hi z r0
    have b : |(1-y)*cutM m p w true-y*m*cutM m p w false| ≤ m*trimM m p w := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ym,abs_of_nonneg (sub_nonneg.mpr py.2),
        abs_of_nonneg (cutNN _ _ _ _),abs_of_nonneg (cutNN _ _ _ _),trimM,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right yn (cutNN _ _ _ _))
        (mul_le_mul_of_nonneg_right ym' (cutNN _ _ _ _))
    have l : totalM m p*(y-x)-pol m x*w = ((m+1)*x-1)*(w*(y-x))+
          ((1-y)*cutM m p w true-y*m*cutM m p w false) := by
      rw [d,e1,e2,pol];ring
    have eq : rad m p*(y-x)-vel m x*w = root m x*(totalM m p*(y-x)-pol m x*w) := by
      rw [radEq hm p hp,← hx,vel];ring
    rw [eq,l,abs_mul,abs_of_nonneg g,J]
    apply (mul_le_mul s ((abs_add_le _ _).trans (add_le_add a b)) (abs_nonneg _) r0).trans
    exact le_of_eq (by ring)
end Two.Weighted
