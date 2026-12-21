import WGeom
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def lipConst (m : ℕ) : ℝ := 8+64*(m:ℝ)^2
lemma lipNN (m : ℕ) : 0 ≤ lipConst m := by unfold lipConst;positivity
def Pcap (m : ℕ) : ℝ := 4+3*lipConst m/2
lemma capNN (m : ℕ) : 0 ≤ Pcap m := by unfold Pcap lipConst;positivity
lemma velPos (hm : 0 < m) (x : ℝ) : 0 < vel m x := by linarith [velLow hm x]
lemma velLip (hm : 0 < m) {x y : ℝ} (hx : UnitI x) (hy : UnitI y) :
    |vel m y-vel m x| ≤ 4*(m:ℝ)^2*|y-x| := by
  have f : |pol m y-pol m x| ≤ 2*(m:ℝ)*|y-x| := by
    rw [show pol m y-pol m x = ((m+1)*(y+x)-2)*(y-x) by unfold pol;ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le];constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2,oneM hm]
  have r : |root m y-root m x| ≤ 2*(m:ℝ)*|y-x| := by
    apply le_trans _ f
    rw [← rootSq hm,← rootSq hm,sq_sub_sq,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((show 1 ≤ root m y+root m x by
      linarith [rootLow hm x,rootLow hm y]).trans (le_abs_self _))
  rw [vel,vel,show root m y*pol m y-root m x*pol m x =
    root m y*(pol m y-pol m x)+(root m y-root m x)*pol m x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by linarith [rootLow hm y] : 0 < root m y),
    abs_of_pos (by linarith [polLow hm x] : 0 < pol m x)]
  have t := Nat.cast_nonneg (α:=ℝ) m
  linarith only [mul_le_mul (upper hm hy).2 f (abs_nonneg _) t,
    mul_le_mul r (upper hm hx).1 (by linarith [polLow hm x] : 0 ≤ pol m x) (by positivity)]

def densityM (m : ℕ) (a x : ℝ) := (x-a)^2/vel m x
lemma densityRangeM (hm : 0 < m) {a x : ℝ} (ha : UnitI a) (hx : UnitI x) :
    0 ≤ densityM m a x ∧ densityM m a x ≤ 4 := by
  refine ⟨div_nonneg (sq_nonneg _) (velPos hm _).le,(div_le_iff₀ (velPos hm x)).mpr ?_⟩
  have g := pow_le_pow_left₀ (abs_nonneg _) (gapUnit hx ha) 2
  rw [sq_abs] at g
  linarith [ velLow hm x]
lemma densityLipM (hm : 0 < m) {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    |densityM m a y-densityM m a x| ≤ lipConst m*|y-x| := by
  have t : |(y-a)^2-(x-a)^2| ≤ 2*|y-x| := by
    rw [sq_sub_sq,sub_sub_sub_cancel_right,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
      linarith only [gapUnit hy ha,gapUnit hx ha])) (abs_nonneg _)
  have e : (densityM m a y-densityM m a x)*vel m y =
      (y-a)^2-(x-a)^2-densityM m a x*(vel m y-vel m x) := by
    unfold densityM
    have z := velPos hm x
    have u := velPos hm y
    field_simp;ring
  have u := densityRangeM hm ha hx
  have d := (abs_sub ((y-a)^2-(x-a)^2) (densityM m a x*(vel m y-vel m x)))
  rw [← e,abs_mul,abs_of_pos (velPos hm y),abs_mul,abs_of_nonneg u.1] at d
  unfold lipConst
  linarith only [t,d,mul_le_mul_of_nonneg_right u.2 (abs_nonneg (vel m y-vel m x)),velLip hm hx hy,
    mul_le_mul_of_nonneg_left (velLow hm y) (abs_nonneg (densityM m a y-densityM m a x))]
def tiltedM (m : ℕ) (a x : ℝ) := densityM m a x+lipConst m*x
def primitiveM (m : ℕ) (a x : ℝ) := area (tiltedM m a) x - (lipConst m/2)*x^2
lemma tiltOrderM (hm : 0 < m) {a : ℝ} (ha : UnitI a) : OrderedOn (tiltedM m a) := by
  intro x y hx hy he
  have h := densityLipM hm ha hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
  unfold tiltedM
  linarith only [(abs_le.mp h).1]
lemma tangentAreaM (hm : 0 < m) {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    -((lipConst m/2)*(y-x)^2) ≤ primitiveM m a y-primitiveM m a x-densityM m a x*(y-x) := by
  unfold primitiveM
  rcases le_total x y with e|e
  · have d := (areaSlope (tiltOrderM hm ha) hx hy e).1
    unfold tiltedM at d ⊢;linarith
  · have d := (areaSlope (tiltOrderM hm ha) hy hx e).2
    unfold tiltedM at d ⊢;linarith
lemma primitiveTaylorM (hm : 0 < m) {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    |primitiveM m a y-primitiveM m a x-densityM m a x*(y-x)| ≤ (3*lipConst m/2)*(y-x)^2 := by
  have g := mul_le_mul_of_nonneg_right (densityLipM hm ha hx hy) (abs_nonneg (y-x))
  rw [← abs_mul,mul_assoc,← sq,sq_abs] at g
  rw [abs_le]
  constructor
  · linarith only [tangentAreaM hm ha hx hy,mul_nonneg (lipNN m) (sq_nonneg (y-x))]
  · linarith only [tangentAreaM hm ha hy hx,(abs_le.mp g).2]
def primM (m : ℕ) (a x : ℝ) := primitiveM m a x-primitiveM m a 0
lemma primBoundM (hm : 0 < m) {a x : ℝ} (ha : UnitI a) (hx : UnitI x) : |primM m a x| ≤ Pcap m := by
  have h0 : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have t := primitiveTaylorM hm ha h0 hx
  rw [sub_zero] at t
  have d := densityRangeM hm ha h0
  have u := mul_le_mul_of_nonneg_left hx.2 d.1
  rw [primM,abs_le,Pcap]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2)
    (show 0 ≤ 3*lipConst m/2 by have := lipNN m;positivity)
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,e,
    mul_nonneg d.1 hx.1,u,d.2]
end Two.Weighted
