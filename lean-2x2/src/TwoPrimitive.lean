import TwoTarget
noncomputable section
namespace Two
open Real Filter Topology
def UnitI (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def OrderedOn (f : ℝ → ℝ) := ∀ x y, UnitI x → UnitI y → x ≤ y → f x ≤ f y

inductive Chain (f : ℝ → ℝ) : ℝ → ℝ → Prop where
  | start : Chain f 0 0
  | step {x z y : ℝ} : Chain f x z → UnitI y → x ≤ y → Chain f y (z+f x*(y-x))

def area (f : ℝ → ℝ) (x : ℝ) := sSup {z | Chain f x z}
lemma Chain.unit {f : ℝ → ℝ} {x z : ℝ} (h : Chain f x z) : UnitI x := by
  cases h with
  | start => exact ⟨le_rfl,zero_le_one⟩
  | step _ hy _ => exact hy
lemma Chain.truncate {f : ℝ → ℝ} (hf : OrderedOn f) {y z : ℝ} (h : Chain f y z)
    {x : ℝ} (hx : UnitI x) (e : x ≤ y) : ∃ w, Chain f x w ∧ z ≤ w+f y*(y-x) := by
  induction h with
  | start =>
    have u := le_antisymm e hx.1
    subst x
    exact ⟨0,.start,by simp⟩
  | @step t v y h hy ht ih =>
    have hfy := hf _ _ h.unit hy ht
    rcases le_total x t with l|l
    · obtain ⟨w,hw,k⟩ := ih l
      exact ⟨w,hw,by linarith only [k,mul_le_mul_of_nonneg_right hfy (sub_nonneg.mpr e)]⟩
    · exact ⟨_,.step h hx l,by linarith only [mul_le_mul_of_nonneg_right hfy (sub_nonneg.mpr e)]⟩

lemma areaBound {f : ℝ → ℝ} (hf : OrderedOn f) (x : ℝ) : BddAbove {z | Chain f x z} := by
  refine ⟨f x*x,?_⟩
  intro z hz
  change Chain f x z at hz
  induction hz with
  | start => simp
  | @step t v y h hy ht ih =>
    linarith only [ih,mul_le_mul_of_nonneg_right (hf _ _ h.unit hy ht) hy.1]
lemma areaSlope {f : ℝ → ℝ} (hf : OrderedOn f) {x y : ℝ}
    (hx : UnitI x) (hy : UnitI y) (e : x ≤ y) :
    f x*(y-x) ≤ area f y-area f x ∧ area f y-area f x ≤ f y*(y-x) := by
  have ne {t : ℝ} (ht : UnitI t) : Set.Nonempty {z | Chain f t z} := ⟨_,Chain.step (Chain.start (f:=f)) ht ht.1⟩
  constructor
  · rw [le_sub_comm]
    apply csSup_le (ne hx)
    intro z hz
    exact le_sub_iff_add_le.mpr (le_csSup (areaBound hf y) (Chain.step hz hy e))
  · rw [sub_le_iff_le_add']
    apply csSup_le (ne hy)
    intro z hz
    obtain ⟨w,hw,l⟩ := Chain.truncate hf hz hx e
    exact l.trans (add_le_add_right (le_csSup (areaBound hf x) hw) _)

lemma gapUnit {x y : ℝ} (hx : UnitI x) (hy : UnitI y) : |x-y| ≤ 1 := by
  rw [abs_le];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
lemma unitF {x : ℝ} (hx : UnitI x) :
    1/2 ≤ AltRM.f x ∧ AltRM.f x ≤ 1 ∧ 1/2 ≤ radial x ∧ radial x ≤ 1 ∧ 1/4 ≤ c x ∧ c x ≤ 1 := by
  have hf : 1/2 ≤ AltRM.f x ∧ AltRM.f x ≤ 1 := by
    unfold AltRM.f;constructor <;> nlinarith [sq_nonneg (2*x-1),mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hr : 1/2 ≤ radial x ∧ radial x ≤ 1 := by
    constructor <;> nlinarith [radsq x,hf.1,hf.2,radpos x]
  rw [cRad]
  exact ⟨hf.1,hf.2,hr.1,hr.2,by nlinarith [hf.1,hr.1],
    mul_le_one₀ hr.2 (fpos x).le hf.2⟩
lemma cLip {x y : ℝ} (hx : UnitI x) (hy : UnitI y) : |c y-c x| ≤ 4*|y-x| := by
  have f : |AltRM.f y-AltRM.f x| ≤ 2*|y-x| := by
    rw [show AltRM.f y-AltRM.f x = 2*(y+x-1)*(y-x) by unfold AltRM.f;ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have h := unitF hx
  have j := unitF hy
  have r : |radial y-radial x| ≤ 2*|y-x| := by
    apply le_trans _ f
    rw [← radsq,← radsq,sq_sub_sq,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((show 1 ≤ radial y+radial x by
      linarith [h.2.2.1,j.2.2.1]).trans (le_abs_self _))
  rw [cRad,cRad,show radial y*AltRM.f y-radial x*AltRM.f x =
    radial y*(AltRM.f y-AltRM.f x)+(radial y-radial x)*AltRM.f x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (radpos _),abs_of_pos (fpos _)]
  linarith only [r,f,mul_le_of_le_one_left (abs_nonneg (AltRM.f y-AltRM.f x)) j.2.2.2.1,
    mul_le_of_le_one_right (abs_nonneg (radial y-radial x)) h.2.1]
def density (a x : ℝ) := (x-a)^2/c x
lemma densityRange {a x : ℝ} (ha : UnitI a) (hx : UnitI x) :
    0 ≤ density a x ∧ density a x ≤ 4 := by
  refine ⟨div_nonneg (sq_nonneg _) (cpos _).le,(div_le_iff₀ (cpos x)).mpr ?_⟩
  have g := pow_le_pow_left₀ (abs_nonneg _) (gapUnit hx ha) 2
  rw [sq_abs] at g
  linarith [ (unitF hx).2.2.2.2.1]
lemma densityLip {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    |density a y-density a x| ≤ 72*|y-x| := by
  have t : |(y-a)^2-(x-a)^2| ≤ 2*|y-x| := by
    rw [sq_sub_sq,sub_sub_sub_cancel_right,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
      linarith only [gapUnit hy ha,gapUnit hx ha])) (abs_nonneg _)
  have e : (density a y-density a x)*c y =
      (y-a)^2-(x-a)^2-density a x*(c y-c x) := by
    unfold density
    have z := cpos x
    have u := cpos y
    field_simp;ring
  have u := densityRange ha hx
  have d := (abs_sub ((y-a)^2-(x-a)^2) (density a x*(c y-c x)))
  rw [← e,abs_mul,abs_of_pos (cpos y),abs_mul,abs_of_nonneg u.1] at d
  linarith only [t,d,mul_le_mul_of_nonneg_right u.2 (abs_nonneg (c y-c x)),cLip hx hy,
    mul_le_mul_of_nonneg_left (unitF hy).2.2.2.2.1 (abs_nonneg (density a y-density a x))]
def tilted (a x : ℝ) := density a x+72*x
def primitive (a x : ℝ) := area (tilted a) x - 36*x^2
lemma tiltOrder {a : ℝ} (ha : UnitI a) : OrderedOn (tilted a) := by
  intro x y hx hy he
  have h := densityLip ha hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
  unfold tilted
  linarith only [(abs_le.mp h).1]
lemma tangentArea {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    -(36*(y-x)^2) ≤ primitive a y-primitive a x-density a x*(y-x) := by
  unfold primitive
  rcases le_total x y with e|e
  · have d := (areaSlope (tiltOrder ha) hx hy e).1
    unfold tilted at d ⊢;linarith
  · have d := (areaSlope (tiltOrder ha) hy hx e).2
    unfold tilted at d ⊢;linarith
lemma primitiveTaylor {a x y : ℝ} (ha : UnitI a) (hx : UnitI x) (hy : UnitI y) :
    |primitive a y-primitive a x-density a x*(y-x)| ≤ 108*(y-x)^2 := by
  have g := mul_le_mul_of_nonneg_right (densityLip ha hx hy) (abs_nonneg (y-x))
  rw [← abs_mul,mul_assoc,← sq,sq_abs] at g
  rw [abs_le]
  constructor
  · linarith only [tangentArea ha hx hy,sq_nonneg (y-x)]
  · linarith only [tangentArea ha hy hx,(abs_le.mp g).2]
def prim (a x : ℝ) := primitive a x-primitive a 0
lemma primBound {a x : ℝ} (ha : UnitI a) (hx : UnitI x) : |prim a x| ≤ 112 := by
  have h0 : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have t := primitiveTaylor ha h0 hx
  rw [sub_zero] at t
  have d := densityRange ha h0
  have u := mul_le_mul_of_nonneg_left hx.2 d.1
  rw [prim,abs_le]
  constructor <;> nlinarith only [(abs_le.mp t).1,(abs_le.mp t).2,
    mul_nonneg d.1 hx.1,u,d.2,pow_le_pow_left₀ hx.1 hx.2 2]
end Two
