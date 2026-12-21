import RestartTail
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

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



def trim (p : Vec) (w : ℝ) := excess p w true + excess p w false
def tilt (a : ℝ) := radial a * (2*a-1)/2
lemma tiltSmall {a : ℝ} (ha : UnitI a) : |tilt a| ≤ 1 := by
  rw [tilt,abs_div,abs_mul,abs_of_pos (radpos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t : |2*a-1| ≤ 1 := by rw [abs_le];constructor <;>linarith [ha.1,ha.2]
  linarith only [mul_le_one₀ (unitF ha).2.2.2.1 (abs_nonneg _) t]

lemma trimCost {m a : ℝ} (p : Vec) (w : ℝ) (ha : m ≤ a) (hb : m ≤ 1-a) :
    m*trim p w ≤ err p w a := by
  rw [trim,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (excessNN _ _ _))
    (mul_le_mul_of_nonneg_right hb (excessNN _ _ _))

structure Sweep (R T x y w E : ℝ) : Prop where
  hx : UnitI x
  hy : UnitI y
  he : 0 ≤ E
  ht : R ≤ T
  size : 2*R*(T-R) ≤ AltRM.f x*w^2
  prog : |w*(y-x)| ≤ 4*(T-R)
  move : R*(y-x)^2 ≤ 4*(T-R)
  approx : |R*(y-x)-c x*w| ≤ 4*(T-R)+E

lemma clippedMove (p g w : ℝ) (hp : 0 ≤ p) (h : |g| ≤ |w|) :
    |max 0 (p+g)-p| ≤ |w| := by
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp h).1,le_max_right (0:ℝ) (p+g)]
  · rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith [(abs_le.mp h).2,abs_nonneg w]

lemma geomSweep (p q : Vec) (x y w : ℝ)
    (h : q = upd p w) (hp : ∀ i, 0 ≤ p i)
    (hx : x = mix p true) (hy : y = mix q true) :
    Sweep (len p) (len q) x y w (trim p w) := by
  have hq : ∀ i, 0 ≤ q i := h.symm ▸ updNN p w
  have px : UnitI x := hx.symm ▸ (show UnitI (mix p true) from in01 (prob p hp))
  have py : UnitI y := hy.symm ▸ (show UnitI (mix q true) from in01 (prob q hq))
  have hr := progress p w hp
  dsimp only at hr
  rw [← h,← hx,← hy] at hr
  have z : 0 ≤ w*(y-x) := by linarith only [hr.1,hr.2.1]
  let m := p true+p false
  have d : m*(y-x) = (1-y)*(q true-p true)-y*(q false-p false) := by
    have t := (decomp p hp).1
    have u := (decomp q hq).1
    rw [← hx] at t
    rw [← hy] at u
    unfold m;linarith
  have t : q true = max 0 (p true+(1-x)*w) := by simp [h,hx,upd]
  have u : q false = max 0 (p false+(-x)*w) := by simp [h,hx,upd]
  have e1 : q true - p true = (1-x)*w + excess p w true := by
    simp [excess,h,hx,index]
  have e2 : q false - p false = -x*w + excess p w false := by
    simp [excess,h,hx,index]
  have e := add_nonneg (excessNN p w true) (excessNN p w false)
  have s := (unitF px).2.2.2.1
  refine ⟨px,py,e,hr.1,?_,by rw [abs_of_nonneg z];exact hr.2.2,?_,?_⟩
  · have c1 : q true^2 ≤ (p true+(1-x)*w)^2 := by
      rw [t];rcases le_total 0 (p true+(1-x)*w) with g|g
      · rw [max_eq_right g]
      · rw [max_eq_left g,zero_pow (by decide : 2≠0)];exact sq_nonneg _
    have c2 : q false^2 ≤ (p false+-x*w)^2 := by
      rw [u];rcases le_total 0 (p false+-x*w) with g|g
      · rw [max_eq_right g]
      · rw [max_eq_left g,zero_pow (by decide : 2≠0)];exact sq_nonneg _
    have k : p true*((1-x)*w)+p false*(-x*w)=0 := by
      rw [hx];linear_combination w*(decomp p hp).1
    rw [AltRM.f]
    linarith only [c1,c2,k,lenSq p,lenSq q,sq_nonneg (len q-len p)]
  · have c1 : |q true - p true| ≤ |w| := by
      rw [t];apply clippedMove _ _ _ (hp _)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr px.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [px.1])
    have c2 : |q false - p false| ≤ |w| := by
      rw [u];apply clippedMove _ _ _ (hp _)
      rw [abs_mul,abs_neg,abs_of_nonneg px.1]
      exact mul_le_of_le_one_left (abs_nonneg _) px.2
    have l : len p*|y-x| ≤ |w| := by
      apply (mul_le_mul_of_nonneg_right (len_le p hp) (abs_nonneg (y-x))).trans
      rw [← abs_of_nonneg (add_nonneg (hp true) (hp false)),← abs_mul,d]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg py.1,abs_of_nonneg (sub_nonneg.mpr py.2)]
      linarith only [mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr py.2),
        mul_le_mul_of_nonneg_left c2 py.1]
    have l' := mul_le_mul_of_nonneg_right l (abs_nonneg (y-x))
    rw [mul_assoc,← sq,sq_abs,← abs_mul,abs_of_nonneg z] at l'
    exact l'.trans hr.2.2
  · have a : |(2*x-1)* (w*(y-x))| ≤ 4*(len q-len p) := by
      rw [abs_mul,abs_of_nonneg z]
      exact (mul_le_of_le_one_left z (by rw [abs_le];constructor <;> linarith [px.1,px.2])).trans hr.2.2
    have b : |(1-y)*excess p w true-y*excess p w false| ≤ trim p w := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg py.1,abs_of_nonneg (sub_nonneg.mpr py.2),
        abs_of_nonneg (excessNN _ _ _),abs_of_nonneg (excessNN _ _ _)]
      exact add_le_add (mul_le_of_le_one_left (excessNN _ _ _) (by linarith [py.1]))
        (mul_le_of_le_one_left (excessNN _ _ _) py.2)
    have l : m*(y-x)-AltRM.f x*w = (2*x-1)*(w*(y-x))+
          ((1-y)*excess p w true-y*excess p w false) := by
      rw [d,e1,e2,AltRM.f];ring
    have eq : len p*(y-x)-c x*w = radial x*(m*(y-x)-AltRM.f x*w) := by
      rw [radialEq _ hp,← hx,cRad];unfold m;ring
    rw [eq,abs_mul,abs_of_pos (radpos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) s).trans
    rw [l]
    exact (abs_add_le _ _).trans (add_le_add a b)



def adjust (a x R S : ℝ) := R/S * prim a x
lemma adjustBound {a x R S : ℝ} (ha : UnitI a) (hx : UnitI x) (hr : 0 ≤ R) (hs : 0 < S)
    (he : R ≤ 20*S) : |adjust a x R S| ≤ 2240 := by
  rw [adjust,abs_mul,abs_of_nonneg (div_nonneg hr hs.le)]
  exact (mul_le_mul ((div_le_iff₀ hs).mpr he) (primBound ha hx) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)
lemma tangentF (x a : ℝ) :
    radial a*AltRM.f x/2 - c x/2 ≤ -tilt a*(x-a) := by
  have u := Links.tangentStep (radial x) (radial a) 1 1 (radpos _).le (radpos _).le one_pos
  rw [pow_succ (radial x) 2,radsq,radsq] at u
  rw [cRad,tilt,AltRM.f]
  unfold AltRM.f at u
  linarith only [u,mul_nonneg (radpos a).le (sq_nonneg (x-a))]
namespace Sweep
variable {R T x y w E a : ℝ}
lemma energy (h : Sweep R T x y w E) (hw : |w| ≤ 1) :
    R*(radial a*(T-R)-w*(y-x)/2) ≤ -tilt a*(x-a)*w^2 + 2*(T-R)+E := by
  have g : |w*(R*(y-x)-c x*w)| ≤ 4*(T-R)+E := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans h.approx
  linarith only [mul_le_mul_of_nonneg_left h.size (radpos a).le,
    mul_le_mul_of_nonneg_right (tangentF x a) (sq_nonneg w),(abs_le.mp g).1,h.he]
lemma integral (h : Sweep R T x y w E) (hr : 0 < R) (ha : UnitI a) :
    |R*(prim a y-prim a x) - (x-a)^2*w| ≤ 448*(T-R)+4*E := by
  have e : R*(prim a y-prim a x) - (x-a)^2*w =
    R*(primitive a y-primitive a x-density a x*(y-x)) + density a x*(R*(y-x)-c x*w) := by
    have z : density a x*c x = (x-a)^2 := div_mul_cancel₀ _ (cpos x).ne'
    unfold prim;linear_combination w*z
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_nonneg (densityRange ha h.hx).1]
  linarith only [mul_le_mul_of_nonneg_left (primitiveTaylor ha h.hx h.hy) hr.le,
    mul_le_mul (densityRange ha h.hx).2 h.approx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4),
    h.move]
lemma adjustStep {S W : ℝ} (h : Sweep R T x y w E) (hr : 0 < R) (hs : 0 < S)
    (hsw : S ≤ W) (hb : T ≤ 20*W) (ha : UnitI a) :
    |S*(adjust a y T W-adjust a x R S) - (x-a)^2*w| ≤ 448*(T-R)+4*E+
      112*((T-R)+20*(W-S)) := by
  have hw := hs.trans_le hsw
  have eq : S*(adjust a y T W-adjust a x R S) - (x-a)^2*w =
      R*(prim a y-prim a x)-(x-a)^2*w + prim a y*((T-R)-T/W*(W-S)) := by
    unfold adjust;field_simp;ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine add_le_add (h.integral hr ha) ?_
  rw [abs_mul]
  apply mul_le_mul (primBound ha h.hy) _ (abs_nonneg _) (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr h.ht),abs_mul,abs_of_nonneg (div_nonneg (hr.trans_le h.ht).le hw.le),
    abs_of_nonneg (sub_nonneg.mpr hsw)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr hb) (sub_nonneg.mpr hsw))
end Sweep

lemma crossA {x y a w R T : ℝ} (ha : UnitI a) (hw : |w| ≤ 1)
    (h : |w*(y-x)| ≤ 4*(T-R)) :
    -tilt a*(x-a)*w^2-tilt a*((-w)^2*(-(y-a))) ≤ 4*(T-R) := by
  rw [show -tilt a*(x-a)*w^2-tilt a*((-w)^2*(-(y-a))) =
    tilt a * (w * (w*(y-x))) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (tiltSmall ha)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hw).trans h)
lemma crossB {x y a b w R T : ℝ} (ha : UnitI a) (hb : UnitI b) (hx : UnitI x) (hy : UnitI y)
    (h : |w*(y-x)| ≤ 4*(T-R)) :
    -tilt b*w*(-(y-a))^2+tilt b*((x-a)^2*w) ≤ 8*(T-R) := by
  rw [show -tilt b*w*(-(y-a))^2+tilt b*((x-a)^2*w) =
    -tilt b * ((y-a+(x-a))*(w*(y-x))) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,abs_mul]
  apply (mul_le_of_le_one_left (by positivity) (tiltSmall hb)).trans
  have g : |y-a+(x-a)| ≤ 2 := (abs_add_le _ _).trans (by linarith [gapUnit hy ha,gapUnit hx ha])
  linarith only [mul_le_mul g h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]



def gCorr (a b : ℝ) (n : ℕ) :=
  let A := normal a b
  tilt b * adjust a (X A n) (R A n) (S A n) -
  tilt a * adjust b (Y A n) (S A n) (R A n)
def gEnergy (a b : ℝ) (n : ℕ) := H a b n + gCorr a b n
def margin (a b : ℝ) := min (min a (1-a)) (min b (1-b))
def spills (a b : ℝ) (n : ℕ) :=
  trim (seedP (normal a b) n) (V a b n) + trim (seedQ (normal a b) n) (-U a b (n+1))
lemma spillCost (a b : ℝ) (n : ℕ) : margin a b*spills a b n ≤ cut a b n := by
  rw [spills,mul_add,cut]
  apply add_le_add <;> apply trimCost <;> unfold margin <;> simp
lemma scaledError {R m z D E : ℝ} (hr : 0 < R) (hm : 10 ≤ m*R) (he : 0 ≤ E)
    (h : R*z ≤ 3000*D+5*E) : z ≤ 3000*(D/R) + m*E/2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc,mul_comm R 3000,mul_assoc,mul_div_cancel₀ _ hr.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hm he]
lemma timesTilt {a z B : ℝ} (ha : UnitI a) (h : |z| ≤ B) : |tilt a*z| ≤ B := by
  rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (tiltSmall ha)).trans h

set_option maxHeartbeats 700000 in
lemma pairGlobal {a b x y X Y R S T W E F m : ℝ} (ha : UnitI a) (hb : UnitI b)
    (hr : 0 < R) (hs : 0 < S) (hm : 10 ≤ m*R) (hn : 10 ≤ m*S)
    (ht : T ≤ 20*W) (hw : W ≤ 20*T)
    (p : Sweep R T x X (y-b) E) (q : Sweep S W y Y (-(X-a)) F) :
    radial a*(T-R)+radial b*(W-S)-((y-b)*(X-x)+(-(X-a))*(Y-y))/2+
      tilt b*(adjust a X T W-adjust a x R S)-tilt a*(adjust b Y W T-adjust b y S R)
       ≤ 3000*((T-R+(W-S))/R)+3000*((T-R+(W-S))/S)+m*(E+F) := by
  have r : radial a*(T-R)-(y-b)*(X-x)/2-tilt a*(adjust b Y W T-adjust b y S R) ≤
      3000*((T-R+(W-S))/R)+m*(E+F)/2 := by
    apply scaledError hr hm (add_nonneg p.he q.he)
    have u := (abs_le.mp (timesTilt ha (q.adjustStep hs hr p.ht hw hb))).1
    have g := crossA ha (gapUnit q.hx hb) p.prog
    rw [neg_sq] at g
    linarith only [p.energy (a:=a) (gapUnit q.hx hb),u,g,p.ht,q.ht,p.he,q.he]
  have s : radial b*(W-S)-(-(X-a))*(Y-y)/2+tilt b*(adjust a X T W-adjust a x R S) ≤
      3000*((T-R+(W-S))/S)+m*(E+F)/2 := by
    apply scaledError hs hn (add_nonneg p.he q.he)
    have u := (abs_le.mp (timesTilt hb (p.adjustStep hr hs q.ht ht ha))).2
    have g := crossB ha hb p.hx p.hy p.prog
    linarith only [q.energy (a:=b) (by rw [abs_neg];exact gapUnit p.hy ha),u,g,p.ht,q.ht,p.he,q.he]
  linarith only [r,s]

namespace Far
variable {a b : ℝ}
lemma ha (h : Far a b) : UnitI a := ⟨h.op.1.le,h.op.2.1.le⟩
lemma hb (h : Far a b) : UnitI b := ⟨h.op.2.2.1.le,h.op.2.2.2.1.le⟩
lemma marg (h : Far a b) : 0 < margin a b :=
  lt_min (lt_min h.op.1 (sub_pos.mpr h.op.2.1)) (lt_min h.op.2.2.1 (sub_pos.mpr h.op.2.2.2.1))
lemma balanced (h : Far a b) :
    let A := normal a b
    ∀ᶠ n in atTop, 0 < R A n ∧ 0 < S A n ∧ R A n ≤ 20*S A n ∧ S A n ≤ 20*R A n ∧
      10 ≤ margin a b*R A n ∧ 10 ≤ margin a b*S A n := by
  intro A
  filter_upwards [h.valid,h.hr.eventually (eventually_ge_atTop (2*cap A)),
    h.hs.eventually (eventually_ge_atTop (2*cap A)),h.hr.eventually (eventually_ge_atTop (10/margin a b)),
    h.hs.eventually (eventually_ge_atTop (10/margin a b))] with t ht u v x y
  exact ⟨ht.1,ht.2.1,by linarith only [v,(balance A t).1],by linarith only [u,(balance A t).2],
    (div_le_iff₀' h.marg).mp x,(div_le_iff₀' h.marg).mp y⟩
lemma corrBound (h : Far a b) : ∀ᶠ n in atTop, |gCorr a b n| ≤ 4480 := by
  filter_upwards [h.balanced] with n hn
  obtain ⟨r,s,t,w,_⟩ := hn
  let A := normal a b
  have x : UnitI (X A n) := in01 (stateX A n)
  have y : UnitI (Y A n) := in01 (stateY A n)
  exact (abs_sub _ _).trans ((add_le_add
    (timesTilt h.hb (adjustBound h.ha x r.le s t)) (timesTilt h.ha (adjustBound h.hb y s.le r w))).trans
    (by norm_num))
lemma globalStep (h : Far a b) :
    let A := normal a b
    ∀ᶠ n in atTop, inc (gEnergy a b) n ≤
     3000*(inc (total A) n/R A n)+3000*(inc (total A) n/S A n) := by
  intro A
  filter_upwards [h.balanced,(tendsto_add_atTop_nat 1).eventually h.balanced] with n hn hp
  have p := p_step A n
  have q := q_step A n
  rw [show D A n = Y A n-b from formulaD a b n] at p
  rw [show E A n = -(X A (n+1)-a) by rw [neg_sub];exact formulaE a b n] at q
  have t := pairGlobal h.ha h.hb hn.1 hn.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2 hp.2.2.1 hp.2.2.2.1
    (geomSweep _ _ (X A n) (X A (n+1)) _ p (seedposP _ _) rfl rfl)
    (geomSweep _ _ (Y A n) (Y A (n+1)) _ q (seedposQ _ _) rfl rfl)
  have z := energyStep a b n
  rw [dx,dy,formulaD,formulaE] at z
  have j := spillCost a b n
  simp only [spills,V,U] at j
  simp only [inc,L] at z
  have l : inc (total A) n = R A (n+1)-R A n+(S A (n+1)-S A n) := by unfold inc total;ring
  rw [l]
  unfold inc gEnergy gCorr
  simp only [R,S,A] at t z ⊢
  linarith only [t,z,j]
end Far


lemma logLower (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) (hg : y ≤ 2*x) :
    (y-x)/x ≤ 2*(log y-log x) := by
  have hp := hx.trans_le hy
  have e := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at e
  have g : (y-x)/x ≤ 2*((y-x)/y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx hp]
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hy)]
  rw [sub_div y x y,div_self hp.ne'] at g
  linarith
lemma twoScale {u x y D W : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (hd : u ≤ 2*D) (h : y ≤ 21*x) (e : D/y ≤ 2*W) : u/x ≤ 84*W := by
  have g : u/x ≤ 21*(u/y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
    linarith only [mul_le_mul_of_nonneg_left h hu]
  linarith only [g,e,div_le_div_of_nonneg_right hd hy.le,show 2*D/y=2*(D/y) by ring]

namespace Far
variable {a b : ℝ}
lemma logStepBound (h : Far a b) : ∀ᶠ n in atTop,
    inc (gEnergy a b) n ≤ 504000*logStep (L a b) n := by
  let A := normal a b
  filter_upwards [h.globalStep,h.balanced,h.hl.eventually (eventually_ge_atTop 8)] with n z t l
  have g := logLower _ _ (show 0 < L a b n by linarith only [l]) (strictL h.op n).le
    (by have y := stepCap a b h.op n;unfold inc at y;linarith only [l,y])
  have u : 0 ≤ inc (total A) n := sub_nonneg.mpr (totalMono _ (Nat.le_succ n))
  have f := (compareInc a b h.op n).1
  have r : L a b n ≤ 21*R A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.2.1])
  have s : L a b n ≤ 21*S A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.1])
  have lt : 0 < L a b n := by linarith
  change inc (L a b) n/L a b n ≤ 2*logStep (L a b) n at g
  linarith only [z,twoScale u t.1 lt f r g,twoScale u t.2.1 lt f s g]
lemma energyBound (h : Far a b) : ∃ C : ℝ, ∀ᶠ n in atTop,
    H a b n ≤ C+504000*log (L a b n) := by
  obtain ⟨B,hb⟩ := increments (fun t => 504000*log (L a b t)-gEnergy a b t) (by
    filter_upwards [h.logStepBound] with t ht
    unfold inc logStep at ht; linarith only [ht])
  refine ⟨4480-B,?_⟩
  filter_upwards [hb,h.corrBound] with t ht hv
  unfold gEnergy at ht
  linarith only [ht,(abs_le.mp hv).1]
theorem logGrowth (h : Far a b) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    L a b n*(U a b n^2+V a b n^2) ≤ K*(1+log (L a b n)) := by
  obtain ⟨C,hc⟩ := h.energyBound
  refine ⟨42*(|C|+504001),by positivity,?_⟩
  filter_upwards [h.balanced,hc,h.hl.eventually (eventually_ge_atTop 1)] with n t ht l
  let A := normal a b
  have r : L a b n ≤ 21*R A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.2.1])
  have s : L a b n ≤ 21*S A n := (compare a b h.op n).2.trans (by
    change R A n + S A n ≤ _
    linarith only [t.2.2.1])
  have f : R A n*U a b n^2 ≤ 2*loss a (seedP A n) :=
    (lossBounds _ _ ⟨h.op.1,h.op.2.1⟩ (seedposP A n)).1
  have g : S A n*V a b n^2 ≤ 2*loss b (seedQ A n) :=
    (lossBounds _ _ ⟨h.op.2.2.1,h.op.2.2.2.1⟩ (seedposQ A n)).1
  unfold H at ht
  linarith only [f,g,mul_le_mul_of_nonneg_right r (sq_nonneg (U a b n)),
    mul_le_mul_of_nonneg_right s (sq_nonneg (V a b n)),ht,(abs_le.mp (h.uvb n)).1,
    le_abs_self C,log_nonneg l,mul_nonneg (abs_nonneg C) (log_nonneg l)]
end Far

lemma smallSq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1/4:ℝ)))^2 = (√x)⁻¹ := by
  rw [← rpow_mul_natCast hx.le,Real.sqrt_eq_rpow,← Real.rpow_neg hx.le]
  norm_num
lemma logToSmall {x y C : ℝ} (hx : 1 ≤ x) (hc : 0 < C)
    (h : x*y^2 ≤ C*(1+log x)) : |y| ≤ √(2*C)*x^(-(1/4:ℝ)) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have l := Real.log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at l
  have z : x*y^2 ≤ 2*C*√x := h.trans (by linarith only [mul_le_mul_of_nonneg_left l hc.le,hc])
  have g : 0 ≤ √(2*C)*x^(-(1/4:ℝ)) := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) g).mp
  rw [sq_abs,mul_pow,smallSq hp,sq_sqrt (by positivity : 0 ≤ 2*C)]
  apply le_of_mul_le_mul_left _ hp
  apply z.trans_eq
  have t := sqrt_pos.mpr hp
  rw [← mul_assoc,← div_eq_mul_inv,eq_div_iff t.ne',mul_assoc,← sq,sq_sqrt hp.le,mul_comm]

def SmallDev (a b : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
  |U a b t| ≤ C * small (L a b) t ∧ |V a b t| ≤ C * small (L a b) t

lemma Far.smallDev {a b : ℝ} (h : Far a b) : SmallDev a b := by
  obtain ⟨C,hc,he⟩ := h.logGrowth
  refine ⟨√(2*C),by positivity,?_⟩
  filter_upwards [he,h.hl.eventually (eventually_ge_atTop 1)] with t g e
  have u : 0 ≤ L a b t := by linarith
  exact ⟨logToSmall e hc ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) u).trans g),
    logToSmall e hc ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) u).trans g)⟩

theorem Far.actual {a b : ℝ} (h : Far a b) : Tail a b := by
  obtain ⟨C,_,he⟩ := h.smallDev
  have e := (smallLimit h.hl).const_mul C
  rw [mul_zero] at e
  have l := e.neg
  rw [neg_zero] at l
  have f : Tendsto (U a b) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (he.mono fun _ z => (abs_le.mp z.1).1) (he.mono fun _ z => (abs_le.mp z.1).2)
  have g : Tendsto (V a b) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l e
    (he.mono fun _ z => (abs_le.mp z.2).1) (he.mono fun _ z => (abs_le.mp z.2).2)
  exact ⟨h,by simpa [U] using f.add_const a,by simpa [V] using g.add_const b⟩

end Restart
