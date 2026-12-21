import TwoPrimitive
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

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
end Two
