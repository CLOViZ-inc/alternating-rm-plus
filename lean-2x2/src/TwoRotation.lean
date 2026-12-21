import TwoBoundary
noncomputable section
namespace Two
namespace Weighted
open Orbit GlobalRM Filter Topology Real
def rho (m : ℕ) (x : ℝ) := 1/2+((1+m)*x-1)/(2*√(m:ℝ))
def stretch (m : ℕ) := (1+(m:ℝ))/(2*√(m:ℝ))
def massScale (m : ℕ) := (1+(m:ℝ))/(2*m)
def rotate (m : ℕ) (p : Vec) : Vec := fun i =>
  massScale m/2*(totalM m p+(if i then 1 else -1)*√(m:ℝ)*(p true-p false))

variable {m : ℕ}
lemma slope (m : ℕ) (x y : ℝ) : rho m x-rho m y = stretch m*(x-y) := by
  simp only [stretch,rho,div_eq_mul_inv];ring
lemma rmass (m : ℕ) (p : Vec) :
    rotate m p true + rotate m p false = massScale m*totalM m p := by
  simp only [rotate,if_true,Bool.false_eq_true,if_false];ring

lemma rprob (hm : 0 < m) (p : Vec) (hp : 0 < totalM m p) :
    mix (rotate m p) true = rho m (readM m p true) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have z : 0 < massScale m := by unfold massScale;positivity
  have q := sqrt_pos.mpr h
  rw [mixTrue,AltRM.prob,rmass,if_neg (mul_pos z hp).ne',rotate,if_pos rfl,rho,readTop,
    if_neg (show p true+m*p false ≠ 0 from hp.ne')]
  unfold totalM at hp ⊢
  field_simp
  have sq := sq_sqrt h.le
  generalize √(m:ℝ) = y at sq ⊢
  rw [← sq];ring

lemma alphaR (hm : 0 < m) (x : ℝ) :
    alpha (rho m x) = (1+m)*grouped m x-3/4 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have q := sqrt_pos.mpr h
  rw [alpha,AltRM.f,rho,grouped]
  field_simp
  have sq := sq_sqrt h.le
  generalize √(m:ℝ) = y at sq ⊢
  rw [← sq];ring

lemma rnorm (hm : 0 < m) (p : Vec) : len (rotate m p)^2 =
    massScale m^2 * ((1+(m:ℝ))/2) * normM m p^2 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [lenSq,normM,sq_sqrt (by positivity)]
  simp only [rotate,if_true,Bool.false_eq_true,if_false]
  unfold totalM
  linear_combination (massScale m^2/2*(p true-p false)^2)*sq_sqrt h.le

lemma radd (hm : 0 < m) (p q : Vec) (x w : ℝ)
    (e : ∀ i, q i = p i+(index i-x)*w) (i : Bool) :
    rotate m q i = rotate m p i + (index i-rho m x)*(stretch m*w) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have z := sqrt_pos.mpr h
  unfold rotate totalM
  rw [e true,e false]
  simp only [index,rho,massScale,stretch,if_true,Bool.false_eq_true,if_false]
  cases i <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp
  all_goals
    have sq := sq_sqrt h.le
    generalize √(m:ℝ) = y at sq ⊢
    rw [← sq];ring

lemma rstep (hm : 0 < m) (p q : Vec) (w : ℝ) (hp : 0 < totalM m p)
    (e : ∀ i, q i = p i + (index i-readM m p true)*w)
    (hq : ∀ i, 0 ≤ rotate m q i) : rotate m q = upd (rotate m p) (stretch m*w) := by
  funext i
  unfold upd
  rw [rprob hm p hp,← show index i = (if i then 1 else 0) from rfl,← radd hm p q _ _ e i,max_eq_right (hq i)]

lemma escapeAxis (hm : 1 < m) : 1 < rho m 1 := by
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  have p : 0 < (m:ℝ) := by linarith
  have u : √(m:ℝ) < (m:ℝ) := by nlinarith [sq_sqrt p.le]
  have z := sqrt_pos.mpr p
  unfold rho
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
  linarith

lemma pairSteps (hm : 0 < m) (a b : ℝ) (t : ℕ)
    (p : 0 < totalM m (Pm m a b t)) (q : 0 < totalM m (Qm m a b t))
    (p' : 0 < totalM m (Pm m a b (t+1)))
    (ep : ∀ i, 0 < Pm m a b (t+1) i) (eq : ∀ i, 0 < Qm m a b (t+1) i)
    (rp : ∀ i, 0 ≤ rotate m (Pm m a b (t+1)) i)
    (rq : ∀ i, 0 ≤ rotate m (Qm m a b (t+1)) i) :
    rotate m (Pm m a b (t+1)) = upd (rotate m (Pm m a b t))
        (mix (rotate m (Qm m a b t)) true-rho m b) ∧
    rotate m (Qm m a b (t+1)) = upd (rotate m (Qm m a b t))
        (rho m a-mix (rotate m (Pm m a b (t+1))) true) := by
  rw [rprob hm _ q,rprob hm _ p',slope,slope]
  constructor
  · apply rstep hm _ _ _ p _ rp
    intro i
    have e := ep i
    rw [stepP,plusM] at e ⊢
    exact max_eq_right ((lt_max_iff.mp e).resolve_left (lt_irrefl _)).le
  · apply rstep hm _ _ _ q _ rq
    intro i
    have e := eq i
    rw [stepQ,plusM] at e ⊢
    exact max_eq_right ((lt_max_iff.mp e).resolve_left (lt_irrefl _)).le

lemma speedEq (hm : 0 < m) (k : ℕ) (hk : 4 < k) :
    delta (rho m (center m)) (rho m (off m k)) = speed m k := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have t : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have z := sqrt_pos.mpr h
  have u : (1+(m:ℝ))*(center m:ℝ)=1 := by rw [(bounds hm hk).1]; field_simp
  have l : rho m (center m) = 1/2 := by simp [rho,u]
  have f : (off m k:ℝ) = (center m:ℝ)*(1-1/(k:ℝ)) := by simp [off]
  unfold delta power speed
  rw [l,f,rho,← mul_assoc,u,one_mul,add_sub_cancel_left,div_pow,mul_pow,sq_sqrt h.le]
  congr 1
  field_simp;ring

lemma firstAxis (hm : 1 < m) (k : ℕ) (hk : 4 < k) :
    rotate m (Pm m (center m) (off m k) 1) false < 0 := by
  have mp : 0 < m := by omega
  have h : 1 < (m:ℝ) := by exact_mod_cast hm
  have z : 0 < (m:ℝ) := by linarith
  have b : 1 < √(m:ℝ) := by nlinarith [sqrt_nonneg (m:ℝ),sq_sqrt z.le]
  obtain ⟨ha,ha₀,ha₁,_,_,ht⟩ := bounds mp hk
  let a := (center m:ℝ)
  let v := (off m k:ℝ)
  have e : readM m (Pm m a v 0) true = a := by
    change readM m (fun _ => 0) true = _
    simp [readTop,a,ha]
  have y : Ym m a v 0 = a := e
  have pn : Pm m a v 1 true = (1-a)*(a-v) := by
    rw [stepP,plusM,y,e]
    change max 0 (0+(1-a)*(a-v)) = _
    rw [zero_add,max_eq_right (mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr ht)).le]
  have qn : Pm m a v 1 false = 0 := by
    rw [stepP,plusM,y,e]
    change max 0 (0+(0-a)*(a-v)) = 0
    rw [zero_add,max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha₀.le) (sub_pos.mpr ht).le)]
  change rotate m (Pm m a v 1) false < 0
  rw [rotate,totalM,pn,qn,mul_zero,add_zero,sub_zero]
  simp only [Bool.false_eq_true,if_false,neg_one_mul,neg_mul,← sub_eq_add_neg]
  apply mul_neg_of_pos_of_neg (by unfold massScale;positivity)
  exact sub_neg.mpr (lt_mul_of_one_lt_left (mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr ht)) (by simpa using b))

lemma totalNZ (hm : 0 < m) (p : Vec) (hp : ∀ i, 0 ≤ p i) (h : 0 < normM m p) :
    0 < totalM m p := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have l := hp true
  have r := hp false
  unfold totalM
  by_contra! e
  have z : p true = 0 := by nlinarith
  have u : p false = 0 := by nlinarith
  simp [normM,z,u] at h

lemma persist (hm : 0 < m) (p : Vec) (hp : ∀ i, 0 ≤ p i) (h : 0 < totalM m p) (w : ℝ) :
    0 < totalM m (plusM m p w) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have pos (i : Bool) : 0 ≤ plusM m p w i := le_max_left _ _
  by_contra! e
  unfold totalM at e
  have l : plusM m p w true ≤ 0 := by nlinarith [pos false]
  have r : plusM m p w false ≤ 0 := by nlinarith [pos true]
  simp only [plusM,index,if_true,Bool.false_eq_true,if_false,max_le_iff] at l r
  have z : p true^2+(m:ℝ)*p false^2 ≤ 0 := by
    have f := (back _ h).1
    unfold totalM at f
    linarith only [mul_le_mul_of_nonneg_left l.2 (hp true),
      mul_le_mul_of_nonneg_left r.2 (mul_nonneg hm'.le (hp false)),
      congrArg (fun x : ℝ => x*w) f]
  have z₁ : p true = 0 := by nlinarith [mul_nonneg hm'.le (sq_nonneg (p false))]
  have z₂ : p false = 0 := by
    by_contra u
    linarith only [z,sq_nonneg (p true),mul_pos hm' (sq_pos_of_ne_zero u)]
  simp [totalM,z₁,z₂] at h

lemma tailPos {a b : ℝ} (hm : 0 < m) (en : entryM m a b) :
    ∀ᶠ t in atTop, 0 < totalM m (Pm m a b t) ∧ 0 < totalM m (Qm m a b t) := by
  obtain ⟨n,e,f,_⟩ := en
  refine eventually_atTop.2 ⟨n,fun t ht => ?_⟩
  induction t,ht using Nat.le_induction with
  | base => exact ⟨totalNZ hm _ (pmPos _ _ _ _) e,totalNZ hm _ (qmPos _ _ _ _) f⟩
  | succ t ht ih =>
    rw [stepP,stepQ]
    exact ⟨persist hm _ (pmPos _ _ _ _) ih.1 _,persist hm _ (qmPos _ _ _ _) ih.2 _⟩

lemma inside (hm : 0 < m) (p : Vec) (hp : 0 < totalM m p)
    (e : 0 < readM m p true ∧ readM m p true < 1)
    (f : 0 < rho m (readM m p true) ∧ rho m (readM m p true) < 1) :
    (∀ i, 0 < p i) ∧ ∀ i, 0 < rotate m p i := by
  have u : 0 < (m:ℝ) := by exact_mod_cast hm
  have v : 0 < massScale m := by unfold massScale;positivity
  have z := mul_pos v hp
  rw [← rmass] at z
  rw [← rprob hm _ hp,mixTrue,AltRM.prob,if_neg z.ne'] at f
  constructor
  · intro i;cases i
    · have t := mul_pos hp (sub_pos.mpr e.2)
      rw [(back p hp).2] at t
      exact pos_of_mul_pos_right t u.le
    · rw [← (back p hp).1];exact mul_pos hp e.1
  · intro i;cases i
    · linarith only [(div_lt_iff₀ z).mp f.2]
    · simpa using (lt_div_iff₀ z).mp f.1

lemma rhoLim {x : SeqR} {a : ℝ} (m : ℕ) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun t => rho m (x t)) atTop (𝓝 (rho m a)) :=
  ((((hx.const_mul (1+(m:ℝ))).sub_const 1).div_const (2*√(m:ℝ))).const_add (1/2))

def lifts (m : ℕ) (a b : ℝ) (t : ℕ) := rotate m (Pm m a b t)
def liftq (m : ℕ) (a b : ℝ) (t : ℕ) := rotate m (Qm m a b t)
def Matches (p q : ℕ → Vec) (a b : ℝ) : Prop :=
  ∀ᶠ t in atTop, (∀ i, 0 < p (t+1) i) ∧ (∀ i, 0 < q (t+1) i) ∧
    p (t+1) = upd (p t) (mix (q t) true - b) ∧
    q (t+1) = upd (q t) (a - mix (p (t+1)) true)

theorem eventualPair {a b : ℝ} (hm : 0 < m) (en : entryM m a b)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (ra : 0 < rho m a ∧ rho m a < 1) (rb : 0 < rho m b ∧ rho m b < 1)
    (hx : Tendsto (Xm m a b) atTop (𝓝 a)) (hy : Tendsto (Ym m a b) atTop (𝓝 b)) :
    Matches (lifts m a b) (liftq m a b) (rho m a) (rho m b) := by
  have f := tailPos hm en
  filter_upwards [f,(tendsto_add_atTop_nat 1).eventually f,eventuallyIn hx ha.1 ha.2,
    eventuallyIn hy hb.1 hb.2,eventuallyIn (rhoLim m hx) ra.1 ra.2,
    eventuallyIn (rhoLim m hy) rb.1 rb.2] with t z z' x y u v
  obtain ⟨ep,rp⟩ := inside hm _ z'.1 x u
  obtain ⟨eq,rq⟩ := inside hm _ z'.2 y v
  exact ⟨rp,rq,pairSteps hm a b t z.1 z.2 z'.1 ep eq (fun i => (rp i).le) (fun i => (rq i).le)⟩

lemma massFromRotated {a b d : ℝ} (hm : 0 < m) (en : entryM m a b)
    (hy : Tendsto (Ym m a b) atTop (𝓝 b))
    (mat : Matches (lifts m a b) (liftq m a b) (rho m a) (rho m b))
    (rate : ∃ K : ℝ, 0 < K ∧ Scaled (fun t => len (liftq m a b t)) d K) :
    Attained m a b d := by
  have u : 0 < (m:ℝ) := by exact_mod_cast hm
  have v : 0 < massScale m := by unfold massScale;positivity
  obtain ⟨K,hk,g⟩ := rate
  have z := mul_pos v (radpos (rho m b))
  refine ⟨hy,_,div_pos hk z,?_⟩
  apply (g.div ((radLim (rhoLim m hy)).const_mul (massScale m)) z.ne').congr'
  have f : ∀ᶠ t in atTop, ∀ i, 0 < liftq m a b t i :=
    by
      obtain ⟨n,h⟩ := eventually_atTop.1 mat
      filter_upwards [eventually_ge_atTop (n+1)] with t ht
      obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
      exact (h u (by omega)).2.1
  filter_upwards [f,tailPos hm en] with t ht hp
  simp only [Pi.div_apply]
  rw [radialEq _ (fun i => (ht i).le),liftq,rmass,rprob hm _ hp.2,Ym]
  have k := radpos (rho m (readM m (Qm m a b t) true))
  rw [div_right_comm]
  congr 1
  field_simp;ring

def Approach (m : ℕ) : Prop :=
  ∀ k : ℕ, 4 < k →
    Tendsto (Xm m (center m) (off m k)) atTop (𝓝 (center m:ℝ)) ∧
    Tendsto (Ym m (center m) (off m k)) atTop (𝓝 (off m k:ℝ))

def AfterMatch (m : ℕ) : Prop :=
  ∀ k : ℕ, 4 < k →
    let a := (center m:ℝ)
    let b := (off m k:ℝ)
    let d := delta (rho m a) (rho m b)
    Matches (lifts m a b) (liftq m a b) (rho m a) (rho m b) →
    Tendsto (Xm m a b) atTop (𝓝 a) → Tendsto (Ym m a b) atTop (𝓝 b) →
    ∃ K : ℝ, 0 < K ∧ Scaled (fun t => len (liftq m a b t)) d K

theorem viaMatch (hm : 0 < m) (g : Approach m) (l : AfterMatch m) : ColumnLaw m := by
  intro k hk en
  obtain ⟨e,ha,ha',hb,_,ht⟩ := bounds hm hk
  obtain ⟨hx,hy⟩ := g k hk
  have u : (1+(m:ℝ))*(center m:ℝ)=1 := by rw [e];field_simp
  have z : rho m (center m) = 1/2 := by simp [rho,u]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have q := sqrt_pos.mpr h
  have v : 1 ≤ √(m:ℝ) := by
    have a : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith [sq_sqrt h.le]
  have p : 0 < rho m (off m k) ∧ rho m (off m k) < 1 := by
    unfold rho
    have b := mul_lt_mul_of_pos_left ht (by positivity : 0 < 1+(m:ℝ))
    have c := mul_pos (by positivity : 0 < 1+(m:ℝ)) hb
    have d : 0 < 2*√(m:ℝ) := by positivity
    constructor
    · rw [← sub_lt_iff_lt_add',(lt_div_iff₀ d)]
      linarith
    · rw [← lt_sub_iff_add_lt',(div_lt_iff₀ d)]
      linarith
  have hpair := eventualPair hm en ⟨ha,ha'⟩ ⟨hb,ht.trans ha'⟩ (by rw [z];norm_num) p hx hy
  rw [← speedEq hm k hk]
  exact massFromRotated hm en hy hpair (l k hk hpair hx hy)
end Weighted
end Two
