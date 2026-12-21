import TwoRotation
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
abbrev Game := Bool → Bool → ℝ
abbrev Vec := Bool → ℝ
def len (p : Vec) := Real.sqrt (p true ^ 2 + p false ^ 2)

class Seed where
  initP : Vec
  initQ : Vec
  hp : ∀ i, 0 ≤ initP i
  hq : ∀ i, 0 ≤ initQ i

variable [initial : Seed]
def seedstate (A : Game) : ℕ → Vec × Vec
  | 0 => (initial.initP,initial.initQ)
  | n+1 =>
    let p := (seedstate A n).1
    let q := (seedstate A n).2
    let p' := fun i => max 0 (p i+row A (mix p) (mix q) i)
    (p',fun j => max 0 (q j+col A (mix p') (mix q) j))
def seedP (A : Game) (t : ℕ) := (seedstate A t).1
def seedQ (A : Game) (t : ℕ) := (seedstate A t).2
def seedx (A : Game) (t : ℕ) := mix (seedP A t)
def seedy (A : Game) (t : ℕ) := mix (seedQ A t)
lemma seedposP (A : Game) (t : ℕ) (i : Bool) : 0 ≤ seedP A t i := by
  cases t
  · exact initial.hp _
  · exact le_max_left _ _
lemma seedposQ (A : Game) (t : ℕ) (i : Bool) : 0 ≤ seedQ A t i := by
  cases t
  · exact initial.hq _
  · exact le_max_left _ _
def R (A : Game) (n : ℕ) := len (seedP A n)
def S (A : Game) (n : ℕ) := len (seedQ A n)
def X (A : Game) (n : ℕ) := seedx A n true
def Y (A : Game) (n : ℕ) := seedy A n true
def r (A : Game) (j : Bool) := A true j - A false j
def s (A : Game) (i : Bool) := A i false - A i true
def interp (d : Vec) (u : ℝ) := u*d true + (1-u)*d false
def D (A : Game) (n : ℕ) := interp (r A) (Y A n)
def E (A : Game) (n : ℕ) := interp (s A) (X A (n+1))
def split (u : ℝ) (i : Bool) := if i then u else 1-u
def upd (p : Vec) (w : ℝ) : Vec := fun i =>
  max 0 (p i + ((if i then (1:ℝ) else 0) - mix p true)*w)

lemma mass {u : Vec} (h : valid u) : u true + u false = 1 := by
  simpa only [Fintype.sum_bool] using h.2
lemma in01 {u : Vec} (h : valid u) : 0 ≤ u true ∧ u true ≤ 1 :=
  ⟨h.1 _, by linarith [mass h,h.1 false]⟩
lemma stateX (A : Game) (n : ℕ) : valid (seedx A n) := prob _ (seedposP A n)
lemma stateY (A : Game) (n : ℕ) : valid (seedy A n) := prob _ (seedposQ A n)
lemma xf (A : Game) (n : ℕ) : seedx A n false = 1-X A n := by
  unfold X; linarith [mass (stateX A n)]
lemma yf (A : Game) (n : ℕ) : seedy A n false = 1-Y A n := by
  unfold Y; linarith [mass (stateY A n)]
lemma mixTrue (p : Vec) : mix p true = AltRM.prob (p true) (p false) := by
  simp [mix,GlobalRM.read,Fintype.sum_bool,uni,AltRM.prob]

lemma p_step (A : Game) (n : ℕ) : seedP A (n+1) = upd (seedP A n) (D A n) := by
  funext i
  change max 0 (seedP A n i + row A (seedx A n) (seedy A n) i) =
    max 0 (seedP A n i + ((if i then (1:ℝ) else 0) - X A n)*D A n)
  congr 2
  simp only [row,pay,dot,Fintype.sum_bool,xf,yf,D,interp,r,X,Y]
  cases i <;> simp <;> ring
lemma q_step (A : Game) (n : ℕ) : seedQ A (n+1) = upd (seedQ A n) (E A n) := by
  funext j
  change max 0 (seedQ A n j + col A (seedx A (n+1)) (seedy A n) j) =
    max 0 (seedQ A n j + ((if j then (1:ℝ) else 0) - Y A n)*E A n)
  congr 2
  simp only [col,pay,dot,Fintype.sum_bool,xf,yf,E,interp,s,X,Y]
  cases j <;> simp <;> ring

lemma decomp (p : Vec) (hp : ∀ i, 0 ≤ p i) :
    p true = (p true+p false)*mix p true ∧
    p false = (p true+p false)*(1-mix p true) := by
  rw [mixTrue]
  by_cases e : p true + p false = 0
  · rw [e,zero_mul,zero_mul]
    constructor <;> linarith [hp true,hp false]
  · simp only [AltRM.prob,if_neg e,mul_sub,mul_one,mul_div_cancel₀ _ e]
    constructor <;> ring
lemma lenSq (p : Vec) : len p ^ 2 = p true ^ 2 + p false ^ 2 :=
  Real.sq_sqrt (by positivity)
lemma lenNN (p : Vec) : 0 ≤ len p := Real.sqrt_nonneg _
lemma comp_le (p : Vec) (i : Bool) : p i ≤ len p := by
  cases i <;> nlinarith only [lenSq p,lenNN p,sq_nonneg (p true),sq_nonneg (p false)]
lemma len_le (p : Vec) (hp : ∀ i, 0 ≤ p i) : len p ≤ p true + p false := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (hp _) (hp _),by nlinarith [mul_nonneg (hp true) (hp false)]⟩
lemma updNN (p : Vec) (w : ℝ) (i : Bool) : 0 ≤ upd p w i := le_max_left _ _

lemma scalar (a b m d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : b ≤ m) (hm' : m ≤ 2*b) (hd : 0 ≤ d)
    (hz : m*d ≤ b^2-a^2) (hu : b^2-a^2 ≤ 2*(m*d)) :
    a ≤ b ∧ b-a ≤ 4*d ∧ d ≤ 4*(b-a) ∨ b = 0 ∧ a = 0 := by
  have hab : a ≤ b := by nlinarith only [ha,hb,mul_nonneg (hb.trans hm) hd,hz]
  rcases hb.eq_or_lt with h | h
  · exact Or.inr ⟨h.symm,le_antisymm (hab.trans h.ge) ha⟩
  left
  refine ⟨hab,?_,?_⟩
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [hu,mul_le_mul_of_nonneg_right hm' hd,mul_nonneg ha (sub_nonneg.mpr hab)]
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [hz,mul_le_mul_of_nonneg_right hm hd,sq_nonneg (b-a),mul_nonneg hb (sub_nonneg.mpr hab)]

lemma progress (p : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i) :
    let q := upd p w
    let d := w * (mix q true - mix p true)
    len p ≤ len q ∧ len q - len p ≤ 4*d ∧ d ≤ 4*(len q-len p) := by
  intro q d
  obtain ⟨ha,hb⟩ := decomp p hp
  obtain ⟨hn,hx⟩ := in01 (prob p hp)
  have hq : ∀ i, 0 ≤ q i := updNN p w
  have h := AltRM.clip_bridge _ w (p true + p false) hn hx (add_nonneg (hp _) (hp _))
  dsimp only at h
  rw [← ha,← hb] at h
  have eq : max 0 (p true+(1-mix p true)*w) = q true := by simp [q,upd]
  have eq' : max 0 (p false-mix p true*w) = q false := by simp [q,upd,sub_eq_add_neg]
  rw [eq,eq'] at h
  have e : w*(q true-mix p true*(q true+q false)) = (q true+q false)*d := by
    unfold d
    linear_combination w * (decomp q hq).1
  rw [e] at h
  by_cases h0 : len q = 0
  · have z : len p = 0 := by nlinarith only [h.1,h.2.1,lenSq p,lenSq q,h0]
    have eqz (r : Vec) (hr : len r = 0) : mix r true = 1/2 := by
      have zt : r true = 0 := by nlinarith only [lenSq r,hr,sq_nonneg (r false)]
      have zf : r false = 0 := by nlinarith only [lenSq r,hr,sq_nonneg (r true)]
      simp [mixTrue,AltRM.prob,zt,zf]
    simp [z,h0,d,eqz p z,eqz q h0]
  have md : 0 < q true + q false :=
    (lt_of_le_of_ne (lenNN q) (Ne.symm h0)).trans_le (len_le q hq)
  have hd := nonneg_of_mul_nonneg_right h.1 md
  exact (scalar _ _ _ d (lenNN p) (lenNN q) (len_le q hq)
    (by linarith [comp_le q true,comp_le q false]) hd
    (by linarith only [h.2.1,lenSq p,lenSq q])
    (by linarith only [h.2.2,lenSq p,lenSq q])).resolve_right fun hh => h0 hh.1

def capRaw (A : Game) := |A true true| + |A true false| + |A false true| + |A false false|
lemma cap0 (A : Game) : 0 ≤ capRaw A := by unfold capRaw; positivity
lemma entryCap (A : Game) (i j : Bool) : |A i j| ≤ capRaw A := by
  unfold capRaw; cases i <;> cases j <;> linarith [abs_nonneg (A true true),
    abs_nonneg (A true false),abs_nonneg (A false true),abs_nonneg (A false false)]
def value (A : Game) (n : ℕ) := pay A (seedx A n) (seedy A n)
def dx (A : Game) (n : ℕ) := D A n * (X A (n+1)-X A n)
def dy (A : Game) (n : ℕ) := E A n * (Y A (n+1)-Y A n)
lemma uniformPaySeed (A : Game) (B : ℝ) (hb : ∀ i j, |A i j| ≤ B) (j : Bool) (t : ℕ) :
    |∑ k, seedx A t k * A k j| ≤ B := by
  have hx : valid (seedx A t) := prob _ (seedposP A t)
  rw [abs_le]
  constructor
  · have l := expect (seedx A t) (fun i => -A i j) hx B (fun i => neg_le.mp (abs_le.mp (hb i j)).1)
    simp_rw [mul_neg,sum_neg_distrib] at l
    linarith
  · exact expect _ _ hx B fun i => (abs_le.mp (hb i j)).2

lemma vCap (A : Game) (n : ℕ) : |value A n| ≤ capRaw A := by
  unfold value
  rw [Orbit.transpose]
  have e := fun j => abs_le.mp (uniformPaySeed A _ (entryCap A) j n)
  rw [abs_le]
  refine ⟨?_,expect _ _ (stateY A n) _ (fun j => (e j).2)⟩
  have l := expect _ (fun j => -(∑ i, seedx A n i * A i j)) (stateY A n) (capRaw A)
    (fun j => neg_le.mp (e j).1)
  simp_rw [mul_neg,sum_neg_distrib] at l
  exact neg_le.mp l

lemma exchange (A : Game) (n : ℕ) :
    value A (n+1) - value A n = dx A n - dy A n := by
  simp only [value,pay,dot,Fintype.sum_bool,xf,yf,dx,dy,D,E,r,s,interp,X,Y]
  ring

lemma Rp (A : Game) (n : ℕ) : R A n ≤ R A (n+1) ∧
    R A (n+1)-R A n ≤ 4*dx A n ∧ dx A n ≤ 4*(R A (n+1)-R A n) := by
  unfold R dx X seedx
  rw [p_step]
  exact progress _ _ (seedposP A n)
lemma Sp (A : Game) (n : ℕ) : S A n ≤ S A (n+1) ∧
    S A (n+1)-S A n ≤ 4*dy A n ∧ dy A n ≤ 4*(S A (n+1)-S A n) := by
  unfold S dy Y seedy
  rw [q_step]
  exact progress _ _ (seedposQ A n)
lemma monoR (A : Game) : Monotone (R A) := monotone_nat_of_le_succ (fun n => (Rp A n).1)
lemma monoS (A : Game) : Monotone (S A) := monotone_nat_of_le_succ (fun n => (Sp A n).1)
def cap (A : Game) := capRaw A + R A 0 + S A 0
theorem balance (A : Game) (n : ℕ) :
    R A n ≤ 16*S A n + 8*cap A ∧ S A n ≤ 16*R A n + 8*cap A := by
  have a := Bridge.balance (R A) (S A) (value A) (dx A) (dy A) 4 (capRaw A)
    (by norm_num) (vCap A) (exchange A) (fun t => (Rp A t).2.1) (fun t => (Sp A t).2.2) n
  have b := Bridge.balance (S A) (R A) (fun t => -value A t) (dy A) (dx A) 4 (capRaw A)
    (by norm_num) (fun t => by rw [abs_neg];exact vCap A t)
    (fun t => by dsimp; linarith only [exchange A t]) (fun t => (Sp A t).2.1) (fun t => (Rp A t).2.2) n
  have r : 0 ≤ R A 0 := lenNN _
  have s : 0 ≤ S A 0 := lenNN _
  unfold cap;constructor <;> linarith

def Bounded (A : Game) : Prop := ∃ C : ℝ, ∀ n, R A n + S A n ≤ C
lemma boundedR (A : Game) (C : ℝ) (h : ∀ n, R A n ≤ C) : Bounded A :=
  ⟨17*C+8*cap A,fun n => by linarith only [(balance A n).2,h n]⟩
lemma boundedS (A : Game) (C : ℝ) (h : ∀ n, S A n ≤ C) : Bounded A :=
  ⟨17*C+8*cap A,fun n => by linarith only [(balance A n).1,h n]⟩
theorem divergent (A : Game) (h : ¬ Bounded A) :
    Tendsto (R A) atTop atTop ∧ Tendsto (S A) atTop atTop := by
  constructor
  · apply (monoR A).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h (boundedR A C fun n => (he n).le)
  · apply (monoS A).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h (boundedS A C fun n => (he n).le)
def index (i : Bool) : ℝ := if i then 1 else 0
def normal (a b : ℝ) : Game := fun i j => (index i-a)*(index j-b)
def OpenPair (a b : ℝ) := 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
    (a ≠ X (normal a b) 0 ∨ b ≠ Y (normal a b) 0)
def c (u : ℝ) := Real.sqrt (AltRM.f u ^ 3)
def N (A : Game) (a b : ℝ) : Prop :=
  ∃ t, 0 < R A t ∧ 0 < S A t ∧ c a*c b < 3*R A t*S A t

lemma formulaD (a b : ℝ) (t : ℕ) :
    D (normal a b) t = Y (normal a b) t - b := by
  simp only [D,interp,r,normal,index,if_true,Bool.false_eq_true,if_false]
  ring
lemma formulaE (a b : ℝ) (t : ℕ) :
    E (normal a b) t = a - X (normal a b) (t+1) := by
  simp only [E,interp,s,normal,index,if_true,Bool.false_eq_true,if_false]
  ring

def side (a v : ℝ) := max ((1-a)*v) (-a*v)
def phi (a b u v : ℝ) := side a v + side b (-u)
def U (a b : ℝ) (t : ℕ) := X (normal a b) t - a
def V (a b : ℝ) (t : ℕ) := Y (normal a b) t - b
lemma sideNonneg (a v : ℝ) (h : 0 < a ∧ a < 1) : 0 ≤ side a v := by
  rcases le_total 0 v with hv|hv
  · exact le_max_of_le_left (mul_nonneg (sub_nonneg.mpr h.2.le) hv)
  · exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.1.le) hv)
lemma sidePos (a v : ℝ) (h : 0 < a ∧ a < 1) (hv : v ≠ 0) : 0 < side a v := by
  rcases lt_or_gt_of_ne hv with p|p
  · exact lt_max_of_lt_right (mul_pos_of_neg_of_neg (neg_neg_of_pos h.1) p)
  · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr h.2) p)
lemma phiPos (a b u v : ℝ) (h : OpenPair a b) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < phi a b u v := by
  obtain ⟨a1,a2,b1,b2,_⟩ := h
  rcases hne with hu|hv
  · exact add_pos_of_nonneg_of_pos (sideNonneg _ _ ⟨a1,a2⟩)
      (sidePos _ _ ⟨b1,b2⟩ (neg_ne_zero.mpr hu))
  · exact add_pos_of_pos_of_nonneg (sidePos _ _ ⟨a1,a2⟩ hv) (sideNonneg _ _ ⟨b1,b2⟩)
lemma sideHom (a v k : ℝ) (hk : 0 ≤ k) : side a (k*v) = k*side a v := by
  simp only [side,mul_max_of_nonneg _ _ hk,mul_left_comm k]
lemma phiHom (a b u v k : ℝ) (hk : 0 ≤ k) : phi a b (k*u) (k*v) = k*phi a b u v := by
  rw [phi,← mul_neg,sideHom _ _ _ hk,sideHom _ _ _ hk,phi,mul_add]
lemma best (a z : ℝ) : ∃ i, side a z = (index i-a)*z := by
  rcases le_total ((1-a)*z) (-a*z) with h|h
  · exact ⟨false,by rw [side,max_eq_right h];simp [index]⟩
  · exact ⟨true,max_eq_left h⟩
lemma bestLe (a z : ℝ) (i : Bool) : (index i-a)*z ≤ side a z := by
  cases i <;> simp [index,side]

def radial (z : ℝ) := Real.sqrt (AltRM.f z)
def coeff (z : ℝ) := (2*z-1)/radial z
def diff (p : Vec) := p true-p false
lemma fpos (z : ℝ) : 0 < AltRM.f z := by
  unfold AltRM.f; nlinarith [sq_nonneg (2*z-1)]
lemma radpos (z : ℝ) : 0 < radial z := Real.sqrt_pos.mpr (fpos z)
lemma radsq (z : ℝ) : radial z ^ 2 = AltRM.f z := Real.sq_sqrt (fpos z).le
lemma radialEq (p : Vec) (h : ∀ i, 0 ≤ p i) :
    len p = (p true+p false)*radial (mix p true) := by
  have hm := add_nonneg (h true) (h false)
  have h' : len p ^ 2 = ((p true+p false)*radial (mix p true)) ^ 2 := by
    rw [lenSq,mul_pow,radsq,AltRM.f,mul_add,← mul_pow,← mul_pow,
        ← (decomp p h).1,← (decomp p h).2]
  exact (sq_eq_sq₀ (lenNN _) (mul_nonneg hm (radpos _).le)).mp h'
lemma diffEq (p : Vec) (h : ∀ i, 0 ≤ p i) : diff p = len p * coeff (mix p true) := by
  rw [radialEq p h,coeff,mul_assoc,mul_div_cancel₀ _ (radpos _).ne']
  unfold diff
  linarith only [(decomp p h).1,(decomp p h).2]
lemma radLim {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => radial (x n)) atTop (𝓝 (radial a)) :=
  ((h.pow 2).add (((tendsto_const_nhds (x:=(1:ℝ))).sub h).pow 2)).sqrt

def Regime (a b d : ℝ) : Prop :=
  Tendsto (X (normal a b)) atTop (𝓝 a) ∧ Tendsto (Y (normal a b)) atTop (𝓝 b) ∧
  ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Scaled (R (normal a b)) d L ∧ Scaled (S (normal a b)) d M

def power (a b : ℝ) := 7/2 + 4*(a-1/2)^2 + 4*(b-1/2)^2
def delta (a b : ℝ) := 1/power a b
lemma powerLower (a b : ℝ) : 3 < power a b := by
  unfold power; nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2)]
lemma deltaPos (a b : ℝ) : 0 < delta a b :=
  one_div_pos.mpr (by linarith [powerLower a b])
lemma betaEq (a b : ℝ) : beta a b = 1 - delta a b := rfl

end Restart
