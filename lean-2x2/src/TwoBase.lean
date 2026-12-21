import Orbit

/-! Two-action RM+. We keep exactly the original Orbit.state, indexed from zero.
The first action is true. Length comparison includes both clipping and zero states. -/
noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology
abbrev Game := Bool → Bool → ℝ
abbrev Vec := Bool → ℝ
def len (p : Vec) := Real.sqrt (p true ^ 2 + p false ^ 2)
def R (A : Game) (n : ℕ) := len (P A n)
def S (A : Game) (n : ℕ) := len (Q A n)
def X (A : Game) (n : ℕ) := x A n true
def Y (A : Game) (n : ℕ) := y A n true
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
lemma stateX (A : Game) (n : ℕ) : valid (x A n) := prob _ (posP A n)
lemma stateY (A : Game) (n : ℕ) : valid (y A n) := prob _ (posQ A n)
lemma xf (A : Game) (n : ℕ) : x A n false = 1-X A n := by
  unfold X; linarith [mass (stateX A n)]
lemma yf (A : Game) (n : ℕ) : y A n false = 1-Y A n := by
  unfold Y; linarith [mass (stateY A n)]
lemma mixTrue (p : Vec) : mix p true = AltRM.prob (p true) (p false) := by
  simp [mix,GlobalRM.read,Fintype.sum_bool,uni,AltRM.prob]
lemma zeroX (A : Game) : X A 0 = 1/2 := by
  change mix (fun _ : Bool => (0:ℝ)) true = _
  simp [mixTrue,AltRM.prob]
lemma zeroY (A : Game) : Y A 0 = 1/2 := by
  change mix (fun _ : Bool => (0:ℝ)) true = _
  simp [mixTrue,AltRM.prob]
lemma p_step (A : Game) (n : ℕ) : P A (n+1) = upd (P A n) (D A n) := by
  funext i
  change max 0 (P A n i + row A (x A n) (y A n) i) =
    max 0 (P A n i + ((if i then (1:ℝ) else 0) - X A n)*D A n)
  congr 2
  simp only [row,pay,dot,Fintype.sum_bool,xf,yf,D,interp,r,X,Y]
  cases i <;> simp <;> ring
lemma q_step (A : Game) (n : ℕ) : Q A (n+1) = upd (Q A n) (E A n) := by
  funext j
  change max 0 (Q A n j + col A (x A (n+1)) (y A n) j) =
    max 0 (Q A n j + ((if j then (1:ℝ) else 0) - Y A n)*E A n)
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
end Two
