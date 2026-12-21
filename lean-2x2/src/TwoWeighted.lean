import TwoDimension
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset Real
namespace Weighted
def readM (m : ℕ) (p : Vec) := massRead (cluster m) p
def plusM (m : ℕ) (p : Vec) (d : ℝ) : Vec := fun i =>
  max 0 (p i + (index i-readM m p true)*d)
def Pm (m : ℕ) (a b : ℝ) (t : ℕ) := (groupedState (cluster m) (normal a b) t).1
def Qm (m : ℕ) (a b : ℝ) (t : ℕ) := (groupedState (cluster m) (normal a b) t).2
def Xm (m : ℕ) (a b : ℝ) (t : ℕ) := readM m (Pm m a b t) true
def Ym (m : ℕ) (a b : ℝ) (t : ℕ) := readM m (Qm m a b t) true
def normM (m : ℕ) (p : Vec) := √(p true^2+m*p false^2)
def cm (m : ℕ) (x : ℝ) := (m:ℝ)*√(grouped m x ^ 3)
def entryM (m : ℕ) (a b : ℝ) : Prop :=
  ∃ n, 0 < normM m (Pm m a b n) ∧ 0 < normM m (Qm m a b n) ∧
    cm m a*cm m b < 3*normM m (Pm m a b n)*normM m (Qm m a b n)

variable {m : ℕ} {a b : ℝ}
lemma pmPos (m : ℕ) (a b : ℝ) (t : ℕ) (i : Bool) : 0 ≤ Pm m a b t i := by
  cases t
  · exact le_refl _
  · exact le_max_left _ _
lemma qmPos (m : ℕ) (a b : ℝ) (t : ℕ) (i : Bool) : 0 ≤ Qm m a b t i := by
  cases t
  · exact le_refl _
  · exact le_max_left _ _

lemma readValid (m : ℕ) (p : Vec) (hp : ∀ i, 0 ≤ p i) : valid (readM m p) := by
  simp only [readM,massRead,GlobalRM.read,cluster,if_true,Bool.false_eq_true,if_false,Nat.cast_one,
    Fintype.sum_bool,one_mul,valid]
  split
  · constructor
    · intro i;split <;> positivity
    · rw [← add_div,div_self (by positivity)]
  · constructor
    · intro i;have t := hp i; have h := hp true;have f := hp false;split <;> positivity
    · rw [← add_div,div_self (by assumption)]
lemma readTop (m : ℕ) (p : Vec) :
    readM m p true = if p true + m*p false = 0 then 1/(1+m:ℝ) else p true/(p true+m*p false) := by
  simp [readM,massRead,GlobalRM.read,Fintype.sum_bool,cluster]
lemma rowPair {x y : Vec} (hx : valid x) (hy : valid y) (i : Bool) :
    row (normal a b) x y i = (index i-x true)*(y true-b) := by
  have u : x false = 1-x true := by linarith [mass hx]
  have v : y false = 1-y true := by linarith [mass hy]
  simp only [row,pay,dot,Fintype.sum_bool,u,v,normal,index,Bool.false_eq_true,if_true,if_false]
  ring
lemma colPair {x y : Vec} (hx : valid x) (hy : valid y) (j : Bool) :
    col (normal a b) x y j = (index j-y true)*(a-x true) := by
  have u : x false = 1-x true := by linarith [mass hx]
  have v : y false = 1-y true := by linarith [mass hy]
  simp only [col,pay,dot,Fintype.sum_bool,u,v,normal,index,Bool.false_eq_true,if_true,if_false]
  ring
lemma stepP (m : ℕ) (a b : ℝ) (t : ℕ) :
    Pm m a b (t+1) = plusM m (Pm m a b t) (Ym m a b t-b) := by
  funext i
  change max 0 (Pm m a b t i + row (normal a b) (readM m (Pm m a b t)) (readM m (Qm m a b t)) i) = _
  rw [rowPair (readValid _ _ (pmPos _ _ _ _)) (readValid _ _ (qmPos _ _ _ _))];rfl
lemma stepQ (m : ℕ) (a b : ℝ) (t : ℕ) :
    Qm m a b (t+1) = plusM m (Qm m a b t) (a-Xm m a b (t+1)) := by
  funext j
  change max 0 (Qm m a b t j + col (normal a b) (readM m (Pm m a b (t+1))) (readM m (Qm m a b t)) j) = _
  rw [colPair (readValid _ _ (pmPos _ _ _ _)) (readValid _ _ (qmPos _ _ _ _))];rfl

lemma firstTwo (hm : 0 < m) (ha : a = 1/(1+m:ℝ)) (hb : 0 < b) (ht : b < a) :
    Pm m a b 2 false = b ∧ Qm m a b 2 false = a*(1-a) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have l : 0 < a := hb.trans ht
  have u : a < 1 := by rw [ha];exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have x : readM m (Pm m a b 0) true = a := by
    change readM m (fun _ => 0) true = _
    simp [readTop,ha]
  have y : readM m (Qm m a b 0) true = a := x
  have p₁ : Pm m a b 1 true = (1-a)*(a-b) := by
    rw [stepP,plusM,index,Ym,x,y]
    change max (0:ℝ) (0+(1-a)*(a-b)) = _
    rw [zero_add,max_eq_right (mul_pos (sub_pos.mpr u) (sub_pos.mpr ht)).le]
  have p₂ : Pm m a b 1 false = 0 := by
    rw [stepP,plusM,index,Ym,x,y]
    change max 0 (0+(0-a)*(a-b)) = 0
    rw [zero_add,max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  have X : Xm m a b 1 = 1 := by
    have z := mul_pos (sub_pos.mpr u) (sub_pos.mpr ht)
    simp [Xm,readTop,p₁,p₂,z.ne']
  have q₁ : Qm m a b 1 true = 0 := by
    rw [stepQ,plusM,index,X,y]
    change max 0 (0+(1-a)*(a-1)) = 0
    rw [zero_add,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]
  have q₂ : Qm m a b 1 false = a*(1-a) := by
    rw [stepQ,plusM,index,X,y]
    change max 0 (0+(0-a)*(a-1)) = _
    rw [show 0+(0-a)*(a-1) = a*(1-a) by ring,max_eq_right (mul_pos l (sub_pos.mpr u)).le]
  have Y : readM m (Qm m a b 1) true = 0 := by
    have z := mul_pos h (mul_pos l (sub_pos.mpr u))
    rw [readTop,q₁,q₂,zero_add,if_neg z.ne',zero_div]
  constructor
  · rw [stepP,plusM,p₂,index,Ym,Y]
    change max 0 (0+(0-Xm m a b 1)*(0-b)) = _
    rw [X];ring_nf;exact max_eq_right hb.le
  · rw [stepQ,plusM,q₂,index,Y]
    simp [max_eq_right (mul_pos l (sub_pos.mpr u)).le]

lemma groupF {m a : ℝ} (hm : 0 < m) (ha : a = 1/(1+m)) (b : ℝ) :
    grouped m b = a+(1+m)/m*(b-a)^2 := by
  rw [ha,grouped];field_simp;ring

lemma groupCap {m a b : ℝ} (hm : 1 ≤ m) (ha : a = 1/(1+m))
    (hb : 3/4*a ≤ b) (ht : b < a) :
    √(grouped m a ^ 3)*√(grouped m b ^ 3) ≤ 2*a^3 := by
  have h : 0 < m := by linarith
  have hp : 0 < a := by rw [ha];positivity
  have e : (1+m)*a = 1 := by rw [ha]; field_simp
  have u : grouped m b ≤ (17/16)*a := by
    rw [groupF h ha]
    have v : (b-a)^2 ≤ a^2/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (show b ≤ 5/4*a by linarith))]
    have q : (1+m)/m ≤ 1+m := div_le_self (by positivity) hm
    nlinarith only [mul_le_mul q v (sq_nonneg _) (by positivity),congrArg (fun x => x*a) e]
  have r : grouped m a = a := by rw [groupF h ha];simp
  have z : 0 ≤ grouped m b := by unfold grouped;positivity
  rw [r]
  have q : (√(a^3)*√(grouped m b ^ 3))^2 ≤ (2*a^3)^2 := by
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z u 3) (pow_nonneg hp.le 3)).trans
    nlinarith only [show 0 ≤ a^6 by positivity]
  exact le_of_sq_le_sq q (by positivity)

lemma lengthBound {p : Vec} (_hp : 0 < p false) :
    √(m:ℝ)*p false ≤ normM m p := by
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem entry (hm : 0 < m) (ha : a = 1/(1+m:ℝ)) (hb : 3/4*a ≤ b) (ht : b < a) :
    entryM m a b := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < a := by rw [ha];positivity
  have he : 1-a = m*a := by rw [ha];field_simp
  have hb' : 0 < b := by linarith
  obtain ⟨pr,qr⟩ := firstTwo hm ha hb' ht
  rw [he] at qr
  have rp : 0 < Pm m a b 2 false := pr.symm ▸ hb'
  have sp : 0 < Qm m a b 2 false := by rw [qr];positivity
  have r := lengthBound (m:=m) rp
  have s := lengthBound (m:=m) sp
  rw [pr] at r;rw [qr] at s
  have r' := lt_of_lt_of_le (by positivity) r
  have s' := lt_of_lt_of_le (by positivity) s
  refine ⟨2,r',s',?_⟩
  have u := groupCap (by exact_mod_cast hm : 1 ≤ (m:ℝ)) ha hb ht
  have v := mul_le_mul r s (by positivity) r'.le
  rw [mul_mul_mul_comm (√(m:ℝ)) b,← sq,sq_sqrt (by positivity)] at v
  unfold cm
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (m:ℝ)),v,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (m:ℝ)^2*a^2 by positivity),
    show 0 < (m:ℝ)^2*a^3 by positivity]
end Weighted
end Two
#print axioms Two.Weighted.entry
