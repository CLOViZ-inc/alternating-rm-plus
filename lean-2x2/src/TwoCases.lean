import TwoBalance
noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology
def signOK (i : Bool) (w : ℝ) := if i then 0 ≤ w else w ≤ 0
lemma interpAbs (d : Vec) (B u : ℝ) (h : ∀ i, |d i| ≤ B) (hu : 0 ≤ u ∧ u ≤ 1) :
    |interp d u| ≤ B := by
  have h₁ := abs_le.mp (h true)
  have h₀ := abs_le.mp (h false)
  have hv := sub_nonneg.mpr hu.2
  unfold interp
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.1 hu.1,mul_le_mul_of_nonneg_left h₀.1 hv]
  · linarith only [mul_le_mul_of_nonneg_left h₁.2 hu.1,mul_le_mul_of_nonneg_left h₀.2 hv]
lemma interpSign (d : Vec) (h : ¬ d true*d false < 0) :
    ∃ i, ∀ u, 0 ≤ u ∧ u ≤ 1 → signOK i (interp d u) := by
  have cases' : (0 ≤ d true ∧ 0 ≤ d false) ∨ (d true ≤ 0 ∧ d false ≤ 0) := by
    rcases lt_trichotomy (d true) 0 with e|e|e
    · right
      exact ⟨e.le,le_of_not_gt fun f => h (mul_neg_of_neg_of_pos e f)⟩
    · rcases le_total 0 (d false) with f|f
      · exact .inl ⟨e.ge,f⟩
      · exact .inr ⟨e.le,f⟩
    · left
      exact ⟨e.le,le_of_not_gt fun f => h (mul_neg_of_pos_of_neg e f)⟩
  rcases cases' with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨true, fun u hu => add_nonneg (mul_nonneg hu.1 a) (mul_nonneg (sub_nonneg.mpr hu.2) b)⟩
  · exact ⟨false, fun u hu => add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.1 a)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) b)⟩
lemma faceStep (p : Vec) (i : Bool) (w B : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hz : p (!i) = 0) (hb : p i ≤ B) (hw : |w| ≤ B) (hi : signOK i w) :
    upd p w (!i) = 0 ∧ upd p w i ≤ B := by
  obtain ⟨h₁,h₂⟩ := in01 (prob p hp)
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  have hB := (abs_nonneg _).trans hw
  cases i
  · change w ≤ 0 at hi
    change p true = 0 at hz
    simp only [Bool.not_false,upd,if_true,Bool.false_eq_true,if_false,zero_sub]
    constructor
    · rw [hz,zero_add,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂) hi)]
    · apply max_le hB
      by_cases e : p false = 0
      · rw [e,zero_add]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂) hi]
      · have h : mix p true = 0 := by simp [mixTrue,AltRM.prob,hz,e]
        simpa [h] using hb
  · change 0 ≤ w at hi
    change p false = 0 at hz
    simp only [Bool.not_true,upd,if_true,Bool.false_eq_true,if_false,zero_sub]
    constructor
    · rw [hz,zero_add,max_eq_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₁) hi)]
    · apply max_le hB
      by_cases e : p true = 0
      · rw [e,zero_add]
        nlinarith [mul_nonneg h₁ hi]
      · have h : mix p true = 1 := by simp [mixTrue,AltRM.prob,hz,e]
        simpa [h] using hb
lemma face (p : ℕ → Vec) (d : Vec) (u : ℕ → ℝ) (B : ℝ)
    (hp : ∀ t i, 0 ≤ p t i) (hz : ∀ i, p 0 i = 0)
    (hs : ∀ t, p (t+1) = upd (p t) (interp d (u t)))
    (hd : ∀ i, |d i| ≤ B) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1)
    (h : ¬ d true*d false < 0) (n : ℕ) : len (p n) ≤ B := by
  obtain ⟨i,hi⟩ := interpSign d h
  have H : p n (!i) = 0 ∧ p n i ≤ B := by
    induction n with
    | zero => exact ⟨hz _, (hz i).le.trans ((abs_nonneg _).trans (hd i))⟩
    | succ n ih =>
      rw [hs n]
      exact faceStep _ i _ _ (hp n) ih.1 ih.2 (interpAbs d _ _ hd (hu n)) (hi _ (hu n))
  apply (len_le _ (hp n)).trans
  cases i <;> simp_all only [Bool.not_true,Bool.not_false,zero_add,add_zero]

def Interior (A : Game) : Prop :=
  r A true*r A false < 0 ∧ s A true*s A false < 0
def UniformEq (A : Game) : Prop :=
  interp (r A) (1/2) = 0 ∧ interp (s A) (1/2) = 0

lemma outside (A : Game) (h : ¬ Interior A) : Bounded A := by
  by_cases hr : r A true * r A false < 0
  · have hs : ¬ s A true * s A false < 0 := fun hs => h ⟨hr,hs⟩
    apply boundedS A (2*cap A)
    refine face (Q A) (s A) (fun t => X A (t+1)) _ (posQ A) (fun i => rfl)
      (q_step A) ?_ (fun t => in01 (stateX A (t+1))) hs
    intro i
    exact (abs_sub _ _).trans (by linarith [entryCap A i false,entryCap A i true])
  · apply boundedR A (2*cap A)
    refine face (P A) (r A) (Y A) _ (posP A) (fun i => rfl)
      (p_step A) ?_ (fun t => in01 (stateY A t)) hr
    intro j
    exact (abs_sub _ _).trans (by linarith [entryCap A true j,entryCap A false j])

lemma uniformOrbit (A : Game) (h : UniformEq A) (n : ℕ) : P A n = 0 ∧ Q A n = 0 := by
  have a : mix (0 : Vec) true = 1/2 := zeroX A
  have b : upd 0 0 = 0 := by funext i; simp [upd]
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p : P A (n+1) = 0 := by
      rw [p_step,D,Y,y,ih.1,ih.2,a,h.1,b]
    refine ⟨p,?_⟩
    rw [q_step,E,X,x,p,ih.2,a,h.2,b]

theorem easy (A : Game) (h : ¬ Interior A ∨ UniformEq A) : Fast A := by
  apply fastBounded
  rcases h with h|h
  · exact outside A h
  · exact boundedR A 0 fun n => by simp [R,(uniformOrbit A h n).1,len]

def c (u : ℝ) := Real.sqrt (AltRM.f u ^ 3)
def N (A : Game) (a b : ℝ) : Prop :=
  ∃ t, 0 < R A t ∧ 0 < S A t ∧ c a*c b < 3*R A t*S A t

theorem noN (A : Game) (a b : ℝ) (h : ¬ N A a b) : Fast A := by
  apply fastBounded
  by_contra hb
  obtain ⟨t,hr,hs,ht⟩ := (productEventually A hb (c a*c b/3)).exists
  exact h ⟨t,hr,hs,by linarith⟩
end Two
#print axioms Two.easy
#print axioms Two.noN
