import TwoScale
noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology

def OpenPair (a b : ℝ) := 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ (a ≠ 1/2 ∨ b ≠ 1/2)
def cross (A : Game) := r A true-r A false
def swap (A : Game) : Game := fun i => A (!i)
lemma opposite {x y : ℝ} (h : x*y < 0) (e : 0 < x-y) : 0 < x ∧ y < 0 := by
  constructor
  · by_contra! h'
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h' (by linarith))) h
  · by_contra! h'
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0 ≤ x) h')) h

lemma oriented (A : Game) (hi : Interior A) (hu : ¬ UniformEq A) (hk : 0 < cross A) :
    ∃ a b d : ℝ, OpenPair a b ∧ Scale A (normal a b) false (cross A) d := by
  have e : cross A = s A false - s A true := by unfold cross s r; ring
  obtain ⟨rt,rf⟩ := opposite hi.1 hk
  obtain ⟨sf,st⟩ := opposite (show s A false*s A true < 0 by rw [mul_comm]; exact hi.2)
    (show 0 < s A false-s A true by rwa [← e])
  let a := s A false/cross A
  let b := -r A false/cross A
  have ha : cross A*a = s A false := mul_div_cancel₀ _ hk.ne'
  have hb : cross A*b = -r A false := mul_div_cancel₀ _ hk.ne'
  refine ⟨a,b,A false false-cross A*a*b,⟨div_pos sf hk,?_,div_pos (neg_pos.mpr rf) hk,?_,?_⟩,?_⟩
  · exact (div_lt_iff₀ hk).mpr (by linarith)
  · exact (div_lt_iff₀ hk).mpr (by unfold cross; linarith)
  · by_contra! h
    apply hu
    rw [h.1] at ha
    rw [h.2] at hb
    constructor <;> unfold interp <;> unfold cross at ha hb e <;> linarith
  · intro i j
    unfold cross at ha hb
    simp only [r,s] at ha hb
    cases i <;> cases j <;> simp only [normal,flip,index,cross,r,Bool.false_eq_true,if_false,if_true] <;>
      linarith only [ha,hb]

theorem normalize (A : Game) (hi : Interior A) (hu : ¬ UniformEq A) :
    ∃ a b k d e, OpenPair a b ∧ 0 < k ∧ Scale A (normal a b) e k d := by
  rcases lt_trichotomy (cross A) 0 with hk|hk|hk
  · have h1 : Interior (swap A) := by
      have u := hi.1
      have v := hi.2
      unfold r at u
      unfold s at v
      constructor <;> simp [r,s,swap] <;> linarith
    have h2 : ¬ UniformEq (swap A) := by
      rintro ⟨u,v⟩
      apply hu
      simp [interp,r,s,swap] at u v
      constructor <;> simp [interp,r,s] <;> linarith
    have h3 : 0 < cross (swap A) := by
      simp [cross,r,swap] at hk ⊢
      linarith
    obtain ⟨a,b,d,hp,h⟩ := oriented _ h1 h2 h3
    refine ⟨a,b,_,d,true,hp,h3,fun i j => ?_⟩
    simpa [flip,swap] using h (!i) j
  · have e := hi.1
    rw [show r A true = r A false from sub_eq_zero.mp hk] at e
    exact False.elim ((not_lt_of_ge (mul_self_nonneg _)) e)
  · obtain ⟨a,b,d,hp,h⟩ := oriented _ hi hu hk
    exact ⟨a,b,_,d,false,hp,hk,h⟩

/-- The outstanding upper-bound problem, restricted to normalized unbounded orbits. -/
def GrowingUpper : Prop := ∀ a b : ℝ, OpenPair a b →
  Tendsto (R (normal a b)) atTop atTop → Tendsto (S (normal a b)) atTop atTop →
  N (normal a b) a b → EndPoint (normal a b)
theorem reduceUpper (h : GrowingUpper) (A : Game) : EndPoint A := by
  by_cases hi : Interior A
  · by_cases hu : UniformEq A
    · exact fastEnd A (easy A (.inr hu))
    obtain ⟨a,b,k,d,e,hp,hk,he⟩ := normalize A hi hu
    apply transferEndpoint he hk
    by_cases hb : Bounded (normal a b)
    · exact fastEnd _ (fastBounded _ hb)
    obtain ⟨hr,hs⟩ := divergent _ hb
    by_cases hn : N (normal a b) a b
    · exact h a b hp hr hs hn
    · exact fastEnd _ (noN _ a b hn)
  · exact fastEnd A (easy A (.inl hi))

/-- Exact characterization of the universal endpoint. -/
theorem upperIff : (∀ A, EndPoint A) ↔ GrowingUpper :=
  ⟨fun h _ _ _ _ _ _ => h _,reduceUpper⟩

lemma formulaD (a b : ℝ) (t : ℕ) :
    D (normal a b) t = Y (normal a b) t - b := by
  simp only [D,interp,r,normal,index,if_true,Bool.false_eq_true,if_false]
  ring
lemma formulaE (a b : ℝ) (t : ℕ) :
    E (normal a b) t = a - X (normal a b) (t+1) := by
  simp only [E,interp,s,normal,index,if_true,Bool.false_eq_true,if_false]
  ring
def pair (p : Vec) := (p true,p false)
def record (A : Game) (t : ℕ) := (pair (P A t),pair (Q A t))
lemma updated (p : Vec) (w : ℝ) : pair (upd p w) = AltRM.update (p true) (p false) w := by
  simp [pair,upd,AltRM.update,mixTrue,sub_eq_add_neg]

theorem scalarOrbit (a b : ℝ) (t : ℕ) :
    record (normal a b) (t+1) = AltRM.step (record (normal a b) t) a b := by
  let A := normal a b
  have h : pair (P A (t+1)) =
      AltRM.update (P A t true) (P A t false) (AltRM.prob (Q A t true) (Q A t false) - b) := by
    rw [p_step,updated,formulaD,Y,y,mixTrue]
  change (pair (P A (t+1)),pair (Q A (t+1))) = _
  rw [q_step,updated,formulaE,X,x,mixTrue]
  change (pair (P A (t+1)),AltRM.update (Q A t true) (Q A t false)
    (a-AltRM.prob (pair (P A (t+1))).1 (pair (P A (t+1))).2)) = _
  rw [h]
  rfl

end Two
#print axioms Two.upperIff
#print axioms Two.scalarOrbit
