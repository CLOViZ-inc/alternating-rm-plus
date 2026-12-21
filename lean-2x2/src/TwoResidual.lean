import TwoPolynomial
noncomputable section
namespace Two
open Real Filter Topology GlobalRM Orbit

/-! Leading log increments. The main terms below are defined without
dividing by any single oscillating coordinate. -/
def aa (a b : ℝ) (n : ℕ) := amp a * p a b n ^ 2
def bb (a b : ℝ) (n : ℕ) := amp b * q a b n ^ 2
def cc (a b : ℝ) (n : ℕ) := mu a * mu b * k a b n
def leadJ (a b : ℝ) (t : ℕ) :=
  let x := u a b t
  let y := v a b t
  k a b t ^ 2 / radius2 a b t *
    (-(aa a b t + bb a b t)*x^2*y^2 + 3*cc a b t*x*y*radius2 a b t)
def leadR (a b : ℝ) (t : ℕ) := k a b t ^ 2 * aa a b t * v a b t ^ 2 / 4
def leadS (a b : ℝ) (t : ℕ) := k a b t ^ 2 * bb a b t * u a b t ^ 2 / 4

def rot (A B C x y : ℝ) :=
  let r := x^2+y^2
  let dx := A*y^3/4 - 3*B*x^2*y/4 + 3*C*x*r + 3*C*x^3
  let dy := 3*A*x*y^2/4 - B*x^3/4 + 3*C*x^2*y
  y*dx-x*dy
def leadAngle (a b : ℝ) (t : ℕ) :=
  k a b t ^ 2 / radius2 a b t *
    rot (aa a b t) (bb a b t) (cc a b t) (u a b t) (v a b t)

lemma leadWeight (i k p v : ℝ) :
    alpha i*(k^2*p^2/(2*AltRM.f i^2)*v^2) = k^2*(amp i*p^2)*v^2/4 := by
  have hi := fpos i
  rw [← amp_eq]
  field_simp
  ring

lemma angularCancel (A B C x y K d : ℝ) (he : d = x^2 + y^2) (hd : 0 < d) :
    K^2/d*(-(A+B)*x^2*y^2 + 3*C*x*y*d) + K^2*A*y^2/4 + K^2*B*x^2/4 =
      K^2/d*rot A B C x y := by
  have hh : rot A B C x y = -(A+B)*x^2*y^2 + (A*y^2+B*x^2)*d/4 + 3*C*x*y*d := by
    rw [he]; exact AltRM.angular A B C x y
  rw [hh]
  field_simp
  ring

lemma cancel (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    leadJ a b t + leadR a b t + leadS a b t = leadAngle a b t :=
  angularCancel _ _ _ _ _ _ _ rfl hr

def errJ (a b : ℝ) (t : ℕ) := logStep (J a b) t - leadJ a b t
def errR (a b : ℝ) (t : ℕ) := alpha a * logStep (R (normal a b)) t - leadR a b t
def errS (a b : ℝ) (t : ℕ) := alpha b * logStep (S (normal a b)) t - leadS a b t
def errAngle (a b : ℝ) (t : ℕ) := inc (angle a b) t - leadAngle a b t
lemma splitError (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    inc (Z a b) t = errJ a b t + errR a b t + errS a b t - errAngle a b t := by
  unfold errJ errR errS errAngle logStep inc Z
  linarith only [cancel a b t hr]

def scaleError (a b : ℝ) (t : ℕ) :=
  small (L a b) t * logStep (L a b) t
def remainder (a b : ℝ) (t : ℕ) :=
  |errJ a b t| + |errR a b t| + |errS a b t| + |errAngle a b t|
lemma totalError (a b : ℝ) (t : ℕ) (hr : 0 < radius2 a b t) :
    |inc (Z a b) t| ≤ remainder a b t := by
  rw [splitError _ _ _ hr]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  apply (abs_add_le _ _).trans
  exact add_le_add (abs_add_le _ _) le_rfl

/-- Placeholders are ordinary hypotheses, not declarations of new constants
in the logic. These are the three outstanding estimates on the actual orbit. -/
structure Checks (a b C : ℝ) : Prop where
  pos : 0 ≤ C
  bound : ∀ᶠ n in atTop, |corr a b n| ≤ C
  errors : ∀ᶠ n in atTop, remainder a b n ≤ C * scaleError a b n
  converges : Tendsto (L a b) atTop atTop → ∃ q, Tendsto (corr a b) atTop (𝓝 q)

theorem estimateFromChecks {a b C : ℝ} (h : OpenPair a b) (hn : N (normal a b) a b)
    (g : Checks a b C) : Estimate (L a b) (power a b) (corr a b) C := by
  refine ⟨g.pos,g.bound,?_,g.converges⟩
  obtain ⟨M,_,he⟩ := coords h hn
  filter_upwards [he,g.errors] with t ht err
  have hs := (totalError _ _ _ ht.2.2.2).trans err
  simp only [corr,sub_sub_cancel]
  rw [mul_assoc]
  exact hs

def Remaining : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b → ∃ C, Checks a b C
theorem finish (hr : Remaining) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw := by
  apply fromDrift
  intro a b h hn
  obtain ⟨C,r⟩ := hr _ _ h hn
  exact driftOfEstimate h (estimateFromChecks h hn r)
theorem fixedRemaining (he : ∃ C, Checks (1/4) (1/4) C) :
    QuarterLaw ∧ ∀ l : Bool, Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop := by
  have op : OpenPair (1/4) (1/4) := by norm_num [OpenPair]
  obtain ⟨C,h⟩ := he
  have hf := driftOfEstimate op (estimateFromChecks op counterN h)
  rw [show power (1/4) (1/4) = 4 by norm_num [power]] at hf
  have fixed := counterFromDrift hf
  exact ⟨fixed,noInverse fixed⟩
end Two
#print axioms Two.finish
#print axioms Two.fixedRemaining
