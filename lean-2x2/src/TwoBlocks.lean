import TwoRegion
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset
variable {I : Type} [Fintype I]
structure Blocks (I : Type) [Fintype I] where
  g : I → Bool
  size : Bool → ℕ
  pos : ∀ i, 0 < size i
  onto : Function.Surjective g
  count : ∀ f : Bool → ℝ, ∑ i, f (g i) = ∑ j, (size j:ℝ)*f j

namespace Blocks
variable (B : Blocks I)
def copyV (v : Vec) (i : I) := v (B.g i)
def liftV (v : Vec) (i : I) := v (B.g i)/(B.size (B.g i):ℝ)
def collect (v : I → ℝ) (j : Bool) := ∑ i, if B.g i = j then v i else 0
lemma cp (j : Bool) : 0 < (B.size j:ℝ) := by exact_mod_cast B.pos j

lemma sumFiber (v : I → ℝ) (f : Vec) :
    ∑ i, f (B.g i)*v i = ∑ j, f j * B.collect v j := by
  simp only [collect,mul_sum]
  rw [sum_comm (s:=univ (α:=Bool))]
  exact sum_congr rfl fun i _ => by cases e : B.g i <;> simp [e,Fintype.sum_bool]

lemma collectSum (v : I → ℝ) : ∑ j, B.collect v j = ∑ i, v i := by
  simpa using (B.sumFiber v (fun _ => 1)).symm
lemma collectCopy (v : Vec) (j : Bool) : B.collect (B.copyV v) j = B.size j * v j := by
  unfold collect copyV
  rw [B.count (fun b => if b = j then v b else 0)]
  cases j <;> simp [Fintype.sum_bool]
lemma collectLift (v : Vec) : B.collect (B.liftV v) = v := by
  funext j
  exact (B.collectCopy (fun b => v b/B.size b) j).trans (mul_div_cancel₀ _ (B.cp j).ne')
lemma liftValid {v : Vec} (hv : valid v) : valid (B.liftV v) := by
  exact ⟨fun _ => div_nonneg (hv.1 _) (B.cp _).le,
    by rw [← B.collectSum,B.collectLift,hv.2]⟩

variable [DecidableEq I]
def matrix (A : Game) (i j : I) : ℝ :=
  A (B.g i) (B.g j) + (if i = j then 1 else 0) -
    (if B.g i = B.g j then (1:ℝ)/B.size (B.g i) else 0)
def rational (A : Bool → Bool → ℚ) (i j : I) : ℚ :=
  A (B.g i) (B.g j) + (if i = j then 1 else 0) -
    (if B.g i = B.g j then (1:ℚ)/B.size (B.g i) else 0)
lemma ratCast (A : Bool → Bool → ℚ) :
    (fun i j => (B.rational A i j:ℝ)) = B.matrix (fun i j => (A i j:ℝ)) := by
  funext i j
  simp [rational,matrix,apply_ite Rat.cast]
lemma symm (A : Game) (i j : I) : B.matrix A i j = B.matrix (fun x y => A y x) j i := by
  unfold matrix
  by_cases e : B.g i = B.g j
  · simp [e,eq_comm (a:=i)]
  · simp [e,Ne.symm e,eq_comm (a:=i)]
def action {J : Type} [Fintype J] (A : J → J → ℝ) (v : J → ℝ) (i : J) := ∑ j, A i j*v j
lemma applyMatrix (A : Game) (v : I → ℝ) (i : I) :
    action (B.matrix A) v i = action A (B.collect v) (B.g i) + v i - B.liftV (B.collect v) i := by
  unfold action matrix liftV
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [B.sumFiber v (A (B.g i))]
  simp only [sum_ite_eq,mem_univ,if_true]
  congr 1
  simp only [collect,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : B.g i = B.g j
  · simp [h,mul_comm]
  · simp [h,Ne.symm h]
lemma rowLift (A : Game) (v : Vec) (i : I) :
    (∑ j, B.matrix A i j*B.liftV v j) = ∑ j, A (B.g i) j*v j := by
  change action _ _ _ = _
  rw [applyMatrix,collectLift,add_sub_cancel_right];rfl
lemma colLift (A : Game) (v : Vec) (j : I) :
    (∑ i, B.liftV v i*B.matrix A i j) = ∑ i, v i*A i (B.g j) := by
  rw [show (∑ i, B.liftV v i*B.matrix A i j) =
      ∑ i, B.matrix (fun x y => A y x) j i*B.liftV v i from
    sum_congr rfl fun i _ => by rw [B.symm A,mul_comm]]
  rw [rowLift]
  exact sum_congr rfl fun _ _ => mul_comm _ _
lemma payLift (A : Game) (v w : Vec) :
    pay (B.matrix A) (B.liftV v) (B.liftV w) = pay A v w := by
  simp only [pay,dot,rowLift]
  rw [show (∑ i, B.liftV v i * ∑ j, A (B.g i) j * w j) =
      ∑ i, (∑ j, A (B.g i) j * w j)*B.liftV v i from sum_congr rfl fun _ _ => mul_comm _ _]
  rw [B.sumFiber (B.liftV v) (fun b => ∑ j, A b j*w j),collectLift]
  exact sum_congr rfl fun _ _ => mul_comm _ _
end Blocks
end Two
