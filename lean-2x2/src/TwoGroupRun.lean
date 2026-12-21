import TwoSupport
noncomputable section
namespace Two
open Orbit GlobalRM Finset
def massRead (m : Bool → ℕ) (p : Vec) : Vec :=
  GlobalRM.read (fun j => m j*p j) (fun j => (m j:ℝ)/((m true:ℝ)+m false))

def groupedState (m : Bool → ℕ) (A : Game) : ℕ → Vec × Vec
  | 0 => (0,0)
  | t+1 =>
    let (p,q) := groupedState m A t
    let x := massRead m p
    let y := massRead m q
    let p' := fun i => max 0 (p i + row A x y i)
    (p',fun j => max 0 (q j + col A (massRead m p') y j))
def gx (m : Bool → ℕ) (A : Game) (n : ℕ) := massRead m (groupedState m A n).1
def gy (m : Bool → ℕ) (A : Game) (n : ℕ) := massRead m (groupedState m A n).2
def groupedGap (m : Bool → ℕ) (A : Game) (w : ℕ → ℝ) (n : ℕ) :=
  univ.sup' univ_nonempty (reward A (avg w n (gx m A)) (avg w n (gy m A)))

namespace Blocks
variable {I : Type} [Fintype I] (B : Blocks I)
lemma cardEq : (Fintype.card I:ℝ) = (B.size true:ℝ) + B.size false := by
  simpa [Fintype.sum_bool] using B.count (fun _ => 1)
lemma mixLift (p : Vec) : mix (B.copyV p) = B.liftV (massRead B.size p) := by
  funext i
  have t : ∑ j, B.copyV p j = ∑ j, B.size j*p j := B.count p
  have u := B.cp (B.g i)
  have v := B.cp true
  have z := B.cp false
  unfold massRead liftV mix GlobalRM.read uni
  rw [t,B.cardEq,copyV]
  split
  · field_simp
  · rw [div_right_comm, mul_div_cancel_left₀ _ u.ne']

variable [DecidableEq I] [Nonempty I]
omit [Nonempty I] in
lemma rowE (A : Game) (v w : Vec) (i : I) :
    row (B.matrix A) (B.liftV v) (B.liftV w) i = row A v w (B.g i) := by
  rw [row,row,rowLift,payLift]
omit [Nonempty I] in
lemma colE (A : Game) (v w : Vec) (i : I) :
    col (B.matrix A) (B.liftV v) (B.liftV w) i = col A v w (B.g i) := by
  rw [col,col,colLift,payLift]

omit [Nonempty I] in
theorem stateEq (A : Game) (t : ℕ) :
    Orbit.state (B.matrix A) t =
      (B.copyV (groupedState B.size A t).1,B.copyV (groupedState B.size A t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let p := (groupedState B.size A t).1
    let q := (groupedState B.size A t).2
    let X := massRead B.size p
    let Y := massRead B.size q
    let p' := fun i => max 0 (p i + row A X Y i)
    have e : (fun i => max 0 (B.copyV p i + row (B.matrix A) (mix (B.copyV p)) (mix (B.copyV q)) i)) =
        B.copyV p' := by funext i;rw [mixLift,mixLift,rowE];rfl
    rw [Orbit.state,ih]
    refine Prod.ext e ?_
    change (fun j => max 0 (B.copyV q j + col (B.matrix A) (mix _) (mix (B.copyV q)) j)) = _
    rw [e,mixLift,mixLift]
    funext j
    simp only [colE];rfl

omit [DecidableEq I] [Nonempty I] in
lemma avgLift (w : ℕ → ℝ) (n : ℕ) (u : ℕ → Vec) :
    avg w n (fun t => B.liftV (u t)) = B.liftV (avg w n u) := by
  funext i
  simp only [avg,liftV,← mul_assoc,div_eq_mul_inv,← sum_mul]
  ring

theorem gapEq (A : Game) (w : ℕ → ℝ) (n : ℕ) :
    gap (B.matrix A) w n = groupedGap B.size A w n := by
  have ex : x (B.matrix A) = fun t => B.liftV (gx B.size A t) := by
    funext t;unfold x P;rw [stateEq];exact B.mixLift _
  have ey : y (B.matrix A) = fun t => B.liftV (gy B.size A t) := by
    funext t;unfold y Q;rw [stateEq];exact B.mixLift _
  let v := avg w n (gx B.size A)
  let z := avg w n (gy B.size A)
  let f := reward (B.matrix A) (B.liftV v) (B.liftV z)
  have eq (i j : I) : f (i,j) = reward A v z (B.g i,B.g j) := by
    unfold f reward
    rw [rowLift,colLift]
  rw [gap,ex,ey,avgLift,avgLift]
  change univ.sup' univ_nonempty f = univ.sup' univ_nonempty (reward A v z)
  apply le_antisymm
  · obtain ⟨⟨i,j⟩,_,e⟩ := exists_mem_eq_sup' univ_nonempty f
    rw [e,eq]
    exact le_sup' (f:=reward A v z) (mem_univ _)
  · obtain ⟨⟨i,j⟩,_,e⟩ := exists_mem_eq_sup' univ_nonempty (reward A v z)
    obtain ⟨p,rfl⟩ := B.onto i
    obtain ⟨q,rfl⟩ := B.onto j
    rw [e,← eq]
    exact le_sup' (f:=f) (mem_univ _)
end Blocks
end Two
#print axioms Two.Blocks.gapEq
