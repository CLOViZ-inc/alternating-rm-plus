import TwoBlocks
noncomputable section
namespace Two
open Orbit GlobalRM Finset
variable {I : Type} [Fintype I]
def saddle (A : I → I → ℝ) (p q : I → ℝ) : Prop :=
  valid p ∧ valid q ∧ (∀ i, (∑ j, A i j*q j) ≤ pay A p q) ∧
    (∀ j, pay A p q ≤ ∑ i, p i*A i j)
def FullUnique (A : I → I → ℝ) : Prop :=
  ∃ p q, saddle A p q ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
    ∀ p' q', saddle A p' q' → p' = p ∧ q' = q
namespace Blocks
variable (B : Blocks I) [DecidableEq I]

lemma normalAction (a b : ℝ) (v : Vec) (h : v true+v false=1) (i : Bool) :
    action (normal a b) v i = (index i-a)*(v true-b) := by
  rw [action,Fintype.sum_bool,show v false = 1-v true by linarith]
  simp only [normal,index,if_true,Bool.false_eq_true,if_false]
  ring

lemma kernel {a b : ℝ} (ha : a < 1) (v : I → ℝ) (hv : valid v)
    (hn : ∀ i, action (B.matrix (normal a b)) v i = 0) :
    v = B.liftV (split b) := by
  let z := action (normal a b) (B.collect v)
  have e (i : I) : v i = B.liftV (B.collect v) i - B.copyV z i := by
    have t := hn i
    rw [B.applyMatrix] at t
    unfold copyV z; linarith only [t]
  have all (j : Bool) : z j = 0 := by
    have u : B.collect v j =
        B.collect (B.liftV (B.collect v)) j - B.collect (B.copyV z) j := by
      unfold collect
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      split
      · exact e i
      · ring
    rw [B.collectLift,B.collectCopy] at u
    exact (mul_eq_zero.mp (show (B.size j:ℝ)*z j=0 by linarith only [u])).resolve_left (B.cp _).ne'
  have sm : B.collect v true+B.collect v false=1 := by
    rw [← Fintype.sum_bool (f:=B.collect v),B.collectSum,hv.2]
  have t := all true
  rw [show z true = _ from normalAction _ _ _ sm true] at t
  have eq : B.collect v true = b := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_pos.mpr ha).ne')
  have cv : B.collect v = split b := by
    funext j;cases j
    · change B.collect v false = 1-b;linarith only [sm,eq]
    · exact eq
  funext i
  exact (e i).trans (by rw [copyV,all,sub_zero,cv])

lemma zeroLift (a b : ℝ) (i : I) :
    action (B.matrix (normal a b)) (B.liftV (split b)) i = 0 := by
  rw [applyMatrix,collectLift,add_sub_cancel_right,
      normalAction _ _ _ (by simp [split])]; simp [split]
lemma transposeNormal (a b : ℝ) (i j : I) :
    B.matrix (normal a b) i j = B.matrix (normal b a) j i := by
  rw [B.symm,show (fun x y => normal a b y x) = normal b a by
    funext x y;exact mul_comm _ _]

omit [DecidableEq I] in
lemma splitValid {b : ℝ} (hb : 0 < b ∧ b < 1) :
    valid (B.liftV (split b)) ∧ ∀ i, 0 < B.liftV (split b) i := by
  have pos (j : Bool) : 0 < split b j := by cases j; exact sub_pos.mpr hb.2; exact hb.1
  exact ⟨B.liftValid ⟨fun j => (pos j).le,by simp [Fintype.sum_bool,split]⟩,
    fun i => div_pos (pos _) (B.cp _)⟩

lemma nullSum (a b : ℝ) (v : I → ℝ) :
    (∑ i, B.liftV (split a) i*action (B.matrix (normal a b)) v i) = 0 := by
  change pay _ _ _ = _
  rw [Orbit.transpose]
  have col (j : I) : (∑ i, B.liftV (split a) i*B.matrix (normal a b) i j) = 0 := by
    rw [← B.zeroLift b a j]
    exact sum_congr rfl fun i _ => by rw [B.transposeNormal a b,mul_comm]
  simp [col]

lemma forced {a b : ℝ} (ha : 0 < a ∧ a < 1) (v : I → ℝ) (hv : valid v)
    (h : (∀ i, action (B.matrix (normal a b)) v i ≤ 0) ∨
      (∀ i, 0 ≤ action (B.matrix (normal a b)) v i)) : v = B.liftV (split b) := by
  have p := (B.splitValid ha).2
  have z := B.nullSum a b v
  apply B.kernel ha.2 v hv
  intro i
  rcases h with h|h
  · have l := (sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (p j).le (h j))).mp z
    exact (mul_eq_zero.mp (l i (mem_univ _))).resolve_left (p _).ne'
  · have l := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (p j).le (h j))).mp z
    exact (mul_eq_zero.mp (l i (mem_univ _))).resolve_left (p _).ne'

theorem unique {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    FullUnique (B.matrix (normal a b)) := by
  obtain ⟨va,pa⟩ := B.splitValid ha
  obtain ⟨vb,pb⟩ := B.splitValid hb
  let A := B.matrix (normal a b)
  have col (p : I → ℝ) (j : I) : (∑ i, p i*A i j) = action (B.matrix (normal b a)) p j :=
    sum_congr rfl fun i _ => by unfold A;rw [mul_comm,B.transposeNormal a b]
  refine ⟨_,_,⟨va,vb,?_,?_⟩,pa,pb,?_⟩
  · intro i
    exact (B.zeroLift a b i).le.trans (B.nullSum a b _).ge
  · intro j
    exact (B.nullSum a b _).le.trans ((col _ j).trans (B.zeroLift b a j)).ge
  intro p q e
  let c := pay A p q
  have h₁ : 0 ≤ c := (B.nullSum a b q).ge.trans
    (expect _ (action A q) va c e.2.2.1)
  have l (j : I) : c ≤ action (B.matrix (normal b a)) p j := (e.2.2.2 j).trans_eq (col p j)
  have h₂ : c ≤ 0 := by
    have u := expect _ (fun j => -action (B.matrix (normal b a)) p j) vb (-c)
      (fun j => neg_le_neg (l j))
    simp only [mul_neg,sum_neg_distrib,B.nullSum] at u;linarith
  exact ⟨B.forced hb p e.1 (.inr fun j => h₁.trans (l j)),
    B.forced ha q e.2.1 (.inl fun i => (e.2.2.1 i).trans h₂)⟩
end Blocks
end Two
#print axioms Two.Blocks.unique
