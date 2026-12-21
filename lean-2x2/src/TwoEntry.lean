import TwoReduce

noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology
def witness (m : ℕ) : Game := normal (1/2) (1/2 - 1/m)
def counter : Game := normal (1/4) (1/4)

lemma qWitness (m : ℕ) :
    ∃ A : Bool → Bool → ℚ, ∀ i j, (A i j : ℝ) = witness m i j := by
  refine ⟨fun i j => ((if i then (1:ℚ) else 0)-1/2)*((if j then (1:ℚ) else 0)-(1/2-1/m)),?_⟩
  intro i j
  cases i <;> cases j <;> simp [witness,normal,index]
lemma witnessParam (m : ℕ) (hm : 4 < m) :
    1/4 < (1:ℝ)/2-1/m ∧ (1:ℝ)/2-1/m < 1/2 := by
  have h : (4:ℝ) < m := by exact_mod_cast hm
  constructor <;> linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 4) h,
    one_div_pos.mpr (by linarith : (0:ℝ) < m)]
lemma witnessOpen (m : ℕ) (hm : 4 < m) : OpenPair (1/2) (1/2 - 1/m) := by
  obtain ⟨a,b⟩ := witnessParam m hm
  exact ⟨by norm_num,by norm_num,by linarith,by linarith,.inr b.ne⟩

lemma cHalf : c (1/2) < 3/8 := by
  unfold c AltRM.f
  have h := Real.sq_sqrt (show 0 ≤ (((1:ℝ)/2)^2 + (1-1/2)^2)^3 by norm_num)
  nlinarith only [h]
lemma cQuarter (b : ℝ) (h : 1/4 ≤ b) (h' : b ≤ 1/2) : c b ≤ 1/2 := by
  have l : AltRM.f b ≤ 5/8 := by
    unfold AltRM.f
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have f : 0 ≤ AltRM.f b := by unfold AltRM.f; positivity
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, (pow_le_pow_left₀ f l 3).trans (by norm_num)⟩

lemma first (b : ℝ) (h : b < 1/2) :
    record (normal (1/2) b) 1 = (((1/2-b)/2,0),(0,1/4)) := by
  rw [scalarOrbit]
  have e : record (normal (1/2) b) 0 = ((0,0),(0,0)) := rfl
  rw [e]
  have u : 0 < (1/2-b)/2 := by linarith
  have v : 0 < (1-1/2)*(1/2-b) := by linarith
  have w : -(1/2*(1/2-b)) ≤ 0 := by linarith
  have hh : AltRM.prob 0 0 = 1/2 := by norm_num [AltRM.prob]
  have row : AltRM.update 0 0 (1/2-b) = ((1/2-b)/2,0) := by
    unfold AltRM.update
    rw [hh,zero_add,zero_sub,max_eq_left w,max_eq_right v.le]
    congr 1;ring
  have mix1 : AltRM.prob ((1/2-b)/2) 0 = 1 := by
    unfold AltRM.prob
    rw [add_zero,if_neg u.ne',div_self u.ne']
  simp only [AltRM.step,hh,row,mix1]
  norm_num [AltRM.update,AltRM.prob,max_def]
lemma entry (b : ℝ) (h : 1/4 < b) (h' : b < 1/2) :
    N (normal (1/2) b) (1/2) b := by
  let A := normal (1/2) b
  have hp : P A 1 true = (1/2-b)/2 := congrArg (fun z => z.1.1) (first b h')
  have hq : P A 1 false = 0 := congrArg (fun z => z.1.2) (first b h')
  have hs : Q A 1 false = 1/4 := congrArg (fun z => z.2.2) (first b h')
  have ht : Q A 1 true = 0 := congrArg (fun z => z.2.1) (first b h')
  have ex : mix (P A 1) true = 1 := by
    rw [mixTrue,hp,hq]
    unfold AltRM.prob
    have hne : (1/2-b)/2 ≠ 0 := by linarith
    rw [add_zero,if_neg hne,div_self hne]
  have ey : Y A 1 = 0 := by norm_num [Y,y,mixTrue,AltRM.prob,hs,ht]
  have p2 : P A 2 false = b := by
    have g : D A 1 = Y A 1 - b := formulaD _ _ _
    rw [p_step,g,ey]
    simp [upd,hq,ex,max_eq_right (show 0 ≤ b by linarith)]
  have lr : b ≤ R A 2 := p2 ▸ comp_le (P A 2) false
  have ls : 1/4 ≤ S A 2 := by rw [← hs]; exact (comp_le _ _).trans (Sp A 1).1
  change N A _ _
  refine ⟨2, by linarith,by linarith,?_⟩
  have cc := mul_le_mul cHalf.le (cQuarter b h.le h'.le) (Real.sqrt_nonneg _) (by norm_num)
  nlinarith only [cc,h,lr,mul_le_mul_of_nonneg_left ls (show 0 ≤ R A 2 by linarith)]

lemma witnessN (m : ℕ) (hm : 4 < m) : N (witness m) (1/2) (1/2-1/m) :=
  entry _ (witnessParam m hm).1 (witnessParam m hm).2

lemma counterState : record counter 3 = ((0,1/3),(1/4,3/8)) := by
  unfold counter
  rw [scalarOrbit,scalarOrbit,scalarOrbit]
  exact AltRM.initial.2.2
theorem counterN : N counter (1/4) (1/4) := by
  have e : P counter 3 false = 1/3 := congrArg (fun z => z.1.2) counterState
  have f : Q counter 3 false = 3/8 := congrArg (fun z => z.2.2) counterState
  have hp : 1/3 ≤ R counter 3 := by rw [← e]; exact comp_le _ _
  have hq : 3/8 ≤ S counter 3 := by rw [← f]; exact comp_le _ _
  have h := cQuarter (1/4) le_rfl (by norm_num)
  refine ⟨3,by linarith,by linarith,?_⟩
  have g := mul_le_mul h h (show 0 ≤ c (1/4) from Real.sqrt_nonneg _) (by norm_num)
  nlinarith [mul_le_mul hp hq (by norm_num) (by linarith)]
end Two
#print axioms Two.qWitness
#print axioms Two.witnessN
#print axioms Two.counterN
