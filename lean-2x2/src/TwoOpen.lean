import TwoProof
noncomputable section
namespace Two
open Orbit GlobalRM Filter Topology
set_option maxHeartbeats 1200000 in
lemma boxRow (a : ℝ) (l : 0.19 < a) (h : a < 0.505) : c a ≤ 0.72*(1-a) := by
  let t := (a-0.19)/0.315
  let u := (0.505-a)/0.315
  have ht : 0 < t := by unfold t; exact div_pos (by linarith) (by norm_num)
  have hu : 0 < u := by unfold u; exact div_pos (by linarith) (by norm_num)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, sub_nonneg.mp ?_⟩
  have iden : (0.72*(1-a))^2 - AltRM.f a ^3 =
    (1057618819/125000000000)*t^0*u^6 +
    (43460427453/125000000000)*t^1*u^5 +
    (106086112437/100000000000)*t^2*u^4 +
    (65867801291/50000000000)*t^3*u^3 +
    (305683279617/400000000000)*t^4*u^2 +
    (356579445093/2000000000000)*t^5*u^1 +
    (15867649999/8000000000000)*t^6*u^0 := by
    unfold t u AltRM.f;ring
  rw [iden]
  positivity

lemma boxCol (b : ℝ) (l : 0.245 < b) (h : b < 1/2) : c b ≤ 0.501 := by
  have f : AltRM.f b ≤ 0.63005 := by
    unfold AltRM.f
    nlinarith [mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr (show b ≤ 0.245+0.51 by linarith))]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,(pow_le_pow_left₀ (fpos b).le f 3).trans (by norm_num)⟩

lemma firstBox (a b : ℝ) (ha : a < 1) (h : b < 1/2) :
    record (normal a b) 1 = (((1/2-b)/2,0),(0,(1-a)/2)) := by
  rw [scalarOrbit]
  have e : record (normal a b) 0 = ((0,0),(0,0)) := rfl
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
  unfold AltRM.update
  rw [hh,zero_add,zero_sub,max_eq_left (by linarith),max_eq_right (by linarith)]
  congr 1;ring
lemma entryBox (a b : ℝ) (lo : 0.19 < a) (hi : a < 0.505) (h : 0.245 < b) (h' : b < 1/2) :
    N (normal a b) a b := by
  have ha : a < 1 := by linarith
  let A := normal a b
  have hp : P A 1 true = (1/2-b)/2 := congrArg (fun z => z.1.1) (firstBox a b ha h')
  have hq : P A 1 false = 0 := congrArg (fun z => z.1.2) (firstBox a b ha h')
  have hs : Q A 1 false = (1-a)/2 := congrArg (fun z => z.2.2) (firstBox a b ha h')
  have ht : Q A 1 true = 0 := congrArg (fun z => z.2.1) (firstBox a b ha h')
  have ex : mix (P A 1) true = 1 := by
    rw [mixTrue,hp,hq]
    unfold AltRM.prob
    have hne : (1/2-b)/2 ≠ 0 := by linarith
    rw [add_zero,if_neg hne,div_self hne]
  have ey : Y A 1 = 0 := by simp [Y,y,mixTrue,AltRM.prob,hs,ht,show (1-a)/2 ≠ 0 by linarith]
  have p2 : P A 2 false = b := by
    have g : D A 1 = Y A 1 - b := formulaD _ _ _
    rw [p_step,g,ey]
    simp [upd,hq,ex,max_eq_right (show 0 ≤ b by linarith)]
  have lr : b ≤ R A 2 := p2 ▸ comp_le (P A 2) false
  have ls : (1-a)/2 ≤ S A 2 := by rw [← hs]; exact (comp_le _ _).trans (Sp A 1).1
  change N A _ _
  refine ⟨2, by linarith,by linarith,?_⟩
  have cc := mul_le_mul (boxRow a lo hi) (boxCol b h (by linarith)) (cpos _).le (by linarith)
  nlinarith only [cc,mul_pos (sub_pos.mpr h) (sub_pos.mpr ha),
    mul_le_mul lr ls (by linarith) (by linarith),ha]

theorem openFamily (a b : ℝ) (lo : 0.19 < a) (hi : a < 0.505) (h : 0.245 < b) (h' : b < 1/2) :
    Rate a b (delta a b) :=
  result.1 _ _ ⟨by linarith,by linarith,by linarith,by linarith,.inr (by linarith)⟩
    (entryBox a b lo hi h h')
end Two
#print axioms Two.openFamily
