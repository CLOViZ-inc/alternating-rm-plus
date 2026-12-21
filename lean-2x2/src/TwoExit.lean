import TwoWeighted
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset Real
namespace Weighted
variable {m : ℕ} {a b d : ℝ}
def totalM (m : ℕ) (p : Vec) := p true+m*p false
def Attained (m : ℕ) (a b d : ℝ) : Prop :=
  Tendsto (Ym m a b) atTop (𝓝 b) ∧ ∃ C : ℝ, 0 < C ∧ Scaled (fun t => totalM m (Qm m a b t)) d C

lemma back (p : Vec) (h : 0 < totalM m p) :
    totalM m p*readM m p true = p true ∧ totalM m p*(1-readM m p true) = m*p false := by
  unfold totalM at *
  rw [readTop,if_neg h.ne',mul_div_cancel₀ _ h.ne',mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
  exact ⟨rfl,by ring⟩

lemma exitPrefix (hm : 0 < m) (hb : 0 < b) (h : b < 1/(1+m:ℝ)) (hd : 0 < d)
    (g : Attained m a b d) :
    ∃ z : ℝ, 0 < z ∧ Scaled (partialSum (fun t => Xm m a b (t+1)-a)) d z := by
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have q := (lt_div_iff₀ (by positivity : 0 < 1+(m:ℝ))).mp h
  have u : b < 1 := by nlinarith
  obtain ⟨hy,C,hc,hl⟩ := g
  have z : 0 < (1-b)/(m:ℝ)-b := sub_pos.mpr ((lt_div_iff₀ p).mpr (by linarith))
  let f := fun t => Qm m a b t false - Qm m a b t true
  have ht : ∀ᶠ t in atTop, 0 < totalM m (Qm m a b t) := by
    filter_upwards [(tendsto_order.1 hl).1 0 hc] with t he
    by_contra! e
    exact not_le.mpr he (div_nonpos_of_nonpos_of_nonneg e (by positivity))
  have lim : Scaled f d (C*((1-b)/m-b)) := by
    apply (hl.mul (((hy.const_sub 1).div_const (m:ℝ)).sub hy)).congr'
    filter_upwards [ht] with t h₁
    obtain ⟨e₁,e₂⟩ := back _ h₁
    unfold f Ym
    rw [div_mul_eq_mul_div,mul_sub,← mul_div_assoc,e₁,e₂,mul_div_cancel_left₀ _ p.ne']
  refine ⟨_,mul_pos hc z,fromDiff _ f hd lim ?_⟩
  have nxt := tendsto_add_atTop_nat 1
  filter_upwards [nxt.eventually ht,nxt.eventually ((tendsto_order.1 hy).1 _ hb),
    nxt.eventually ((tendsto_order.1 hy).2 _ u)] with t h₁ h₂ h₃
  have x₁ := (back _ h₁).1 ▸ mul_pos h₁ h₂
  have x₂ : 0 < (m:ℝ)*Qm m a b (t+1) false := (back _ h₁).2 ▸ mul_pos h₁ (sub_pos.mpr h₃)
  have x₃ := pos_of_mul_pos_right x₂ p.le
  have x₄ : 0 < Qm m a b (t+1) true := x₁
  rw [stepQ,plusM] at x₃ x₄
  unfold f
  rw [stepQ,plusM,plusM,max_eq_right (lt_max_iff.mp x₃ |>.resolve_left (lt_irrefl _)).le,
    max_eq_right (lt_max_iff.mp x₄ |>.resolve_left (lt_irrefl _)).le]
  simp only [index,if_true,Bool.false_eq_true,if_false]
  ring

lemma lowerShift (hm : 0 < m) (hb : 0 < b) (h : b < 1/(1+m:ℝ)) (hd : 0 < d)
    (g : Attained m a b d) :
    ∃ z : ℝ, 0 < z ∧ Scaled (partialSum (fun t => Xm m a b t-a)) d z := by
  obtain ⟨z,hz,e⟩ := exitPrefix hm hb h hd g
  let u := fun t => Xm m a b t-a
  have bd (t) : |u 0-u t| ≤ 1 := by
    have v (n) : 0 ≤ Xm m a b n ∧ Xm m a b n ≤ 1 := in01 (readValid m _ (pmPos m a b n))
    unfold u;rw [abs_le];constructor <;> linarith [v 0,v t]
  have l := boundedRatio (u:=fun t => u 0-u t) (B:=1) bd (powInfinity d hd)
  have he (t) : partialSum u t = partialSum (fun n => u (n+1)) t + (u 0-u t) := by
    induction t with
    | zero => simp [partialSum]
    | succ t ih =>
      unfold partialSum at *
      rw [sum_range_succ,sum_range_succ (fun n => u (n+1)),ih]
      ring
  refine ⟨z,hz,?_⟩
  have k := e.add l
  rw [add_zero] at k
  apply k.congr'
  filter_upwards with t
  change _ = partialSum u t/_
  rw [he,add_div]

theorem lowerMean (hm : 0 < m) (ha : 0 < a ∧ a < 1) (hb : 0 < b) (h : b < 1/(1+m:ℝ))
    (hd : 0 < d) (g : Attained m a b d) {e : ℝ} (he : 1-d < e) (l : Bool) :
    Tendsto (fun t : ℕ => (t:ℝ)^e*groupedGap (cluster m) (normal a b) (wt l) t) atTop atTop := by
  obtain ⟨z,hz,lim⟩ := lowerShift hm hb h hd g
  let u := fun t => Xm m a b t-a
  have v := (meanLimit u hd lim l).const_mul b
  have p := mul_pos hb (mul_pos (factorPos l d hd) hz)
  apply lower _ _ _ _ he (half_pos p)
  obtain ⟨hw,_,hp⟩ := admissible l
  filter_upwards [(tendsto_order.1 v).1 _ (half_lt_self p),hp] with n hn hn'
  apply hn.le.trans
  let x := gx (cluster m) (normal a b)
  let y := gy (cluster m) (normal a b)
  have hx := avgValid (wt l) n x hw hn'.1 (fun t => readValid m _ (pmPos m a b t))
  have hy := avgValid (wt l) n y hw hn'.1 (fun t => readValid m _ (qmPos m a b t))
  rw [groupedGap,bestGap a b _ _ hx hy,avgSub _ _ _ a hn'.1]
  change b*((n:ℝ)^(1-d)*Mean l u n) ≤ (n:ℝ)^(1-d)*phi a b (Mean l u n) _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold phi
  apply le_add_of_nonneg_of_le (sideNonneg _ _ ha)
  unfold side
  exact le_max_of_le_right (by linarith)
end Weighted
end Two
#print axioms Two.Weighted.lowerMean
