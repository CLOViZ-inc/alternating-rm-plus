import TwoLimit
noncomputable section
namespace Two
open Filter Topology Finset GlobalRM Orbit

def Scaled (z : ℕ → ℝ) (d a : ℝ) :=
  Tendsto (fun n : ℕ => z n / (n:ℝ)^d) atTop (𝓝 a)
def Mean (l : Bool) (u : ℕ → ℝ) (n : ℕ) :=
  (∑ t ∈ range n, wt l t*u t) / weight (wt l) n
def factor (l : Bool) (d : ℝ) := if l then 2*d/(1+d) else 1
lemma factorPos (l : Bool) (d : ℝ) (hd : 0 < d) : 0 < factor l d := by
  unfold factor; split <;> positivity
lemma addConst {z : ℕ → ℝ} {d a : ℝ} (hd : 0 < d) (hz : Scaled z d a)
    (w : ℕ → ℝ) (b : ℝ) (hw : ∀ᶠ n in atTop, w n = z n + b) : Scaled w d a := by
  unfold Scaled at *
  have hb := (powInfinity _ hd).inv_tendsto_atTop.const_mul b
  have h := hz.add hb
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hw] with n hn
  rw [hn,add_div,div_eq_mul_inv b]; rfl

lemma fromDiff (u z : ℕ → ℝ) {d a : ℝ} (hd : 0 < d) (hz : Scaled z d a)
    (he : ∀ᶠ t in atTop, z (t+1)-z t = u t) :
    Scaled (partialSum u) d a := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  apply addConst hd hz _ (partialSum u k-z k)
  apply eventually_atTop.2
  refine ⟨k,fun t ht => ?_⟩
  induction t,ht using Nat.le_induction with
  | base => ring
  | succ t ht ih =>
    have h : partialSum u (t+1) = partialSum u t + u t := sum_range_succ _ _
    linarith only [h,hk t ht,ih]

lemma shiftPrefix (u : ℕ → ℝ) (d a : ℝ) (hd : 0 < d)
    (h : Scaled (partialSum (fun t => u (t+1))) d a)
    (b : ℝ) (hb : Tendsto u atTop (𝓝 b)) : Scaled (partialSum u) d a := by
  have he : ∀ t, partialSum u t = partialSum (fun n => u (n+1)) t + (u 0-u t) := by
    intro t
    induction t with
    | zero => simp [partialSum]
    | succ t ih =>
      unfold partialSum at *
      rw [sum_range_succ,sum_range_succ (fun n => u (n+1)),ih]
      ring
  unfold Scaled at *
  have hx := h.add (((tendsto_const_nhds (x:=u 0)).sub hb).mul (powInfinity _ hd).inv_tendsto_atTop)
  rw [mul_zero,add_zero] at hx
  apply hx.congr'
  exact Eventually.of_forall fun t => by dsimp only [Pi.inv_apply]; rw [he t,add_div,div_eq_mul_inv (u 0-u t)]

lemma weightedSum (u : ℕ → ℝ) {d a : ℝ} (hd : 0 < d) (h : Scaled (partialSum u) d a) :
    Scaled (fun n => ∑ i ∈ range n, wt true i*u i) (d+1) (a-a/(d+1)) := by
  unfold Scaled at *
  apply (h.sub (sumAsymptotic _ hd h)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have x : 0 < (n:ℝ) := by exact_mod_cast hn
  have k : ∀ t, partialSum u (t+1)-partialSum u t = u t :=
    fun t => by simp [partialSum,sum_range_succ]
  have ab := AltRM.abel (partialSum u) n
  simp_rw [k] at ab
  simp only [wt,if_true,ab]
  rw [sub_div, Real.rpow_add x,Real.rpow_one, mul_comm ((n:ℝ)^d)]
  exact congrArg (fun e => e - partialSum (partialSum u) n / ((n:ℝ)*(n:ℝ)^d))
    (mul_div_mul_left (partialSum u n) ((n:ℝ)^d) x.ne').symm

lemma wLinear (n : ℕ) : 2*weight (wt true) n = (n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    unfold weight at *
    rw [sum_range_succ,Nat.cast_succ]
    simp only [wt,if_true] at *
    linarith

theorem meanLimit (u : ℕ → ℝ) {d a : ℝ} (hd : 0 < d) (h : Scaled (partialSum u) d a)
    (l : Bool) : Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*Mean l u n)
      atTop (𝓝 (factor l d*a)) := by
  cases l
  · simp only [factor,Bool.false_eq_true,if_false,one_mul]
    unfold Scaled at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have x : 0 < (n:ℝ) := by exact_mod_cast hn
    simp [Mean,wt,weight,partialSum,Real.rpow_sub x,Real.rpow_one]
    field_simp; ring
  · have hw := weightedSum u hd h
    have hn := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1).inv₀
      (show (1:ℝ)+0 ≠ 0 by norm_num)
    unfold Scaled at hw
    have hlim := (hw.mul hn).const_mul 2
    have hval : 2*((a-a/(d+1))*(1+(0:ℝ))⁻¹) = factor true d * a := by
      simp only [factor,if_true,add_zero,inv_one,mul_one,add_comm 1 d]
      have p : d+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hval] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
    have x : 0 < (n:ℝ) := by exact_mod_cast hpos
    have ew : weight (wt true) n = (n:ℝ)*((n:ℝ)+1)/2 := by linarith [wLinear n]
    have hx := Real.rpow_pos_of_pos x d
    change 2*((∑ i ∈ range n, wt true i*u i)/(n:ℝ)^(d+1) * (1+(n:ℝ)⁻¹)⁻¹) = _
    rw [Mean,ew,Real.rpow_add x,Real.rpow_sub x,Real.rpow_one,
      show (1+(n:ℝ)⁻¹) = ((n:ℝ)+1)/n by rw [add_div,div_self x.ne',one_div]]
    field_simp
    ring
end Two
#print axioms Two.meanLimit
