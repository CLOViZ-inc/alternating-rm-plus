import TwoMotion
noncomputable section
namespace Two
open Real Filter Topology Finset GlobalRM Orbit

def policy (l : Bool) (k : ℝ) (n : ℕ) : ℝ := if l then max ((n:ℝ)+1-k) 0 else 1
def sample {α : Type} (s : Bool) (u : ℕ → α) (n : ℕ) := u (if s then n+1 else n)
def recordedGap (A : Game) (l sx sy : Bool) (k : ℝ) (n : ℕ) :=
  univ.sup' univ_nonempty (reward A (avg (policy l k) n (sample sx (x A)))
    (avg (policy l k) n (sample sy (y A))))

lemma shiftedSum {u : SeqR} {d a b : ℝ} (hd : 0 < d) (h : Scaled (partialSum u) d a)
    (hu : Tendsto u atTop (𝓝 b)) (s : Bool) : Scaled (partialSum (sample s u)) d a := by
  cases s
  · exact h
  have he : ∀ t, partialSum (sample true u) t = partialSum u t + (u t-u 0) := by
    intro t
    induction t with
    | zero => simp [partialSum]
    | succ t ih =>
      unfold partialSum at *
      rw [sum_range_succ,sum_range_succ u,ih]
      simp only [sample,if_true];ring
  unfold Scaled at *
  have l := h.add ((hu.sub_const (u 0)).mul (powInfinity _ hd).inv_tendsto_atTop)
  rw [mul_zero,add_zero] at l
  apply l.congr'
  filter_upwards with n
  rw [he n,add_div,div_eq_mul_inv (u n-u 0)];rfl

lemma shiftedWeights {u : SeqR} {d a : ℝ} (hd : 0 < d) (h : Scaled (partialSum u) d a) (k : ℝ) :
    Scaled (partialSum (fun i => policy true k i*u i)) (d+1) (a-a/(d+1)) := by
  let z := fun n => (∑ i ∈ range n, wt true i*u i)-k*partialSum u n
  have lim : Scaled z (d+1) (a-a/(d+1)) := by
    unfold Scaled at *
    have sub := (weightedSum u hd h).sub
      ((h.mul (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop).const_mul k)
    rw [mul_zero,mul_zero,sub_zero] at sub
    apply sub.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have e : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [z,sub_div,Real.rpow_add e,Real.rpow_one,Pi.inv_apply]
    field_simp
  apply fromDiff _ z (by positivity) lim
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop k)] with n hn
  have ne : 0 ≤ (n:ℝ)+1-k := by linarith
  unfold z partialSum
  rw [sum_range_succ,sum_range_succ u]
  simp only [wt,policy,if_true,max_eq_left ne]
  ring

lemma policyMass (k : ℝ) : Scaled (weight (policy true k)) 2 (1/2) := by
  have h : Scaled (partialSum (fun _ => 1)) 1 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [partialSum,hn.ne']
  have aux := shiftedWeights one_pos h k
  norm_num [partialSum,weight] at aux ⊢
  exact aux

lemma massPos (l : Bool) (k : ℝ) :
    (∀ n, 0 ≤ policy l k n) ∧ ∀ᶠ n in atTop, 0 < weight (policy l k) n := by
  cases l
  · exact ⟨fun _ => zero_le_one,(admissible false).2.2.mono fun _ t => t.1⟩
  refine ⟨fun _ => le_max_right _ _,?_⟩
  filter_upwards [(tendsto_order.1 (policyMass k)).1 0 (by norm_num)] with n hn
  by_contra! ht; exact (not_le.mpr hn) (div_nonpos_of_nonpos_of_nonneg ht (by positivity))

lemma policyMean {u : SeqR} {d a : ℝ} (hd : 0 < d)
    (h : Scaled (partialSum u) d a) (l : Bool) (k : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*(partialSum (fun i => policy l k i*u i) n/
      weight (policy l k) n)) atTop (𝓝 (factor l d*a)) := by
  cases l
  · exact meanLimit u hd h false
  have e : factor true d*a = (a-a/(d+1))/(1/2) := by
    simp only [factor,if_true,add_comm 1 d]
    field_simp;ring
  rw [e]
  apply ((shiftedWeights hd h k).div (policyMass k) (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),(massPos true k).2] with n hn hp
  have t : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Pi.div_apply,Real.rpow_sub t,Real.rpow_add t,Real.rpow_one,Real.rpow_two]
  field_simp
  all_goals ring

lemma recordedMean {z : ℕ → Vec} {a b d p : ℝ}
    (hd : 0 < d) (h : Scaled (partialSum (fun t => z t true - a)) d p)
    (hz : Tendsto (fun t => z t true) atTop (𝓝 b)) (l s : Bool) (k : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*(avg (policy l k) n (sample s z) true-a))
      atTop (𝓝 (factor l d*p)) := by
  apply (policyMean hd (shiftedSum hd h (hz.sub_const a) s) l k).congr'
  filter_upwards [(massPos l k).2] with n hn
  unfold avg partialSum sample
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  rw [sub_div]
  have e : (∑ i ∈ range n, policy l k i)*a/weight (policy l k) n = a :=
    mul_div_cancel_left₀ _ hn.ne'
  rw [e,mul_sub]

lemma recordedLimit {a b d u v : ℝ} (hd : 0 < d) (hu : Scaled (partialSum (U a b)) d u)
    (hv : Scaled (partialSum (V a b)) d v)
    (hx : Tendsto (X (normal a b)) atTop (𝓝 a)) (hy : Tendsto (Y (normal a b)) atTop (𝓝 b))
    (l sx sy : Bool) (k : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*recordedGap (normal a b) l sx sy k n)
      atTop (𝓝 (factor l d*phi a b u v)) := by
  let A := normal a b
  have lx := recordedMean (z:=x A) (a:=a) hd hu hx l sx k
  have ly := recordedMean (z:=y A) (a:=b) hd hv hy l sy k
  rw [← phiHom _ _ _ _ _ (factorPos _ _ hd).le]
  apply ((sideCont ly a).add (sideCont lx.neg b)).congr'
  obtain ⟨hw,hp⟩ := massPos l k
  filter_upwards [hp] with n hn
  have vx := avgValid _ n (sample sx (x A)) hw hn (fun _ => stateX A _)
  have vy := avgValid _ n (sample sy (y A)) hw hn (fun _ => stateY A _)
  rw [recordedGap,bestGap a b _ _ vx vy,← phiHom _ _ _ _ _ (by positivity)]
  rfl

theorem Far.recorded {a b : ℝ} (g : Far a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l sx sy : Bool) (k : ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(1-delta a b)*recordedGap (normal a b) l sx sy k n)
        atTop (𝓝 (factor l (delta a b)*C)) := by
  have h := g.op
  have hd := deltaPos a b
  obtain ⟨hx,hy,L,M,hL,hM,hl,hm⟩ := g.regime
  let A := normal a b
  have hv := componentLimit (P A) (V a b) ⟨h.1,h.2.1⟩ hd hL (posP A)
    (fun t => by rw [p_step,formulaD];rfl) hx hl
  have hu := componentLimit (Q A) (fun t => -U a b (t+1)) ⟨h.2.2.1,h.2.2.2.1⟩ hd hM (posQ A)
    (fun t => by simp only [A,q_step,formulaE,U,neg_sub]) hy hm
  have hu' : Scaled (partialSum (fun t => U a b (t+1))) (delta a b) (-(M*coeff b)) := by
    unfold Scaled at *
    apply hu.neg.congr'
    filter_upwards with n
    simp [partialSum,sum_neg_distrib,neg_div]
  have hs := shiftPrefix (U a b) _ _ hd hu' (a-a) (hx.sub_const a)
  refine ⟨_,phiPos a b _ _ h ?_,recordedLimit hd hs hv hx hy⟩
  rcases h.2.2.2.2 with ha|hb
  · exact .inr (mul_ne_zero hL.ne' (coeffNE a ha))
  · exact .inl (neg_ne_zero.mpr (mul_ne_zero hM.ne' (coeffNE b hb)))
end Two
#print axioms Two.Far.recorded
