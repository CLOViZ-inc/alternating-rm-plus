import TwoPaper
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset
lemma orientUpd {p : Vec} {w : ℝ} {i : Bool} (hp : ∀ j, 0 ≤ p j) (hw : signOK i w) :
    upd p w i = p i + mix p (!i)*|w| ∧
    upd p w (!i) = max 0 (p (!i) - mix p i*|w|) := by
  have m := mass (prob _ hp)
  have good := add_nonneg (hp i) (mul_nonneg ((prob p hp).1 (!i)) (abs_nonneg w))
  have e : mix p false = 1-mix p true := by linarith
  cases i
  · change w ≤ 0 at hw
    simp only [Bool.not_false,Bool.false_eq_true,if_false,if_true,upd,abs_of_nonpos hw,e] at good ⊢
    rw [← max_eq_right good] -- normalize below
    constructor <;> congr 1 <;> ring
  · change 0 ≤ w at hw
    simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true,upd,abs_of_nonneg hw,e] at good ⊢
    rw [max_eq_right good,zero_sub,neg_mul,← sub_eq_add_neg]
    exact ⟨rfl,rfl⟩

lemma faceRest {p : Vec} {i : Bool} {w : ℝ} (hp : ∀ j, 0 ≤ p j) (hw : signOK i w)
    (hz : p (!i) = 0) (hg : 0 < p i) : upd p w = p := by
  have e : mix p (!i) = 0 := by
    have s : 0 < ∑ j, p j := sum_pos' (fun _ _ => hp _) ⟨i,mem_univ _,hg⟩
    simp only [mix,GlobalRM.read,if_neg s.ne',hz,zero_div]
  have h := orientUpd hp hw
  rw [e,hz,zero_mul,add_zero,zero_sub,max_eq_left
    (neg_nonpos.mpr (mul_nonneg ((prob p hp).1 _) (abs_nonneg w)))] at h
  funext j
  rcases (show j = i ∨ j = !i by cases i <;> cases j <;> simp) with rfl|rfl
  · exact h.1
  · exact h.2.trans hz.symm

def Frozen (p : ℕ → Vec) := ∃ u : Vec, ∀ᶠ n in atTop, p n = u
lemma restFrom {p : ℕ → Vec} {n : ℕ} (he : ∀ t, n ≤ t → p t = p n → p (t+1) = p t) :
    Frozen p := by
  refine ⟨p n,eventually_atTop.2 ⟨n,fun t ht => ?_⟩⟩
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (he t ht ih).trans ih

lemma faceFrozen {p : ℕ → Vec} {w : SeqR} {i : Bool} (hp : ∀ t j, 0 ≤ p t j)
    (hz : ∀ j, p 0 j = 0) (step : ∀ t, p (t+1) = upd (p t) (w t)) (hs : ∀ t, signOK i (w t)) :
    Frozen p := by
  have bad : ∀ t, p t (!i) = 0 := by
    intro t
    induction t with
    | zero => exact hz _
    | succ t ih =>
      rw [step,(orientUpd (hp _) (hs _)).2,ih,zero_sub,max_eq_left
        (neg_nonpos.mpr (mul_nonneg ((prob _ (hp _)).1 _) (abs_nonneg _)))]
  by_cases e : ∃ t, 0 < p t i
  · obtain ⟨n,hn⟩ := e
    exact restFrom (n:=n) fun t _ ht => (step t).trans
      (faceRest (hp t) (hs t) (bad t) (by rw [ht];exact hn))
  push_neg at e
  refine ⟨0,Eventually.of_forall fun t => ?_⟩
  funext j
  rcases (show j = i ∨ j = !i by cases i <;> cases j <;> simp) with rfl|rfl
  · exact le_antisymm (e t) (hp t _)
  · exact bad t

lemma mixMass {p : Vec} (hp : ∀ j, 0 ≤ p j) (i : Bool) :
    (p true + p false)*mix p i = p i := by
  cases i
  · have e := mass (prob _ hp)
    rw [show mix p false = 1-mix p true by linarith];exact (decomp p hp).2.symm
  · exact (decomp p hp).1.symm

lemma constantFrozen {p : ℕ → Vec} {w B : ℝ} (hp : ∀ t j, 0 ≤ p t j)
    (hb : ∀ t, len (p t) ≤ B) (step : ∀ᶠ t in atTop, p (t+1) = upd (p t) w) : Frozen p := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 step
  by_cases hw : w = 0
  · subst w;exact restFrom (n:=n) fun t ht _ => (hn t ht).trans (noMove _ (hp _))
  have hw' := abs_pos.mpr hw
  obtain ⟨i,hi⟩ : ∃ i, signOK i w := by
    rcases le_total 0 w with e|e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  have pos : 0 < p (n+1) i := by
    rw [hn n le_rfl,(orientUpd (hp _) hi).1]
    rcases (hp n i).eq_or_lt with e|e
    · have hz : 0 < mix (p n) (!i) := by
        by_contra! h
        have z := le_antisymm h ((prob _ (hp n)).1 _)
        have u := mixMass (hp n) (!i)
        rw [z,mul_zero] at u
        have : p n = 0 := by funext j;cases i <;> cases j <;> first | exact e.symm | exact u.symm
        rw [this] at z
        simp [mix,GlobalRM.read,uni] at z
      exact add_pos_of_nonneg_of_pos (hp _ _) (mul_pos hz hw')
    · exact add_pos_of_pos_of_nonneg e (mul_nonneg ((prob _ (hp _)).1 _) hw'.le)
  have mon (t : ℕ) (ht : n+1 ≤ t) : p (n+1) i ≤ p t i := by
    induction t,ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      rw [hn t (by omega),(orientUpd (hp _) hi).1]
      exact ih.trans (le_add_of_nonneg_right (mul_nonneg ((prob _ (hp _)).1 _) hw'.le))
  have hB := pos.trans_le ((comp_le _ _).trans (hb _))
  let m := p (n+1) i/(2*B)
  have hm : 0 < m := div_pos pos (by positivity)
  have bound (t : ℕ) (ht : n+1 ≤ t) : m ≤ mix (p t) i := by
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    apply (mon t ht).trans
    rw [← mixMass (hp t) i,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [comp_le (p t) true,comp_le (p t) false,hb t])
      ((prob _ (hp t)).1 i)
  by_cases hit : ∃ t, n+1 ≤ t ∧ p t (!i) = 0
  · obtain ⟨k,hk,e⟩ := hit
    exact restFrom (n:=k) fun t ht eq => (hn _ (by omega)).trans (faceRest (hp t) hi
      (by rw [eq];exact e) (pos.trans_le (mon t (by omega))))
  push_neg at hit
  have drop (j : ℕ) : p (n+1+j) (!i)+(j:ℝ)*(m*|w|) ≤ p (n+1) (!i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have g := (hn (n+1+j) (by omega))
      have e := hit (n+1+j+1) (by omega)
      rw [g,(orientUpd (hp _) hi).2] at e
      rw [← Nat.add_assoc,g,(orientUpd (hp _) hi).2,max_eq_right
        (le_of_not_gt (fun h => e (max_eq_left h.le))),Nat.cast_succ]
      linarith only [ih,mul_le_mul_of_nonneg_right (bound (n+1+j) (by omega)) hw'.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (p (n+1) (!i)/(m*|w|))
  exact False.elim (by linarith only [(div_lt_iff₀ (mul_pos hm hw')).mp hj,drop j,hp (n+1+j) (!i)])

theorem endState (A : Game) (h : ¬ Interior A) : Frozen (P A) ∧ Frozen (Q A) := by
  obtain ⟨B,hB⟩ := outside A h
  have hp (t : ℕ) : len (P A t) ≤ B := (le_add_of_nonneg_right (lenNN (Q A t))).trans (hB t)
  have hq (t : ℕ) : len (Q A t) ≤ B := (le_add_of_nonneg_left (lenNN (P A t))).trans (hB t)
  by_cases hr : r A true*r A false < 0
  · obtain ⟨j,hj⟩ := interpSign (s A) (fun hs => h ⟨hr,hs⟩)
    have q := faceFrozen (posQ A) (fun _ => rfl) (q_step A)
      (fun t => hj _ (in01 (stateX _ (t+1))))
    refine ⟨?_,q⟩
    obtain ⟨u,hu⟩ := q
    apply constantFrozen (w:=interp (r A) (mix u true)) (posP A) hp
    filter_upwards [hu] with t ht
    rw [p_step,D,Y,y,ht]
  · obtain ⟨i,hi⟩ := interpSign (r A) hr
    have p := faceFrozen (posP A) (fun _ => rfl) (p_step A)
      (fun t => hi _ (in01 (stateY _ t)))
    refine ⟨p,?_⟩
    obtain ⟨u,hu⟩ := p
    apply constantFrozen (w:=interp (s A) (mix u true)) (posQ A) hq
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hu] with t ht
    rw [q_step,E,X,x,ht]

lemma stablePure (A : Game) (h : ¬ Interior A) :
    ∀ᶠ n in atTop, ∀ ij, reward A (x A n) (y A n) ij ≤ 0 := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := endState A h
  filter_upwards [hp,hq,(tendsto_add_atTop_nat 1).eventually hp,
    (tendsto_add_atTop_nat 1).eventually hq] with n p₀ q₀ p₁ q₁
  rintro ⟨i,j⟩
  have e : x A (n+1) = x A n := congrArg mix (p₁.trans p₀.symm)
  have r : P A n i + row A (x A n) (y A n) i ≤ P A (n+1) i := le_max_right _ _
  have s : Q A n j + col A (x A (n+1)) (y A n) j ≤ Q A (n+1) j := le_max_right _ _
  rw [e,q₀,q₁,col] at s
  rw [p₀,p₁,row] at r
  simp only [reward];linarith only [r,s]

lemma stableGap (A : Game) (h : ¬ Interior A) :
    ∀ᶠ n in atTop, lastGap A n = 0 := by
  filter_upwards [stablePure A h] with n hn
  let X := x A n
  let Y := y A n
  have hy := stateY A n
  have hx := stateX A n
  refine le_antisymm (sup'_le _ _ (fun ij _ => hn ij)) ?_
  have step (j : Bool) : pay A X Y ≤ lastGap A n + ∑ k, X k * A k j := by
    refine expect X (fun i => ∑ j, A i j*Y j) hx _ ?_
    intro i
    have e : reward A X Y (i,j) ≤ lastGap A n := le_sup' (f:=reward A X Y) (mem_univ _)
    exact sub_le_iff_le_add.mp e
  have s := expect Y (fun j => -(∑ i, X i*A i j)) hy (lastGap A n - pay A X Y)
    (fun j => by simp only [Fintype.sum_bool] at step ⊢;linarith [step j])
  simp_rw [mul_neg,sum_neg_distrib, ← Orbit.transpose] at s
  linarith

theorem fasterLinear (A : Game) (h : ¬ Interior A) : PowerBound (Gap A true) 2 := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (stablePure A h)
  let f := fun (n : ℕ) (ij : Bool × Bool) =>
    ∑ t ∈ range n, wt true t * reward A (x A t) (y A t) ij
  let C := univ.sup' univ_nonempty (f m)
  have bound (ij) (t : ℕ) (ht : m ≤ t) : f t ij ≤ C := by
    induction t,ht using Nat.le_induction with
    | base => exact le_sup' (f:=f m) (mem_univ ij)
    | succ t ht ih =>
      unfold f
      rw [sum_range_succ]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ((admissible true).1 _) (hm t ht ij))).trans ih
  refine ⟨2*C,?_⟩
  filter_upwards [eventually_ge_atTop m,(admissible true).2.2] with n hn hv
  have hp := gapNN A _ n (admissible true).1 hv.1
  obtain ⟨i,j,e⟩ := gapIdentity A _ n hv.1
  refine ⟨hp,?_⟩
  have g : weight (wt true) n*gap A (wt true) n ≤ C := e.le.trans (bound (i,j) n hn)
  rw [Real.rpow_two,Gap]
  have b : (n:ℝ)^2 ≤ 2*weight (wt true) n := by rw [wLinear];nlinarith
  linarith only [g,mul_le_mul_of_nonneg_right b hp]
end Two
#print axioms Two.fasterLinear
#print axioms Two.stableGap
