import TwoFinite
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset
def region : Set Game := {A | 0 < cross A ∧ 0.19*cross A < s A false ∧
  s A false < 0.505*cross A ∧ 0.245*cross A < -r A false ∧ -r A false < (1/2)*cross A}

lemma regionOpen : IsOpen region := by
  have e (i j : Bool) : Continuous (fun A : Game => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hr (j : Bool) : Continuous (fun A => r A j) := (e true j).sub (e false j)
  have hs : Continuous (fun A => s A false) := (e false false).sub (e false true)
  have c : Continuous cross := (hr true).sub (hr false)
  have mc (z : ℝ) : Continuous (fun A => z*cross A) := continuous_const.mul c
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) c).inter
    ((isOpen_lt (mc (0.19:ℝ)) hs).inter
    ((isOpen_lt hs (mc (0.505:ℝ))).inter
    ((isOpen_lt (mc (0.245:ℝ)) (hr false).neg).inter
    (isOpen_lt (hr false).neg (mc ((1:ℝ)/2))))))

lemma normalRegion {a b : ℝ} (ha : 0.19 < a) (ha' : a < 0.505)
    (hb : 0.245 < b) (hb' : b < 1/2) : normal a b ∈ region := by
  simp only [region,Set.mem_setOf_eq,cross,r,s,normal,index,Bool.false_eq_true,if_false,if_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem regionNonempty : region.Nonempty :=
  ⟨counter,normalRegion (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem regionFamily {t : ℝ} (hl : 1 < t) (hu : t ≤ 4) :
    normal (2/(t+3)) (2/(t+3)) ∈ region := by
  have hp : 0 < t+3 := by linarith
  apply normalRegion
  · exact (lt_div_iff₀ hp).mpr (by linarith)
  · exact (div_lt_iff₀ hp).mpr (by linarith)
  · exact (lt_div_iff₀ hp).mpr (by linarith)
  · exact (div_lt_iff₀ hp).mpr (by linarith)

lemma matrixRate {A : Game} {a b k d : ℝ} {e : Bool} (h : Scale A (normal a b) e k d)
    (hk : 0 < k) (hu : Rate a b (delta a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, Tendsto (fun n : ℕ => (n:ℝ)^(1-delta a b)*Gap A l n)
      atTop (𝓝 (factor l (delta a b)*C)) := by
  obtain ⟨C,hc,lim⟩ := hu
  refine ⟨k*C,mul_pos hk hc,fun l => ?_⟩
  rw [mul_left_comm]
  apply ((lim l).const_mul k).congr'
  filter_upwards [(admissible l).2.2] with n hn
  have q : Gap A l n = k*Gap (normal a b) l n := transferGap h hk _ _ (admissible _).1 hn.1
  rw [q,mul_left_comm]

theorem regionLaw {A : Game} (h : A ∈ region) :
    let a := s A false/cross A
    let b := -r A false/cross A
    ∃ C : ℝ, 0 < C ∧ ∀ l, Tendsto (fun n : ℕ => (n:ℝ)^(1-delta a b)*Gap A l n)
      atTop (𝓝 (factor l (delta a b)*C)) := by
  intro a b
  obtain ⟨hk,ha,ha',hb,hb'⟩ := h
  have scale : Scale A (normal a b) false (cross A) (A false false-cross A*a*b) := by
    have h₁ : cross A*a = s A false := mul_div_cancel₀ _ hk.ne'
    have h₂ : cross A*b = -r A false := mul_div_cancel₀ _ hk.ne'
    unfold cross at h₁ h₂
    simp only [r,s] at h₁ h₂
    intro i j;cases i <;> cases j <;>
      simp only [normal,flip,index,cross,r,Bool.false_eq_true,if_false,if_true] <;> linarith only [h₁,h₂]
  exact matrixRate scale hk (openFamily a b ((lt_div_iff₀ hk).mpr ha)
    ((div_lt_iff₀ hk).mpr ha') ((lt_div_iff₀ hk).mpr hb) ((div_lt_iff₀ hk).mpr hb'))
end Two
#print axioms Two.regionLaw
#print axioms Two.regionOpen
