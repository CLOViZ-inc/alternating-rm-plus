import TwoCounter
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

lemma scaledBounded {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (hk : 0 < k) (hb : Bounded B) : Bounded A := by
  obtain ⟨C,hc⟩ := hb
  apply boundedS A (k*C)
  intro n
  have hq : S A n = k*S B n := by
    apply (sq_eq_sq₀ (lenNN _) (mul_nonneg hk.le (lenNN _))).mp
    rw [mul_pow,lenSq,lenSq,(transferState h hk n).2,(transferState h hk n).2];ring
  rw [hq]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (lenNN _)).trans (hc n)) hk.le

lemma normalizedBound {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (hk : 0 < k) (hg : PowerBound (Gap A false) 1) : PowerBound (Gap B false) 1 := by
  obtain ⟨C,hc⟩ := hg
  refine ⟨C/k,?_⟩
  filter_upwards [hc,(admissible false).2.2] with n hn hw
  have he : Gap A false n = k * Gap B false n :=
    transferGap h hk _ _ (admissible _).1 hw.1
  rw [he] at hn
  exact ⟨nonneg_of_mul_nonneg_right hn.1 hk,(le_div_iff₀ hk).mpr
    (by linarith only [hn.2])⟩

/-- A characterization on all fixed two-by-two games, including ties. -/
theorem uniformIff (A : Game) :
    PowerBound (Gap A false) 1 ↔ Bounded A := by
  refine ⟨fun hg => ?_,fun hb => fastBounded _ hb false⟩
  by_cases hi : Interior A
  · by_cases hu : UniformEq A
    · exact boundedR A 0 fun n => by simp [R,(uniformOrbit A hu n).1,len]
    obtain ⟨a,b,k,d,e,ho,hk,h⟩ := normalize A hi hu
    apply scaledBounded h hk
    by_contra hb
    obtain ⟨t,r,s,l⟩ := (productEventually _ hb (c a*c b/3)).exists
    exact uniformNoBound ho ⟨t,r,s,by linarith⟩ (normalizedBound h hk hg)
  · exact outside A hi

theorem bothIff (A : Game) : Fast A ↔ Bounded A :=
  ⟨fun h => (uniformIff A).1 (h false),fastBounded A⟩

theorem normalIff {a b : ℝ} (h : OpenPair a b) :
    N (normal a b) a b ↔ ¬ Bounded (normal a b) := by
  refine ⟨escape h,fun hb => ?_⟩
  obtain ⟨t,r,s,l⟩ := (productEventually _ hb (c a*c b/3)).exists
  exact ⟨t,r,s,by linarith⟩

theorem explicitMatrix (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ C < (n:ℝ) * Gap
      (fun i j : Bool => (if i then (if j then 9 else -3) else (if j then -3 else 1))/16)
      false n := by
  have eq : (fun i j : Bool => (if i then (if j then 9 else -3) else (if j then -3 else 1))/16)
      = counter := by funext i j;cases i <;> cases j <;> norm_num [counter,normal,index]
  rw [eq];exact fixedUniform C m
end Two
#print axioms Two.uniformIff
#print axioms Two.explicitMatrix
