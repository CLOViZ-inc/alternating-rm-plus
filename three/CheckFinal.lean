import TheoremOne
open Asymptotics

example : Three.Theorem1 ∧
    (∀ b, Orbit.gap Three.A (Orbit.wt b) =Θ[Filter.atTop] Three.rate) :=
  FixedThree.result

theorem paperTheorem :
    (∀ T : ℕ, 25000000 ≤ T →
      0.077 < Real.sqrt T * Manuscript.G false T ∧
      0.00115 < Real.sqrt T * Manuscript.G true T ∧
      Real.sqrt T * Manuscript.G false T ≤ 186 ∧
      Real.sqrt T * Manuscript.G true T ≤ 186) ∧
    (∀ b : Bool, Manuscript.G b =Θ[Filter.atTop] (fun T : ℕ => (T:ℝ)^(-(1/2:ℝ)))) := by
  refine ⟨Manuscript.formulation.mp FixedThree.result.1,fun b => ?_⟩
  rw [show Manuscript.G b = Orbit.gap Three.A (Orbit.wt b) from funext (Manuscript.equivalence b)]
  exact FixedThree.result.2 b

example : Three.A = ![![6,7,-13], ![-6,13,-7], ![0,-4,4]] := rfl
#print Three.A
#print Three.Theorem1
#print Three.scaled
#print Three.rate
#print Orbit.state
#print Orbit.wt
#print Orbit.avg
#print Orbit.gap
#print Manuscript.mean
#print Manuscript.G
#check Manuscript.initial
#check Manuscript.update
#check Manuscript.shift
#check FixedThree.result
#check paperTheorem
#print axioms paperTheorem
