import OddFinal
open Filter Topology Finset
noncomputable section
-- Restate the saddle-point and uniqueness requirements independently.
def isPair {I : Type} [Fintype I] (A : I → I → ℝ) (p q : I → ℝ) : Prop :=
  ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ((∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1) ∧
  (∀ i, (∑ j, A i j * q j) ≤ GlobalRM.pay A p q) ∧
  (∀ j, GlobalRM.pay A p q ≤ ∑ i, p i * A i j)
def condition {I : Type} [Fintype I] (A : I → I → ℝ) : Prop :=
  ∃ p q, isPair A p q ∧ (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
    ∀ u v, isPair A u v → u = p ∧ v = q

theorem checkDimensions (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype.card I = n)
      (A : I → I → ℚ), condition (fun i j => (A i j:ℝ)) ∧ ∀ linear : Bool,
      Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε) *
        Orbit.gap (fun i j => (A i j:ℝ)) (fun s => if linear then (s:ℝ)+1 else 1) t)
        atTop atTop := Two.allDimensions n hn ε he

theorem checkSingle (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype.card I = n)
      (A : I → I → ℚ), condition (fun i j => (A i j:ℝ)) ∧
      Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε) *
        Orbit.gap (fun i j => (A i j:ℝ)) (fun _ => 1) t) atTop atTop ∧
      Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε) *
        Orbit.gap (fun i j => (A i j:ℝ)) (fun s => (s:ℝ)+1) t) atTop atTop := by
  obtain ⟨I,fi,ne,size,A,pa,h⟩ := Two.allNontrivial n hn ε he
  exact ⟨I,fi,ne,size,A,pa,h false,h true⟩

theorem checkThree : Two.DimensionLower 3 := Two.allDimensions 3 (by decide)

open Two.Weighted in
theorem checkColumn (m k : ℕ) (hm : 0 < m) (hk : 4 < k) :
    let a := (center m:ℝ)
    let b := (off m k:ℝ)
    Tendsto (Ym m a b) atTop (𝓝 b) ∧ ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t : ℕ =>
        (Qm m a b t true + m * Qm m a b t false) /
          (t:ℝ)^((1:ℝ)/(7/2+1/((m:ℝ)*(k:ℝ)^2)))) atTop (𝓝 C) := by
  obtain ⟨e,_,_,_,hl,ht⟩ := bounds hm hk
  exact oddColumn m hm k hk (entry hm e hl ht)
#print axioms checkDimensions
#print axioms checkSingle
#print axioms checkThree
#print axioms checkColumn
