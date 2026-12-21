import TwoBoundary
/-!
Unconditional results are Two.result, Two.fixedBoth, Two.everyGame,
Two.sharpBoth, Two.Far.lastRate, Two.Far.recorded, Two.Far.movementLaw,
Two.openFamily, Two.cfrCounter and Two.shiftedCertificate.
Two.evenLower proves the even-dimensional extension. Two.Weighted.dimensions
requires a separate weighted column limit in odd dimensions.
The older conditional implications below are retained as additional lemmas.
-/
noncomputable section
namespace Two
open Orbit GlobalRM Filter Topology
def EstimateLaw : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b →
  ∃ (ψ : ℕ → ℝ) (C : ℝ), Estimate (L a b) (power a b) ψ C

theorem lawOfEstimate (he : EstimateLaw) : DriftLaw := by
  intro a b h hn
  obtain ⟨ψ,C,est⟩ := he a b h hn
  exact driftOfEstimate h est

theorem joint (he : EstimateLaw) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw :=
  fromDrift (lawOfEstimate he)

/-- A single special case suffices for the counterexample; no universal
quantifier over other games in its hypothesis. -/
theorem fixedOnly (he : ∃ ψ C, Estimate (L (1/4) (1/4)) 4 ψ C) :
    QuarterLaw ∧ ∀ l : Bool, Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop := by
  obtain ⟨ψ,C,h⟩ := he
  have law := counterFromDrift (driftOfEstimate (by norm_num [OpenPair]) h)
  exact ⟨law,noInverse law⟩

/-- Sharpness only needs the canonical rational family. -/
theorem sharpOnly (he : ∀ m : ℕ, 4 < m → ∃ ψ C,
    Estimate (L (1/2) (1/2-1/m)) (power (1/2) (1/2-1/m)) ψ C) : Sharp := by
  intro ε hε
  obtain ⟨m,hm,_,_,hd⟩ := rational_family ε hε
  obtain ⟨M,hM⟩ := qWitness m
  obtain ⟨ψ,C,h⟩ := he m hm
  have hp : 2 < power (1/2) (1/2-1/m) := by linarith [powerLower (1/2) (1/2-1/m)]
  have reg := regimeFromDrift (witnessOpen _ hm) hp (driftOfEstimate (witnessOpen _ hm) h)
  obtain ⟨K,hk,lim⟩ := readout (witnessOpen m hm) (deltaPos _ _) reg
  refine ⟨M,fun l => ?_⟩
  have eq : (fun i j => (M i j : ℝ)) = witness m := funext fun i => funext (hM i)
  rw [eq]
  have pos := mul_pos (factorPos l _ (deltaPos (1/2) (1/2-1/m))) hk
  apply lower _ _ _ _ hd (half_pos pos)
  exact ((tendsto_order.1 (lim l)).1 _ (half_lt_self pos)).mono fun _ H => H.le

/-- Unconditional finite-time statement. -/
theorem gapCertificate (A : Game) (l : Bool) (n : ℕ) (hn : 0 < weight (wt l) n) :
    weight (wt l) n * Gap A l n ≤ wt l (n-1)*(total A n + 2*cap A) := by
  obtain ⟨hw,hm,_⟩ := admissible l
  obtain ⟨i,j,h⟩ := Orbit.finite A _ (entryCap A) _ hw hm n hn
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (comp_le (P A n) i) (comp_le (Q A n) j)) le_rfl) (hw _))
end Two
#print axioms Two.joint
#print axioms Two.sharpOnly
#print axioms Two.fixedOnly
#print axioms Two.gapCertificate
