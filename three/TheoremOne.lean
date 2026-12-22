import CertifiedReturn
import ImportGrid
noncomputable section
namespace FixedThree
open Asymptotics

theorem comparison : Three.comparisonOK CheckTail.chart :=
  CertifiedReturn.comparison VerifiedPrefix.capture.2

theorem result :
    Three.Theorem1 ∧ (∀ b, Orbit.gap Three.A (Orbit.wt b) =Θ[Filter.atTop] Three.rate) :=
  Three.reduction CheckTail.chart VerifiedPrefix.certificate CheckTail.controlled
    CheckTail.finite comparison
end FixedThree

#print FixedThree.result
#print axioms FixedThree.comparison
#print axioms FixedThree.result
