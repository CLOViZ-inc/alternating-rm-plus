import CheckFinal
import PaperSpec
open Asymptotics

/-- The conclusion stated entirely in terms of the fresh transcription. -/
theorem fromEquations :
    (∀ T : ℕ, 25000000 ≤ T →
      0.077 < Real.sqrt T * PaperSpec.gap false T ∧
      0.00115 < Real.sqrt T * PaperSpec.gap true T ∧
      Real.sqrt T * PaperSpec.gap false T ≤ 186 ∧
      Real.sqrt T * PaperSpec.gap true T ≤ 186) ∧
    (∀ b : Bool, PaperSpec.gap b =Θ[Filter.atTop] (fun T : ℕ => (T:ℝ)^(-(1/2:ℝ)))) := by
  simpa only [PaperSpec.same] using paperTheorem

#print fromEquations
#print axioms fromEquations

-- Neither auxiliary module may be imported, even indirectly.
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Audit, `Trial] do
    if env.header.moduleNames.contains name then throwError m!"unexpected import {name}"
  logInfo "No Audit or Trial import"
