# Lean 4 proofs for Sharp Convergence Exponents for Alternating Regret Matching+

[日本語](README.ja.md) · [Proof scope in Japanese](scope.md) · [Reference build](build.log) · [Axiom report](axioms.txt) · [Test results](smoke.log)

This directory contains the Lean proofs for the mathematical conclusions of Theorems 1–4 and Corollaries 1–3 of draft 6. The proof sources are unchanged from the draft 5 release (v0.2). The numerical experiments and the separate 3 × 3 square-root result are outside the scope of these proofs.

## Start with the counterexample

[Two.fixedBoth](src/TwoProof.lean#L77-L79) proves that the product of the round count and the duality gap diverges for each averaging rule in the same game. [QuarterLaw](src/TwoTheorem.lean) gives the two positive limiting constants after rescaling by $T^{3/4}$. [TwoEntry](src/TwoEntry.lean) checks the initial steps from zero regrets.

[Orbit.state and Orbit.gap](src/Orbit.lean) define the update and the measured gap. Time zero in Lean is the start of round one in the paper. The row update precedes the column update. At zero total regret, the player mixes uniformly. For `Two.Gap A linear T`, the flag `false` selects uniform averaging and `true` selects weights 1 through T. Both strategies are sampled before the row update.

## Paper-to-code guide

| Result | What to check | Entry points |
| --- | --- | --- |
| Theorem 1 | Polynomial lower bound under the stated hypotheses, obtained via the asymptotic result | [polynomialLower](src/TwoPaper.lean) |
| Theorem 2 | Exact leading terms under condition (N) for the nonuniform interior case, time shifts, fixed delay and last iterate | [result](src/TwoProof.lean), [recorded](src/TwoDelay.lean), [lastRate](src/TwoExact.lean) |
| Theorem 3 | The upper estimate for every fixed real 2 × 2 matrix and sharpness for rational examples | [everyGame and sharpBoth](src/TwoProof.lean#L80-L83) |
| Theorem 4 | For each dimension at least three and each positive epsilon, a fixed rational example with a unique fully mixed equilibrium, for both averages | [allDimensions](src/OddFinal.lean#L87-L88), [expanded statements](Statements.lean) |
| Corollary 1 | The fixed 2 × 2 example and the ratio of leading constants | [fixedBoth](src/TwoProof.lean#L77-L79) |
| Corollary 2 | Entry into the required region on an open family | [openFamily](src/TwoOpen.lean), [regionOpen](src/TwoRegion.lean) |
| Corollary 3 | Leading coefficient for the sum of squared changes in the first action probability | [movementLaw](src/TwoMotion.lean) |

Import `OddFinal` to access all the results. Some intermediate lemmas accept hypotheses that the final proofs discharge. For example, [checkDimensions](Statements.lean) expands the assumptions and conclusion of the higher-dimensional result. The proof for odd dimensions establishes the required convergence before changing coordinates. The theorem proves the existence lower bound. Its type does not require the asymptotic formula in Section 13 for every sufficiently small rational parameter. A detailed [proof map](proof-map.md) and [odd-dimensional argument](odd-proof.md) are available in Japanese.

## Verify from source

Use Python 3.10 or later without optimization, Git, Lean 4.19.0 and a prebuilt [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) with its dependencies. The scripts use the local toolchain and do not download packages.

From this directory, set `LEAN` to the absolute path of the Lean executable and `MATHLIB` to the absolute path of the mathlib checkout. Choose a new sibling directory for the build.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B build.py --mathlib "$MATHLIB" --lean "$LEAN" ../rm2-build
cmp axioms.txt ../rm2-build/AuditPrint.log
python3 -B smoke.py --mathlib "$MATHLIB" --lean "$LEAN" ../rm2-build
~~~

The build compiles 97 source modules in dependency order and checks the printed axiom dependencies of 1,186 named theorems and lemmas. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The smoke tests check 13 types and 11 negative controls. One negative control deliberately inserts an unfinished proof in a temporary copy to check that the build rejects it.

The checks cover the formal statements, including their explicit hypotheses. They do not verify every intermediate calculation in the manuscript or replace a review of how the definitions correspond to the paper. See the [verification record](verification.md) for the PDF hashes and test inventory.
