# Sharp Convergence Exponents for Alternating Regret Matching+

[English PDF](paper-en.pdf) · [日本語 PDF](paper.pdf) · [日本語の案内](README.ja.md) · [Lean 4 proofs](../lean-2x2/README.md) · [Repository](../README.md)

**Draft 6 · December 21, 2026 · Preprint awaiting peer review**

The statement of each numbered theorem and corollary is unchanged. The English verification section on page 16 and the Japanese section on page 17 now point to the Lean declarations.

## Changes from draft 5

- The abstract specifies $n ≥ 2$. Theorem 3 covers two actions. Theorem 4 covers each fixed $n ≥ 3$. A one-action game has zero gap.
- In Corollary 2 the upper bound of 0.72 applies to $h(a)/(1-a)$. The derivative locates its extrema.
- The formal proof of Theorem 1 uses Theorem 2. In odd dimensions the proof of Theorem 4 restarts a two-action analysis after a change of coordinates. The existence theorem in Lean needs only a rational family. The stronger gap asymptotic in Section 13 for every sufficiently small positive rational parameter remains a paper argument.
- The [test output](../lean-2x2/smoke.log) states separately what the openness, degenerate-case and single-matrix type checks establish. The 97 proof modules are unchanged from v0.2.

## Reproduce the results

Use the [Lean instructions](../lean-2x2/README.md#verify-from-source) for the proof. The numerical tables and their code are unchanged. The [experiment guide](../v5/README.md#reproduce-the-tables) and reference data remain in the original directory to preserve existing links.

From the repository root with a C11 compiler and Python 3, choose an unused output directory and run

~~~sh
shasum -a 256 -c SHA256SUMS
(cd v5 && sh reproduce.sh ../../run-2x2)
cmp v5/trajectories.csv ../run-2x2/trajectories.csv
cmp v5/three.csv ../run-2x2/three.csv
~~~

The two CSV files reproduced byte for byte on the release host. Floating-point results may vary across platforms. The exploratory three-action runs are distinct from the [separate 3 × 3 preprint](../three-ja/README.md).
