# Paper and numerical experiments

[English PDF](paper-en.pdf) · [日本語 PDF](paper.pdf) · [日本語の検算手順](README.ja.md) · [Lean 4 proofs](../lean-2x2/README.md) · [Repository](../README.md)

The PDFs are draft 5 of *Sharp Convergence Exponents for Alternating Regret Matching+*. The scope note in the PDFs describes the five Lean files originally distributed in this directory. The subsequent proof development covers Theorems 1–4 and Corollaries 1–3. Use the [new proof directory](../lean-2x2/README.md) to check those results.

## Reproduce the tables

Run these commands here with a C11 compiler and Python 3 without optimization. Choose an unused output directory.

~~~sh
shasum -a 256 -c SHA256SUMS
sh reproduce.sh run
cmp trajectories.csv run/trajectories.csv
cmp three.csv run/three.csv
~~~

The reference platform was macOS on arm64 with Apple clang 21 and Python 3.15. Floating-point results can vary across platforms. See [validation.txt](validation.txt) for reference output.

- [verify.c](verify.c) records both strategies before the row update. In [trajectories.csv](trajectories.csv), TG1 and TGt are the duality gap times the number of rounds for uniform and linear averaging, respectively.
- [independent.py](independent.py) checks the values with 60-digit decimal arithmetic. [stress.py](stress.py) tests intermediate identities at higher precision.
- [three.c](three.c) and [three.csv](three.csv) concern the exploratory experiments in draft 5. They are separate from the [second preprint](../three-ja/README.md).

The original five Lean modules are retained here for readers following the references printed in the PDFs. Their individual hypotheses are documented in the [Japanese notes](README.ja.md).

## Reading notes for draft 5

- **Abstract.** The construction concerns square games of each fixed dimension $n ≥ 2$. Theorem 3 covers dimension two and Theorem 4 covers $n ≥ 3$. A one-action game has zero gap at every round.
- **Corollary 2.** The supremum bounded by 0.72 is that of the function $h(a)/(1-a)$ on the stated interval. The preceding derivative determines where to check the bound. See [the formal estimate](../lean-2x2/src/TwoOpen.lean#L6-L23).
- **Scope of machine verification.** The [current proof guide](../lean-2x2/README.md) supersedes the verification status printed in draft 5. In particular, the final statements include the fixed example, the all-games upper bound in dimension two, sharpness and the higher-dimensional lower bound.
