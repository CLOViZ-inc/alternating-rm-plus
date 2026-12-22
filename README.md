# Sharp Convergence Exponents for Alternating Regret Matching+

**Masaki Kitsugi** · Preprint · Draft 6 · Release v1.0 · [日本語](README.ja.md)

[Read the paper (English PDF)](v6/paper-en.pdf) · [Explore the Lean 4 proofs](lean-2x2/README.md) · [Reproduce the experiments](v6/README.md) · [日本語 PDF](v6/paper.pdf)

Does alternating the players' updates guarantee that the duality gap of their average strategies decays as $O(1/T)$ in every fixed two-player zero-sum matrix game? A single two-action game rules this out.

| Row payoff | Left | Right |
| --- | ---: | ---: |
| Up | 9/16 | −3/16 |
| Down | −3/16 | 1/16 |

Both players start with zero regrets. The row player updates first and the column player immediately uses the new row strategy. We average both strategies as recorded at the start of each round.

In this game, multiplying the duality gap by $T^{3/4}$ gives a positive limit $C$ for uniform averaging and $2C/5$ for linear averaging. Weighting later rounds more heavily improves the leading constant but leaves the exponent unchanged. See [Corollary 1 in Lean](lean-2x2/src/TwoProof.lean#L77-L79).

Across **all fixed 2 × 2 games**, the sharp exponent is $5/7$. Each fixed game satisfies $G_T=o(T^{-5/7})$. For every strictly larger exponent, there is a fixed rational game that violates the proposed bound for **both** averaging rules. The counterexample may depend on the exponent.

[Second paper and Lean proof for the 3 × 3 game](three/README.md)

## Formal verification

The Lean 4 proofs cover the mathematical conclusions of Theorems 1–4 and Corollaries 1–3. The [proof guide](lean-2x2/README.md) maps each result to its Lean declarations and explains how to check them from source.

[Draft 6](v6/README.md) maps the numbered results to their Lean declarations. The proof of Theorem 1 uses Theorem 2 in Lean, while the paper also gives an independent argument. Theorem 4 establishes an existence bound. Its formal statement does not assert the stronger asymptotic formula for every sufficiently small rational parameter in Section 13.

The paper is a preprint awaiting human peer review. The [previous edition](https://github.com/CLOViZ-inc/alternating-rm-plus/releases/tag/v0.2) remains available.

## Second paper

[A 3 × 3 Game Attaining the Square-Root Lower Bound for Alternating RM+](three/paper-en.pdf) · [日本語](three/paper-ja.pdf) · [Lean 4 proof](three/README.md)

For one fixed game, the duality gap is of order 1/√T for both uniform and linear averaging. Theorem 1 and both rates have been formally proved in Lean 4. This separate preprint awaits peer review.

## Research materials

- [Release downloads](https://github.com/CLOViZ-inc/alternating-rm-plus/releases/tag/v1.0) include both language editions of the first paper, the Lean source bundle and checksums.
- [SHA256SUMS](SHA256SUMS) covers the tracked files other than the manifest itself. Run `shasum -a 256 -c SHA256SUMS` from the repository root.
- Generative AI assisted with proof development, counterexample searches, verification code, formalization, writing, translation and checks. AI-assisted checks do not constitute peer review.
