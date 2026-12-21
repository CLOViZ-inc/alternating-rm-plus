# Sharp Convergence Exponents for Alternating Regret Matching+

**Masaki Kitsugi** · Preprint · Draft 6 · Release v0.3 · [日本語](README.ja.md)

[Read the paper (English PDF)](v6/paper-en.pdf) · [Explore the Lean 4 proofs](lean-2x2/README.md) · [Reproduce the experiments](v6/README.md) · [日本語 PDF](v6/paper.pdf)

Does alternating the players' updates guarantee that the duality gap of their average strategies decays as $O(1/T)$ in every fixed two-player zero-sum matrix game? A single two-action game rules this out.

| Row payoff | Left | Right |
| --- | ---: | ---: |
| Up | 9/16 | −3/16 |
| Down | −3/16 | 1/16 |

Both players start with zero regrets. The row player updates first and the column player immediately uses the new row strategy. We average both strategies as recorded at the start of each round.

In this game, multiplying the duality gap by $T^{3/4}$ gives a positive limit $C$ for uniform averaging and $2C/5$ for linear averaging. Weighting later rounds more heavily improves the leading constant but leaves the exponent unchanged. See [Corollary 1 in Lean](lean-2x2/src/TwoProof.lean#L77-L79).

Across **all fixed 2 × 2 games**, the sharp exponent is $5/7$. Each fixed game satisfies $G_T=o(T^{-5/7})$. For every strictly larger exponent, there is a fixed rational game that violates the proposed bound for **both** averaging rules. The counterexample may depend on the exponent.

## Formal verification

The Lean 4 proofs cover the mathematical conclusions of Theorems 1–4 and Corollaries 1–3. The [proof guide](lean-2x2/README.md) maps each result to its Lean declarations and explains how to check them from source.

[Draft 6](v6/README.md) maps the numbered results to their Lean declarations. The proof of Theorem 1 uses Theorem 2 in Lean, while the paper also gives an independent argument. Theorem 4 establishes an existence bound. Its formal statement does not assert the stronger asymptotic formula for every sufficiently small rational parameter in Section 13.

The paper is a preprint awaiting human peer review. The [previous edition](https://github.com/CLOViZ-inc/alternating-rm-plus/releases/tag/v0.2) remains available.

## Related preprint

[A 3 × 3 game attaining the square-root lower bound](three-ja/paper.pdf) · [Appendix](three-ja/appendix.pdf) · [Reproduction guide](three-ja/README.md) (Japanese)

This separate preprint presents a computer-assisted argument for a specific 3 × 3 game with $G_T=\Theta(T^{-1/2})$. The Lean proofs above do **not** certify that result. The higher-dimensional construction in Theorem 4 of the first paper addresses a different bound.

## Research materials

- [Release downloads](https://github.com/CLOViZ-inc/alternating-rm-plus/releases/tag/v0.3) include both language editions of the first paper, the Lean source bundle and checksums.
- [SHA256SUMS](SHA256SUMS) covers the tracked files other than the manifest itself. Run `shasum -a 256 -c SHA256SUMS` from the repository root.
- Generative AI assisted with proof development, counterexample searches, verification code, formalization, writing, translation and checks. AI-assisted checks do not constitute peer review.
