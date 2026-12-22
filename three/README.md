# A 3 × 3 Game Attaining the Square-Root Lower Bound for Alternating RM+

Masaki Kitsugi · December 22, 2026 · Preprint awaiting peer review

[English paper](paper-en.pdf) · [Appendices](appendix-en.pdf) · [日本語論文](paper-ja.pdf) · [日本語付録](appendix-ja.pdf)

For this fixed game, alternating RM+ starts from zero regrets and updates the row player first. Both strategies are recorded before the row update. For every integer T ≥ 25,000,000, √T times the duality gap exceeds 0.077 for uniform averaging and 0.00115 for linear averaging. Both products are at most 186. The gap therefore has order 1/√T for both averages.

[FixedThree.result](TheoremOne.lean) proves Theorem 1 and both rates. [paperTheorem](CheckFinal.lean) spells out the constants. [fromEquations](Readback.lean) uses a separate transcription of the equations. The final verification used Lean 4.19.0 and only propext, Classical.choice and Quot.sound. No numerical hypothesis remains.

[Lean source files](https://github.com/CLOViZ-inc/alternating-rm-plus/releases/download/three-v1.0/lean-sources.zip) are provided for inspection. The archive contains 779 Lean files. Rebuilding also requires generated certificates and build tooling outside this distribution.

交互更新 RM+ の平方根下界を達成する 3 行 3 列ゲーム。固定したゲームの定理1と両平均の収束率を Lean 4 で完全に形式証明しました。論文は未査読です。公開したLeanソースは閲覧用で、再ビルドに必要な証明書の生成ツールは含みません。
