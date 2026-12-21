# 交互更新 RM+ の収束率 ｜ Alternating Regret Matching+

**未査読プレプリント 2 本 · 公開版 v0.1**

木次大樹（Masaki Kitsugi）

2×2 の論文には Lean 4 による部分形式化がある。3×3 の論文は計算機援用証明案で、Lean 4 による完全形式化を進めている。**いずれも人間の第三者による査読と主定理全体の形式証明は完了していない。**

*Two unreviewed preprints. The first includes partial Lean 4 proofs. The second presents a computer-assisted proof candidate, with Lean formalization in progress. Neither main result has been fully formalized or independently peer reviewed by human experts.*

| 論文 | PDF | 検算資料 |
|---|---|---|
| 交互更新 RM+ の鋭い収束指数（第5稿） | [日本語・21ページ](v5/paper.pdf) / [English · 20 pages](v5/paper-en.pdf) | [数値実験と Lean 4](v5/README.md) |
| 交互更新 RM+ の平方根下界を達成する 3 行 3 列ゲーム | [日本語・付録込み24ページ](three-ja/paper.pdf) / [付録のみ・13ページ](three-ja/appendix.pdf) | [再現手順](three-ja/README.md) / [証明とコードの対応](three-ja/verify/README.md) |

## 研究の問い

有限2人ゼロ和行列ゲームで、両者が後悔をゼロから始め、行プレイヤー、列プレイヤーの順に通常の RM+ を更新する。各ラウンドの行更新前に両者の戦略を記録し、一様重みまたは時刻に比例する重みで平均する。この平均戦略の双対ギャップ $G_T$ は、行動数によってどのくらい速く減るのか。

- **2×2**　各固定ゲームについて $G_T=o_A(T^{-5/7})$ を示し、指数をどれだけ大きくしてもその保証を破る固定有理行列が存在すると論じる。均衡確率が両者とも $1/4$ の例では、両平均で $G_T$ がそれぞれ正の定数倍の $T^{-3/4}$ に漸近する。ゲームごとに定数を許した主張である。
- **3×3**　行列 `A = [[6, 7, -13], [-6, 13, -7], [0, -4, 4]]` について、両平均で $G_T=\Theta(T^{-1/2})$ になるという証明案を提示する。有限区間の包囲から始め、振動が一周ごとに所定の領域に戻ることを、解析と区間計算を組み合わせて扱う。

公開版番号 v0.1 と第1論文の稿番号は別である。第1論文の高次元に関する記述は第5稿執筆時のもので、同論文に載せた3×3の数値実験は第2論文の証明には使わない。

## 再現

書き込み可能な親ディレクトリに展開し、リポジトリのルートで次のコマンドを実行する。出力先には未使用の名前を指定する。macOS arm64 で Apple clang 21、Python 3.15、GMP 6.3 を使用した。Python の最適化は無効にし、GMP のインストール先が /opt/homebrew と異なる場合は GMP_PREFIX を指定する。実行はローカルで完結する。

~~~sh
shasum -a 256 -c SHA256SUMS
(cd v5 && sh reproduce.sh ../../run-2x2 && \
  cmp trajectories.csv ../../run-2x2/trajectories.csv && \
  cmp three.csv ../../run-2x2/three.csv)
(cd three-ja && sh reproduce.sh ../../run-3x3)
~~~

- 2×2 の数値実験には C11 と Python 3 標準ライブラリを用いる。別途 Lean 4.19.0 と mathlib v4.19.0 で [5ファイルを検査できる](v5/README.md)。実軌道の構成や有限時刻の評価を含むが、解析的な成長条件の導出などが未形式化である。
- 3×3 の検査には C++17、GMP と GMP C++、Python 3 標準ライブラリを用いる。初期包囲、有限区間、小刻み領域、両平均の評価に加え、誤入力を検出する試験を含む。人が追う解析は本文と付録にある。進行中の3×3の Lean コードは含めていない。
- 参照値とのバイト比較は実験環境に依存する。浮動小数点表現、コンパイラの丸めや診断文が違うと不一致が生じ得る。各論文の検算資料に前提と対象範囲を記載した。

## AI の利用

研究の過程で、証明案の検討、反例探索、検算コードと部分形式化の作成、原稿の執筆・英訳・点検に生成 AI を利用した。AI による点検は人間による査読に含めていない。
