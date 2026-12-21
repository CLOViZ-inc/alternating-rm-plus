# 交互更新 RM+ の鋭い収束指数　検算資料

[English](README.md) ・ 第5稿　[日本語版](paper.pdf) ・ [English version](paper-en.pdf) ・ [全体の案内](../README.md)

第1–5節は固定反例の多項式下界、第6–9節は正の漸近定数、第10–12節は全2×2の鋭い指数、第12–13節は任意次元の下界を扱う。定理1〜4・系1〜3の数学的結論については、執筆後に [Lean 4 形式証明](../lean-2x2/README.ja.md) が完成した。人間による査読は未了である。第5稿の3×3の実験と、[別論文の3×3の計算機援用証明案](../three-ja/README.md) は区別されたい。

## ファイル一覧

| ファイル | 用途 |
|---|---|
| paper.pdf / paper-en.pdf | 日本語版と英語版 |
| clip_test.py / group_check.py | クリッピング処理と付録Cの検算 |
| Check.lean / Global.lean / Bridge.lean / Links.lean / Orbit.lean | 実数上の部分形式化。Lean 4.19.0、mathlib v4.19.0 |
| verify.c / trajectories.csv | 長期反復と数値表。CSV は各チェックポイントの更新前に集計 |
| independent.py | 利得行列の積から計算する 60 桁十進演算の照合 |
| stress.py | 切り上げ、正規化、四次項の 100 桁十進演算による別検査 |
| reproduce.sh / validation.txt | 再現手順と第5稿の実測ログ |
| check_shift.py / global_test.py | シフト平均の有理数検査と補題 4 の大域評価の検算 |
| three.c / three.csv | 3×3 の全成分を実際に更新する探索コードと結果 |
| SHA256SUMS | 同梱ファイルの整合性確認用 |

## 数値実験

C11 コンパイラと Python 3 標準ライブラリを使用する。v5 に移動し、未使用の出力先 run を指定する。Python の最適化は無効にする。既存の参照 CSV は変更しない。

```sh
shasum -a 256 -c SHA256SUMS
sh reproduce.sh run
cmp trajectories.csv run/trajectories.csv
cmp three.csv run/three.csv
```

macOS arm64 では今回の long double は 8 バイト。別環境では丸めにより最下位桁以降が異なりうる。任意の内部均衡を与える例は `run/verify 1000000 .25 .25`。指定する a,b はともに 0 と 1 の間とする。実行結果の T はラウンド冒頭の確率を T 項含む。行動確率の更新は行から列の順。

- TG1 と TGt は同一軌道の一様・線形平均のギャップに T を掛けた値。
- L_scaled は $L_T/T^\delta$、row_share は $s_a R_T/L_T$。K_proxy、D_proxy、C_proxy は第 9 節の極限定数を現在の二次エネルギーから概算したもの。独立な予測ではない。
- G1_scaled と Gt_scaled は $T^{1-\delta}G_T$。last_cut_before_T は時刻 T より前で負成分をゼロにした最後の更新番号。将来の切り上げを否定する証拠にはならない。
- 一様均衡の対照例は理論の非定常条件の外。delta は公式の機械的代入値、定義できない行割合は出力上 0 とした。指数推定には使わない。
- witness.csv はヘッダーなしで同じ列をもつ。先行研究の代表例は利得倍率 5 であり、傾きの計算では倍率は消える。

## 第5稿執筆時の Lean ファイル

以下は、論文に記した旧5ファイル単独での検証範囲。現在の証明と対応する定理は [証明の対応表](../lean-2x2/proof-map.md) を参照。

mathlib v4.19.0（コミット c44e0c8ee63ca166450922a373c7409c5d26b00b）とその依存モジュールのある環境で、mathlib プロジェクトのルートから次を実行する。検証時の Lean の並列数は 1。リポジトリのルートで先に `export RMPLUS_ROOT="$PWD"` を実行する。

```sh
src="$RMPLUS_ROOT/v5"
build=$(mktemp -d)
cp "$src"/*.lean "$build"/
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH):$build"
for name in Check Global Bridge Links Orbit; do
  lean --root="$build" -o "$build/$name.olean" "$build/$name.lean" || exit 1
done
```

従来の 61 件（Check.lean 24 件、Global.lean 25 件、Bridge.lean 5 件、Links.lean 7 件）に加え、Orbit.lean までコンパイルした。validation.txt に従来の61件と新しい3つの終点の #print axioms を記録した。独自公理や sorry は使っていない。各定理はファイルに記された仮定の範囲で検証された。

| 範囲 | 定理名 | 未形式化の接続 |
|---|---|---|
| 初期条件 | initial, margin | 任意の開集合についての (N) の導出 |
| 切り上げ | posPart, clip_bridge, norm_identity, prob_identity, exchange | 両ノルム比較への総和、コンパクト性による下界 |
| エネルギー | energy_step, quadratic_lower, invariant, homological, cubic_target | 局所 Taylor 展開の一様性、実際の係数の微分評価 |
| 成長 | barrier, growth, escape, imbalance | 軌道への仮定の適用。escape と imbalance は補助的な別経路の式 |
| 大域・四次 | tangent, taylor_coeffs, cancel3, cross4, angular, exponent | 大域補正の誤差、四次剰余、角度補正の総和 |
| 平均 | abel, fixed_rate | 極限移行、重み付き平均と双対ギャップの漸近式 |

特に homological は任意の三次式に対する解の存在を代入で検証する。barrier は対数差分評価か区間への再入下界のいずれかを各手で仮定する。growth は正で単調な長さと増分下界を仮定する。fixed_rate は有理数の代入結果だけを検証する。これらを主定理の Lean 証明として引用しないこと。

## Orbit.lean でつながった部分

時刻 0 が本文の時刻 1 に当たる。有限・非空の行と列、実利得行列を入力として、ゼロ状態、一様分岐、行先行の交互更新、非負性、正規化、平均の妥当性、有限個の純粋行動対上の最大化を構成する。

- finite は非負非減少で総和正の重みと利得の絶対値上界 B から、ある純粋対 i,j に対し、更新前平均のギャップと重み総和の積が、最終重みと P(n,i)+Q(n,j)+2B の積以下であることを示す。
- boundedCase は十分遅い時点での一様な後悔成分上界と重み比の条件を使う。
- endpointFromLength は全成分対について P(n,i)+Q(n,j)+2B を抑える列 L が $o(n^{2/7})$ なら、両平均について $n^{5/7}G_n$ が 0 に収束することを実軌道に対して示す。Bool の値で一様・線形を切り替える。L の成長条件を2×2の全ケースで示す解析、正の漸近定数、高次元の族は紙上の証明に依存する。

## Global.lean の読み方

- improves は、旧戦略に関して中心化された利得増分、非負の旧状態、射影更新から、更新による改善をゼロ状態の分岐も含めて示す。weighted は非負の非減少重みについて 1 成分の上界を与える。
- matrixShift は有限の行・列集合の純粋行動対ごとに、行列から計算したシフト利得差の加重和を最終後悔で抑える。Play は更新式、非負性、中心化を仮定した抽象表現。shifted_max は最大を与える対と最終成分の上界を仮定する。shift_cost は固定の純粋応答の利得列を 1 手ずらす誤差を扱う。これらの仮定は Orbit.lean で具体的な軌道から導出した。
- bounded_product は正の時点以後の積の上界と単調性から両長の上界を示す。bounded_average は重み比と加重上界から指数 1 の上界を示す。
- positive_limit は補題 6 の最後の段階。十分遅い時点を 0 とする。差分の絶対値を抑える望遠和と補正項の消失が仮定。
- beta_formula、strict_threshold、rational_family は指数・非一様性・整数の選択を扱う。all_fixed は速度の二分岐を仮定して極限を示す。sharp_family は有理行列族における両平均の正の漸近下界を仮定し、同じ m で両極限が無限大になることを示す。
- group_update、group_exponent、group_delta は対称な部分空間における係数の恒等式。現状は非対称な高次元ゲームの一般上界を示す証明がない。

## 3×3 の実験

three.csv の id=0,1 は対称な部分空間の例。id=2,3,4 は非対称な探索例で delta_if_proved の 0 は未証明を示す。最初の観測点では decade_slope の 0 は未計算を表す。L は最終後悔のユークリッド長の重み付き和、last_boundary は観測直前までで最後にゼロ成分が現れた回。有限区間での L の傾きを漸近ギャップ指数とは扱わない。

## Bridge.lean と縮約の検査

- 付録 C と group_check.py に縮約の導出と 15 行列の有理数検算を加えた。
- Bridge.lean の balance は増分の二つの比較と有界な差分からの長さ比較。logEnvelope は補題4の大域エネルギーの上下評価を仮定した対数上界。polynomial は Check の barrier と growth を接続し、局所評価と再入下界を仮定した長さの発散を示す。
- positive_from_drift は補題6で $U=L^{-1/4}$ がゼロへ向かい後続項の2倍以下であること、補正項の消失、差分誤差の上界を仮定し、Global の positive_limit に明示的な望遠和上界を供給する。endpoint は線形・一様平均の重み条件と有限時刻のギャップ上界、または非一様内部均衡のべき上界という分岐から 5/7 の極限へ接続する。解析的な仮定を実軌道から導く過程の完全形式化は未了。

## Links.lean と切り上げの検査

- 補題4の式 (19) は切り上げ後の状態を使用。第3回の取り違えを clip_test.py で検出する。式 (19) の代数部分は Check.lean の energy_step。これは補題2の非切り上げ時の有理式を代入する許可を与えない。
- Links.lean の clipSpan は2成分が独立に切り上げられる更新の成分差を、射影前の各増分の差の部分和の最大値で抑える。preBound は matrixShift と shift_cost を接続する。fixedBounded はさらに最大を取る行動対と一様な後悔上界、重みの条件を仮定し、更新前の平均で 5/7 の極限を導く。
- tangentStep は非負の平方根を変数とした接線評価、ratioUpdate はノルム比の更新、uniqueTail は均衡における行列方程式の成分形から等分を導く。thirdClip はクリップ前後を取り違えた差の式の正値性を扱う。実軌道とこの式の同定は別途 clip_test.py と付録Bを参照。

## 第5稿を読む際の補足

- **要旨**　正方行列の構成が対象とするのは各固定次元 $n ≥ 2$ である。2次元は定理3、3次元以上は定理4が扱う。1次元では常にギャップがゼロになる。
- **系2**　上限が 0.72 未満となるのは、記した区間での関数 $h(a)/(1-a)$ である。直前に記した微分の符号は、上限を評価する位置を決めるために用いる。[形式化した評価](../lean-2x2/src/TwoOpen.lean#L6-L23)も参照。
- **検証範囲**　PDF の執筆後に定理1〜4と系1〜3の結論を形式証明した。[現在の検証範囲](../lean-2x2/scope.md)には、固定反例、全2×2の上界と鋭さ、高次元の下界が含まれる。
