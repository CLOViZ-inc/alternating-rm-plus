# 交互更新 RM+ の鋭い収束指数　Lean 4 形式証明 F

[English](README.md)

第6稿の **定理1〜4と系1〜3の数学的結論** を証明した。定理4は奇数を含む全 $n≥3$ を扱う。証明ソースは v0.2 と共通である。入口は [OddFinal.lean](src/OddFinal.lean) である。依存先の TwoMain は2行2列と偶数次元までの証明および条件付きの補題を保持する。

**定理4の量化**　任意の $n≥3$ と $ε>0$ について、完全混合の均衡が一意で、一様平均・線形平均のどちらでも $T^{5/7+ε}G_T→+∞$ となる固定有理 $n×n$ 行列が存在する。行列は $n,ε$ に依存してよい。定理4は高次元の下界である。任意次元での最良指数の決定や、別稿の3行3列ゲームの平方根下界は検証範囲外である。

[奇数次元の証明を読む](odd-proof.md) ｜ [定理4の型を照合する](Statements.lean) ｜ [検証記録](verification.md)

| 結論 | Lean での入口 |
|---|---|
| 任意の固定実2×2行列で、一様・線形とも $T^{5/7}G_T→0$ | [Two.everyGame](src/TwoProof.lean) |
| 任意の $ε>0$ ごとに、同じ固定有理行列で両平均の $T^{5/7+ε}G_T→∞$ | [Two.sharpBoth](src/TwoProof.lean) |
| $A=((9,-3),(-3,1))/16$ では $T^{3/4}G_T$ の極限が順に $C,2C/5$。$C>0$ | [Two.fixedBoth](src/TwoProof.lean) |
| 内部非一様・条件 (N) の下での正確な漸近式。固定遅延と平均の時点変更を含む | [Two.result](src/TwoProof.lean) ・ [Two.Far.recorded](src/TwoDelay.lean) |
| 最終反復の収束とギャップの両側オーダー | [Two.Far.regime と Two.Far.lastRate](src/TwoExact.lean) |
| 開矩形での入口と両平均の率、移動量二乗和の先頭係数 | [Two.openFamily](src/TwoOpen.lean) ・ [Two.Far.movementLaw](src/TwoMotion.lean) |
| 任意有限行列のシフト平均上界と、二段の不完全情報ゲームにおける通常の交互更新 CFR+ の反例 | [Two.shiftedCertificate と Two.cfrCounter](src/TwoPaper.lean) |
| 非内部型の有限停止と線形平均の二次上界、行列空間での開性 | [Two.fasterLinear](src/TwoFinite.lean) ・ [Two.regionOpen](src/TwoRegion.lean) |
| 定理4の偶数次元すべて | [Two.evenLower](src/TwoDimension.lean) |
| 重み付きの大域収束、十分先での2行動への変換、列の漸近式 | [approachM](src/WReach.lean) ・ [eventualPair](src/TwoRotation.lean) ・ [oddColumn](src/OddFinal.lean) |
| 定理4の全次元、一対多の構成で $n≥2$ に拡張 | [Two.allDimensions と Two.allNontrivial](src/OddFinal.lean) |

[証明の対応表](proof-map.md) ｜ [証明範囲と限界](scope.md) ｜ [公理依存一覧](axioms.txt) ｜ [ビルド記録](build.log) ｜ [型の照合と負例](smoke.log)

### 読み方

[Orbit.state](src/Orbit.lean) が再帰の定義である。行先行、後悔ゼロ時は一様、負の成分はゼロで切り上げる。Lean の時刻0が原稿の第1手の直前で、`true` が第1行動。`Two.Gap A false T` は両側更新前の一様平均、`true` は重み $1,2,…,T$ の線形平均である。上界の時間極限は各固定行列ごとに取る。異なる行列で共通の開始時刻は主張しない。

[OddFinal](src/OddFinal.lean) を import するとすべての証明を利用できる。依存先には以前の条件付き補題も残している。全体の判定には次の証明項と型を使う。

~~~lean
import OddFinal
#print Two.Target
#check Two.targetProof
#print Two.NormalLaw
#print Two.Sharp
#print Two.QuarterLaw
#check Two.result
#check Two.everyGame
#check Two.Far.lastRate
#check Two.Far.recorded
#check Two.Far.movementLaw
#check Two.endState
#check Two.regionLaw
#print Two.DimensionLower
#print Two.FullUnique
#check Two.evenLower
#print Two.Weighted.Attained
#print Two.Weighted.ColumnLaw
#check Two.Weighted.approachM
#check Restart.asymptotic
#check Two.Weighted.oddColumn
#check Two.allDimensions
#check Two.allNontrivial
#print axioms Two.allDimensions
#print axioms Two.result
#print axioms Two.cfrCounter
~~~

## 再現方法

Lean 4.19.0、mathlib v4.19.0（コミット c44e0c8ee63ca166450922a373c7409c5d26b00b）、Python 3.10 以上、git を用いる。検査には mathlib の必要なモジュールと依存パッケージのビルド済み環境が必要である。配布物に第三者ライブラリは含めていない。検証スクリプトはネットワークに接続しない。

展開したディレクトリに移動する。MATHLIB と LEAN は手元の該当するディレクトリと実行ファイルを指定する。出力先には未使用の名前を指定する。

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B build.py --mathlib "$MATHLIB" --lean "$LEAN" ../rm2-build
cmp axioms.txt ../rm2-build/AuditPrint.log
python3 -B smoke.py --mathlib "$MATHLIB" --lean "$LEAN" ../rm2-build
~~~

[build.py](build.py) は mathlib のビルド済み部分を読み取り、この資料のファイルを依存順にシングルスレッドで再コンパイルする。古いプロジェクトの .olean は読み込まない。新しいビルド先に定理・補題ごとの公理依存を表示する AuditPrint.lean を生成し、全件が期待した名前と順序で出力され、許可した標準公理の範囲に収まることを検査する。Python の最適化時は検査前に停止する。参照ログを成功の代用にしない。

[smoke.py](smoke.py) は基本のギャップなどから13の型を別に記述して証明項と照合する。重み、固定行列、指数、係数比、行動数、後悔の多重度を変えた型には同じ証明項が適用できないことも検査する。この拒否は変更先の命題の真偽を判定しない。さらに Python 最適化、ファイル改変、未証明項の混入を使い捨てコピーで検査する。出力先の親ディレクトリへの書き込み権限が必要である。

対象の Lean 証明ソースは97本。検査対象は名前付きの theorem と lemma の1,186件であり、条件付き補題も含む。個々の型と、公理依存の両方を確認する。検証環境の Lean カーネル、既存の mathlib 環境、型と数学的な意味の対応は信頼の前提になる。
