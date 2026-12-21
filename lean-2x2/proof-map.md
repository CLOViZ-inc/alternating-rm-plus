# 第5稿と形式化の対応

## 対象を固定する

ゲームは Bool → Bool → ℝ で、true が第1行動である。Lean の時刻0は第1回の更新前を表し、時刻 n の状態は n 回の更新後を表す。[Orbit.state](src/Orbit.lean) は両者をゼロで初期化し、成分和がゼロのとき一様戦略に戻る。行更新直後の戦略を列更新に使う。Orbit.gap は両者とも各回の更新前の戦略を集計し、純粋行動対上の最大値を双対ギャップとする。Orbit.wt false は 1、Orbit.wt true は t+1。2×2の主定理の証明に高次元の結果は使っていない。

## 無条件に検証した経路

| 箇所 | ファイル | 検証内容と境界 |
|---|---|---|
| 第1–3節 | [TwoBase](src/TwoBase.lean) | p_step と q_step が行列からの更新を二成分表示に変換する。progress は切り上げと後悔ゼロを含む。 |
| 補題1・7 | [TwoBalance](src/TwoBalance.lean) | 各利得の絶対値和を B とし、任意時刻で $R≤16S+8B$ と対称式。非有界なら両者は発散。積が有界なら両平均の $O_A(1/T)$。 |
| 第11節 | [TwoCases](src/TwoCases.lean) | 片側に弱支配行動が存在する全場合、同率、一様均衡、条件 (N) 未到達を処理。弱支配側はゼロ初期化から劣る行動の後悔が常にゼロであることを利用した。 |
| 標準化 | [TwoScale](src/TwoScale.lean) ・ [TwoReduce](src/TwoReduce.lean) | 行入替・正倍率・定数加算に対する全時刻の状態と平均ギャップの同変性。内部型は標準形に還元。upperIff は必要十分な残りのケースを示す。 |
| 系1・定理3の入口 | [TwoEntry](src/TwoEntry.lean) | 固定行列で更新3回後の両後悔を厳密に計算。有理族は任意の自然数 m > 4 で更新2回後に (N) を満たす。有理成分を明示した。 |
| 補題2・4 | [TwoEnergy](src/TwoEnergy.lean) | エネルギーの差分に実際の切り上げ費用を入れた恒等式と、行列式による誤差の両側評価。長時間上界は以下の TwoLogGrowth で得る。 |
| 第3–5節 | [TwoStrict](src/TwoStrict.lean) ・ [TwoPolynomial](src/TwoPolynomial.lean) | 非一様内部均衡への有限到達を排除。全手で $0<ΔL≤8$。(N) 以後の三次補正の分母の一様正値性、三次主要部の厳密な相殺。 |
| 第7–8節 | [TwoResidual](src/TwoResidual.lean) | 四次の主項を消す角度方向の恒等式を実座標に代入。誤差4項への正確な分解。今回は符号付きの和を直接評価した。 |

ノルムの比較は原稿と異なる定数の粗い評価である。原稿の弱支配時の有限時間固定と線形平均の $O_A(1/T^2)$ も後段で別に検証した。

## 条件 (N) からの発散

以下の経路では発散する領域の剰余評価を使わない。とくに `Two.Checks`、`Two.DriftLaw`、`Two.NormalLaw` の証明を前提にしていない。

### 1　条件 (N) に達した後のノルム

標準形で $0<a,b<1$、少なくとも一方が $1/2$ と異なるとする。条件 (N) はある時刻で両ノルムが正かつ $c_a c_b < 3RS$ であることを表す。この条件に達しても両ノルムが有界だと仮定して矛盾を導く。

- [TwoBounded](src/TwoBounded.lean) の boundedStrategy と stops で、増分が消失し、戦略が均衡に収束し、切り上げが最終的に止まる。boundedCoord で $p,q$ は有限な正の極限をもち、極限で $k^2<3$。
- [TwoCoercive](src/TwoCoercive.lean) と [TwoBarrier](src/TwoBarrier.lean) の compactEnergy で $0<r^2/32\le J\le 2r^2$ が十分大きな全時刻で成立し、$J\to0$。ここで $r^2$ は Two.radius2。
- [TwoOrder](src/TwoOrder.lean) の O は指定した列のべきによる絶対値の最終的上界である。Near は同次数の二列の差をさらに一次小さく抑える。[TwoMove](src/TwoMove.lean) の stepExact では実際の切り上げなしの1人分の更新に対して、$w$ を利得差とし、$\Delta R=f(x)w^2/(R'+R)$ と $\Delta x=f(x)s(x')w/R'$ を導く。$s(x)=\sqrt{f(x)}$。
- [TwoLoss](src/TwoLoss.lean) の lossExact と Move.lossO で $s_a\Delta R-w\Delta x/2+(\mu_a/2)p^2(x'-a)w^2=O(r^4)$ を示す。列側には列の更新で実際に使う $w=-(x'-a)$ を代入する。
- [TwoBox](src/TwoBox.lean) と [TwoTransport](src/TwoTransport.lean) で次の座標と係数を凍結写像と比較する。近似に伴う三次式の誤差は $O(r^4)$。有限の $k$ での相殺を使い、[TwoFourth](src/TwoFourth.lean) の Box.fourth で $|\Delta J|=O(r^4)$。
- [TwoDiverge](src/TwoDiverge.lean) の Box.control は $r^2\le K\Delta L$ を与える。従って $J-J'\le C J\Delta L$。barrierZero を適用すると、$\log J+2CL$ が最終的に下から有界になり、$L$ が有界で $J\to0$ という帰結に矛盾する。escape と growth で $R,S,L$ の発散を得る。**この背理法の中の4次評価はノルムが発散する場合に転用できない。**

### 2　局所解析を使う前に最終反復の収束を示す

以下の `Far a b` が持つ情報は `OpenPair a b` と `N (normal a b) a b` のみである。前者は両確率が開区間 (0,1) に属し少なくとも一方が 1/2 でないという条件である。後者の時刻は存在量化されている。ノルムの発散は上の背理法の帰結である。

- [TwoPrimitive](src/TwoPrimitive.lean) は $D_a(x)=(x-a)^2/c(x)$ に対して $D_a(x)+72x$ が単調になることを使う。有限分割の和の上限から二次式を差し引き、原始関数の代用となる `prim` を構成する。必要な事実は絶対値の上界 112 と、一次近似の誤差が $108(y-x)^2$ 以下であること。積分の値を外部入力しない。
- [TwoClip](src/TwoClip.lean) では更新前後の長さを $R,T$、第1確率を $x,y$、切り上げた量の和を $E$ とする。$|R(y-x)-c(x)w|≤4(T-R)+E$ と $R(y-x)^2≤4(T-R)$ を同時に扱う。
- [TwoDriftGlobal](src/TwoDriftGlobal.lean) と [TwoGlobalStep](src/TwoGlobalStep.lean) は上記の原始関数と長さの比を用いて $H$ を補正する。両側の切り上げ費用を最小均衡確率で吸収する。十分遅い時刻で補正の絶対値は 4480 以下で、補正後の増分は $3000Δ(R+S)(1/R+1/S)$ 以下。
- [TwoLogGrowth](src/TwoLogGrowth.lean) の `Far.logStepBound` は増分を $504000Δ\log L$ で上から抑える。和を取ると `Far.logGrowth` の $L(U^2+V^2)≤K(1+\log L)$ が従う。ここで $U=x-a,V=y-b$。従って $U,V=O(L^{-1/4})$ で、`Far.actual` が最終反復の収束を与える。ここで初めて `Tail` が使える。内部均衡なので `stops` により切り上げが最終的に止まる。

### 3　四次項と対数増分

[TwoTail](src/TwoTail.lean) の `Tail.split` では利得の差分を用いて長さの寄与がそれぞれ $L/2$ と漸近同値であることを示す。[TwoShape](src/TwoShape.lean) の `Tail.relativeJ` は $J/r^2→1/2$、[TwoRate](src/TwoRate.lean) は $ΔL/(k^2r^2)→1/2$ を与える。以下は $R,S$ が発散する実軌道上の議論である。

1. [TwoJets](src/TwoJets.lean) の `C0` と `Jet` は列の有界性、比較列との差、差分を尺度で割った列の近似を管理する。[TwoFrame](src/TwoFrame.lean) と [TwoOrbitScale](src/TwoOrbitScale.lean) で $u=U/p,v=V/q$, $r^2=u^2+v^2$, $ξ=u/r,η=v/r$, $k=pq$, $s=pr$, $τ=(ks)^2$, $e=L^{-1/4}$ とする。$r,p,q,k,τ$ は十分遅い時刻で正である。単独の座標 $ξ,η$ で割る必要はない。
2. [TwoScalar](src/TwoScalar.lean) と [TwoFactors](src/TwoFactors.lean) で1人分の正確な増分と更新による尺度の変化を両側に適用する。[TwoPolyJet](src/TwoPolyJet.lean)、[TwoTransverse](src/TwoTransverse.lean)、[TwoLift](src/TwoLift.lean) は三次式と角度補正の係数の変動を含めて差分を評価する。
3. [TwoFourthLive](src/TwoFourthLive.lean) の `Far.fourthJ` は $ΔJ/(τr^2)=dH+dB+O(e)$ を与える。有限の $k$ において凍結写像に伴う三次項を厳密に相殺してから近似する。$dH,dB$ は TwoTransverse の定義であり、局所エネルギー単独の差分をそれぞれ割って極限を取ったものではない。
4. [TwoJRate](src/TwoJRate.lean) で $J/r^2=1/2+O(e)$ を示し、対数差分を両側から挟む。[TwoProof](src/TwoProof.lean) の `identZ` で $ξ^2+η^2=1$ を使い先頭項を消す。$Z=\log J+α_a\log R+α_b\log S-\mathrm{angle}$ について $ΔZ/τ=O(e)$。さらに $ΔL/(Lτ)→1/(4s_ac_a)>0$ を示し、`Far.tickLog` で $τ≤CΔ\log L$ を得る。
5. 従って `Far.signed` と `Two.targetProof` が $|ΔZ|≤C L^{-1/4}Δ\log L$ を与える。[TwoTarget](src/TwoTarget.lean) と [Bridge](src/Bridge.lean) により $Z$ は有限な実数 $z$ に収束する。角度補正はゼロに収束するので $J R^{α_a} S^{α_b}→\exp z>0$。先頭定数の正値性は軌道から導いた。

### 4　ギャップへ戻す

- [TwoDrift](src/TwoDrift.lean)、[TwoJoin](src/TwoJoin.lean) と [TwoExact](src/TwoExact.lean) の `Far.regime` が $R,S$ の正定数倍の成長則を与える。`Far.radiusLimit` は $t^{δγ}r^2$ の正の極限を与える。長さの比の上下界で楕円の重みを抑え、`Far.lastRate` が $t^{δ(1+γ)/2}$ 倍した最終反復のギャップを二つの正定数の間に挟む。
- [TwoRead](src/TwoRead.lean)、[TwoAbel](src/TwoAbel.lean)、[TwoGap](src/TwoGap.lean) は後悔成分差、部分和、重み付き和、最適応答の順に極限を移す。[TwoTheorem](src/TwoTheorem.lean) で弱支配・退化を含め全ゲームを扱い、[TwoProof](src/TwoProof.lean) が各前提を満たす。`Two.sharpBoth` の有理行列は平均の種類を量化する前に選ばれる。
- [TwoOpen](src/TwoOpen.lean) は原稿の小数を厳密な有理数として扱い、微分に代えて区間上で係数が正となる六次多項式を使う。[TwoMotion](src/TwoMotion.lean) は長さが増えない手も許す差分比較を行い、確率の移動量の二乗和を $\log T$ で割った極限を与える。
- [TwoDelay](src/TwoDelay.lean) では行と列で独立に前後の採用時点を選ぶ。線形重みは $\max(t+1-k,0)$ で、任意の固定実数 $k$ を許す。有限個の初項を分離し、分子と分母を別々に正規化する。一様平均では $k$ は無視する。
- [TwoPaper](src/TwoPaper.lean) の `shiftedCertificate` は有限の任意行列のシフト平均を扱う。`blindCFR` は相手の選択を観測できない二段のゲームを直接記述し、反実仮想価値から毎手の後悔を構成する。`cfrState` は全時刻の状態の一致、`cfrCounter` は固定反例における定数および $T G_T→∞$ を与える。
### 5　弱支配と反例集合の詳細

[TwoFinite](src/TwoFinite.lean) の `faceFrozen` は、利得差が符号を変えないとき、初期値ゼロから劣る行動の後悔がずっとゼロであることを用いる。両方ゼロが続く場合も許す。もう一方は相手の固定後に利得差が一定になる。差がゼロなら停止し、厳密なら良い行動の後悔が正になった後、その混合確率には正の下限がある。悪い行動の後悔がゼロにならないと、一定以上の減少幅が永久に続くことになり矛盾する。`endState`、`stableGap` で有限停止と均衡を得る。停止後の各純粋行動対の寄与は非正なので、線形加重ギャップの分子は先頭有限区間の最大値で抑えられる。これが `fasterLinear` である。

[TwoRegion](src/TwoRegion.lean) は $k=A_{11}-A_{12}-A_{21}+A_{22}>0$、$a=(A_{22}-A_{21})/k$、$b=(A_{22}-A_{12})/k$ としたとき、$0.19<a<0.505$、$0.245<b<0.5$ を満たす行列の集合を扱う。分母を払って開半空間の交差とし、固定反例を含むことも示した。`regionFamily` は $a=b=2/(t+3),1<t≤4$ を覆う。`regionLaw` では正の利得倍率を先頭定数に含める。

### 6　定理4の分解

[TwoBlocks](src/TwoBlocks.lean) と [TwoSupport](src/TwoSupport.lean) の構成は、二つの非空な群をもつ有限集合 $I$ と、各行動を群に写す $g$ を使う。$m_u$ を群 $u$ の個数とし、2×2行列を $A$ とする。

$$
B_{ij}=A_{g(i),g(j)}+1_{i=j}-1_{g(i)=g(j)}/m_{g(i)}.
$$

- `FullUnique` は正規化された非負の両戦略、純粋行動への逸脱が有利にならない二組の不等式、両者の全成分の厳密な正値、他の任意の鞍点との一致を要求する。群内の射影を加えたので、同一行動をそのまま複製した場合の非一意性を回避できる。`Blocks.unique` の仮定は $0<a,b<1$ のみで、群の大きさは任意である。
- [TwoGroupRun](src/TwoGroupRun.lean) の `Blocks.stateEq` は初期時刻を含めた全手の後悔の一致を証明する。群内では共通の後悔を保ち、読み出しは群の個数を掛けてから正規化する。後悔ゼロでは全行動一様が群サイズに比例した確率になる。`Blocks.gapEq` は任意の重みと有限時刻に対するギャップの厳密な一致である。
- [TwoDimension](src/TwoDimension.lean) の `evenLower` では、二群の個数が等しいので個数が約分でき、通常の2×2に完全に戻る。任意の正の自然数 $m$ に対し、行動集合を $\mathrm{Bool}×\mathrm{Fin}(m)$ として濃度 $2m$ を証明した。固定有理行列、完全混合で一意な均衡、両平均での発散まで追加の解析仮定はない。これは原稿の第12節の存在主張を偶数次元で別構成により証明したものである。
- 原稿どおりの一対多の群は `singleBlocks` である。行動集合は $\mathrm{Option}(\mathrm{Fin}(m))$、濃度は $m+1$。[TwoWeighted](src/TwoWeighted.lean) で全手の二成分更新、初めの二回、$a=1/(1+m)$、$3a/4≤b<a$ なら (N) が成立することを証明した。
- [TwoExit](src/TwoExit.lean) は列の確率と列の後悔成分和だけを入力にしている。列の第1確率が $b$ に収束し、列の成分和を $T^d$ で割った極限が $C>0$ なら、列の切り上げが最終的に止まり、更新後の行の第1確率の累積偏差を $T^d$ で割った極限は $C((1-b)/m-b)>0$。更新前への変更は有界な端点差しか生じない。Abel 変換後、一つの純粋応答の寄与で両平均を下から評価する。
- [TwoBoundary](src/TwoBoundary.lean) の fromColumn と dimensions に必要な極限を [OddFinal](src/OddFinal.lean) で証明した。前者に与える oddColumn はすべての正の群サイズに使える。後者の偶数次元の分岐は既存の evenLower を使う。新規部分の数式と証明順序は [定理4の詳細](odd-proof.md) にまとめた。
