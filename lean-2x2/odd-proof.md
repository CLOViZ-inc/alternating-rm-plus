# 定理4の奇数次元を含む証明

## 結論と量化

第6稿第12節の定理4を [Two.allDimensions](src/OddFinal.lean) で証明した。行動数 $n≥3$ と $ε>0$ を固定すると、両平均で

$$
\lim_{T\to\infty} T^{5/7+ε}G_T=+\infty
$$

を満たし、唯一の均衡が完全混合である有理 $n×n$ 行列が存在する。行列を選んだ後に平均の種類と時刻を量化する。この順序は [checkDimensions](Statements.lean) に展開した。

[Two.allNontrivial](src/OddFinal.lean) は $n≥2$ について原稿の一対多の構成だけで同じ結論を得る。$n=2$ は第6稿の定理3とも重なる。$n=3$ を含むが、別の3行3列整数行列の平方根下界とは結論も証明も異なる。本定理から高次元一般の上界や最悪指数は決まらない。

## 1　後ろの群の個数を残す

$m=n-1≥1$ とし、$k>4$ を自然数とする。$a=1/(1+m)$、$b=a(1-1/k)$。第1行動と残りの $m$ 行動を区別する。後者の同じ成分を一つだけ記録して $p=(p_1,p_0)$ と書く。$L=p_1+mp_0$ とし、第1行動の確率は $L>0$ なら $x=p_1/L$、それ以外では $x=a$ である。列も同様。更新のスカラーを $w$ とすると

$$
q_1=[p_1+(1-x)w]_+,\qquad q_0=[p_0-xw]_+.
$$

行では $w=Y-b$、列では $w=a-X'$ を使う。プライムは今回の更新後である。行列の群内射影、均衡の一意性、各手の後悔とギャップの縮約は [TwoSupport](src/TwoSupport.lean)、[TwoGroupRun](src/TwoGroupRun.lean)、[TwoDimension](src/TwoDimension.lean) が証明する。$m>1$ で初手の後悔を直ちに2行動の座標へ移すと負成分が生じることも [firstAxis](src/TwoRotation.lean) で証明済みである。

## 2　変換前の大域収束

この節では式を簡単にするため、原稿のノルムの $\sqrt m$ 倍を使う。

$$
F(x)=mx^2+(1-x)^2,\quad s(x)=\sqrt{F(x)},\quad c_m^*(x)=s(x)F(x),\quad
R=\sqrt{mp_1^2+m^2p_0^2}=L s(x).
$$

列の長さを $S$ とする。$x'$ は $q$ の第1確率である。[moveM](src/WGeom.lean) は切り上げを含めて

$$
0≤R'-R≤4m\,w(x'-x),\qquad
0≤w(x'-x)≤4m(R'-R),\qquad
2R(R'-R)≤mF(x)w^2
$$

を示す。展開の鍵は、$L'=q_1+mq_0$ として $mL'w(x'-x)=mq_1(q_1-p_1)+m^2q_0(q_0-p_0)$ である。更新前の $p$ との重み付き内積は非負、更新後の $q$ との内積には切り上げ誤差が残らない。$R'=0$ の場合も別に扱った。

[compareM](src/WPath.lean) は $(X-a)(Y-b)$ の差分を使い、$R≤(4m)^2S+8m$ と対称式を得る。有界なら各後悔の二乗長の差がゼロに収束する。各純粋行動の利得差をその平方根で抑え、[smallReach](src/WPath.lean) で $X→a,Y→b$ を得る。非有界なら両者は発散し、最終的に $R≤BS,S≤BR$ である。ここで $B=(4m)^2+8m$。

### 発散する場合の補正

$U=X-a,V=Y-b$、$D_a(p)=s(a)R/m-a p_1-(1-a)p_0$ と置く。$P,Q$ は両者の後悔である。$\tau(x)=s(x)((m+1)x-1)/2$ とすると $\tau(a)=0$。次の量を追う。

$$
H=D_a(P)+D_b(Q)+UV/2+\tau(b)\,(R/S)\,J_a(X).
$$

$J_a$ は密度 $(x-a)^2/c_m^*(x)$ に対し、増分が密度と確率増分の積に二次の誤差で一致する関数である。[WPrim](src/WPrim.lean) では密度に一次関数を加えて単調にし、有限分割の下和の上限を使う。テイラー評価と有界性をこの構成から証明する。切り上げの二成分の余剰の和を $E$ とすると、[sweepM](src/WSweep.lean) は

$$
|R(x'-x)-c_m^*(x)w|≤4m^3(R'-R)+m^2 E,\qquad
R(x'-x)^2≤4m^3(R'-R)
$$

を与える。[shiftedM](src/WEnergy.lean) では $R/S$ の変化と、$X$ を $X'$ に置き換える際の交差項も評価する。[pairM](src/WDrift.lean) で補正の差分が列側の一次の項を相殺する。切り上げ余剰の寄与は、射影が生む負の項と $\min(a,1-a,b,1-b)>0$ で吸収する。

任意の $f>0$ に対し、[driftM](src/WDrift.lean) は十分先で $\Delta H≤2f\Delta(R+S)$ を示す。このため $H≤2f(R+S)+C_f$。補正項は有界であり、[lossBoundM](src/WReach.lean) は $R(X-a)^2≤2m^3D_a(P)$ と列側の対応式を与える。両ノルムの比較を使い、$f$ を任意に小さく選べば [bigReach と approachM](src/WReach.lean) が従う。ここまでに収束速度や切り上げの停止は仮定していない。

## 3　十分先からの厳密な変換

[TwoRotation](src/TwoRotation.lean) の記号で $u=(1+m)/(2m)$ とおく。

$$
\rho(x)=\tfrac12+\frac{(1+m)x-1}{2\sqrt m},\qquad
\mathcal R(p)=\tfrac u2\big(L+\sqrt m(p_1-p_0),\ L-\sqrt m(p_1-p_0)\big).
$$

$\rho(a)=1/2$、$\rho(b)=1/2-1/(2k\sqrt m)$ はともに内部である。収束により、元の更新後の二成分と変換後の二成分は十分先で厳密に正となる。そこで初めて切り上げのない恒等式が使える。列側も行側の更新後の確率を参照して更新することを [pairSteps と eventualPair](src/TwoRotation.lean) が保存する。

[WConnect](src/WConnect.lean) では原稿のノルム $N_m(p)=\sqrt{p_1^2+mp_0^2}$ に戻す。$c_m(x)=m(x^2+(1-x)^2/m)^{3/2}$、$c(z)=(z^2+(1-z)^2)^{3/2}$ と書くと、$\lambda=u\sqrt{(1+m)/2}>0$ に対し

$$
\|\mathcal R(p)\|_2=\lambda N_m(p),\qquad c(\rho(x))=\lambda c_m(x).
$$

したがって入口条件 (N) の両辺は同じ倍率 $\lambda^2$ で変化する。[entry](src/TwoWeighted.lean) とノルムの単調性により十分先で常に成立する。また両戦略が同時に均衡となったなら、列、行の順に一手ずつ戻して初期戦略も均衡になる。これは $b<a$ に反する。これが [avoid](src/WConnect.lean) の役割である。

## 4　途中からの再開と量化の消去

[RestartBase](src/RestartBase.lean) の Seed は非負の初期後悔をデータとして持つ。ノルム比較の定数は初期長を含め、停止を排除する条件は初期戦略で書き直した。四次解析までをこの設定で再証明し、[Restart.asymptotic](src/RestartFinal.lean) を得た。元ゲームの初期条件を変更する自由はない。[onTail](src/OddFinal.lean) が実軌道の十分先の一点から Seed を具体的に作り、その後の全手の後悔列の一致を帰納法で証明する。[untranslated](src/WConnect.lean) は有限の時間移動を取り除く。

$\rho(a),\rho(b)$ を代入した指数は $d=1/(7/2+1/(mk^2))$ となる。列の変換後のノルムの漸近式から [massFromRotated](src/TwoRotation.lean) が

$$
Y_t→b,\qquad \frac{Q_{t,1}+mQ_{t,0}}{t^d}→C>0
$$

を導く。前版で条件として残っていたこの極限は [checkColumn](Statements.lean) で入口の仮定も外して照合できる。

[TwoExit](src/TwoExit.lean) が列後悔の差を更新前の行戦略の累積偏差へ移し、Abel変換で線形平均も扱う。[fromColumn](src/TwoBoundary.lean) は $1-d<5/7+ε$ となる $k$ を選ぶ。この $k$ は時刻と平均の種類に依存しない。[OddFinal](src/OddFinal.lean) の oddColumn、singleLower、allDimensions、allNontrivial が証明の終点である。
