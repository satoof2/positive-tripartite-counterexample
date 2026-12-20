# 三角形分解の単一欠陥連結性

**ラテン方陣から正の二次周辺和をもつ三次元分割表の反例へ**

[English PDF](paper-tripartite/main-en.pdf) · [English LaTeX source](paper-tripartite/main-en.tex) · [日本語 PDF](paper-tripartite/main.pdf) · [日本語 LaTeX 原稿](paper-tripartite/main.tex)

完全3部グラフの各辺を指定回数ずつ覆う二つの三角形分解を、四つの三角形を別の四つに交換する操作で結べるだろうか。途中で高々一つの三角形に係数 −1 を許すとき、同じ辺多重度をもつすべての非負な分解が互いに移り合える性質を**単一欠陥連結性**と呼ぶ。

ラテン方陣、Cameron のデザイン、三次元分割表をこの枠組みで比較する。三部の大きさが等しく全辺の多重度が共通なら、その値がどの正整数でも一つの欠陥で足りる。ところが、同じグラフで辺ごとに多重度を変えると、すべて正でも連結性は失われ得る。

## 主定理とその動機 — 三次元分割表の単一欠陥連結性

観測表と同じ周辺和をもつ表をすべて列挙できないとき、条件付き分布から標本を抽出するために、少数のセルを更新するマルコフ連鎖を使いたい。途中で負の値を許して非負表に戻ったときに標本を記録する方法では、どの表にも到達できることが必要になる。

三次元分割表の二添字を固定して残りを足した値を二次周辺和と呼ぶ。各軸から二添字ずつ選び、2 × 2 × 2 の八セルに交互に ±1 を加える基本移動は、三方向の二次周辺和を保つ。

負のセルが一つなら、その位置を使って次の一手でそこに 1 を足す候補を直接提案できる。では、この制限で全候補を探索できるだろうか。

**問題**　周辺和の全成分が正なら、同じ周辺和をもつ任意の二つの非負整数表を、途中で高々一つのセルにだけ −1 を許す基本移動列で結べるか。

**定理1**　答えは否定的である。**24 × 24 × 36** の反例では、どの経路も負の成分の絶対値の和（総赤字）が2以上の中間表を通る。三軸を同じ大きさに揃えた **72 × 72 × 72** の反例も得られる。

## Jacobson と Matthews の結果

ラテン方陣は、各行・各列に各記号が一度ずつ現れる正方形の配列である。二行二列を選び、一方の対角の二マスでは記号 a を一つ引いて b を足し、他方では逆にする。Jacobson と Matthews は、途中で配列全体の一か所だけ、ある記号の個数が −1 になることを許せば、任意の二つのラテン方陣をこの操作で結べることを示した。

## 三角形分解という共通の枠組み

三つの頂点集合の間にすべての辺を引き、各集合の中には辺を引かない。これが完全3部グラフであり、三角形は各部から一点ずつを使う。各辺の被覆回数を指定し、どの辺も指定回数だけ覆うように三角形を重複を許して選ぶことを**三角形分解**という。

各部から二点ずつ選び、辺の被覆回数を保つように四つの三角形を一回ずつ減らし、残る四つを一回ずつ増やす操作を交換と呼ぶ。

### ラテン方陣の帰着

例えばラテン方陣のマス $(i,j)$ に記号 $k$ を書くたびに、行・列・記号の三頂点を結ぶ三角形を選ぶ。三種類の辺を一度ずつ覆う条件には、それぞれ別の役割がある。

| 一度だけ覆う辺 | ラテン方陣での意味 |
|---|---|
| 行と列 | 各マスに記号が一つ入る |
| 行と記号 | 各行に各記号が一度現れる |
| 列と記号 | 各列に各記号が一度現れる |

逆に、行と列を結ぶ辺を含む唯一の三角形から第三頂点を読めば、元の記号が復元できる。二行二列の書き換えは四つの三角形を減らし四つを増やす交換であり、負の記号一つは負の三角形一つに対応する。

従って Jacobson と Matthews の定理は、**全辺を一度ずつ覆う任意の二つの分解は、途中で一つまで負の三角形を許す交換で結べる**と読める。

### 三次元分割表の帰着

一般に三角形 $(i,j,k)$ の使用回数を $X_{ijk}$ とすると、辺 $(i,j)$ の被覆回数は $\sum_k X_{ijk}$ となる。他の二種類も同様に数えれば、辺多重度と三方向の二次周辺和が対応する。逆に非負整数表があれば、各三角形をその成分の回数だけ選んで分解を復元できる。

**経路も対応する。** 各部で二点ずつ選ぶと、八つの三角形のうち各辺を含むものは二つずつある。一つを減らせば、その三辺を覆うもう一つずつを増やす必要がある。一頂点を替えるたびに符号が反転するので、これは三次元表の 2 × 2 × 2 基本移動になる。三角形の係数はそのまま表の成分だから、途中で許す一つの −1 も一致する。[論文第1.4・1.5節](paper-tripartite/main.pdf#page=3)で両方向を示す。

従って定理1は、**各辺の被覆回数を正に指定しても、一つの負の三角形だけでは結べない二つの分解が存在する**ことを示す。

## Cameron の結果と三角形分解への帰着

[Cameron の論文第5節](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/gendesdm.pdf#page=11)では、同じ大きさの三集合から一点ずつ取った三つ組をブロックと呼ぶ場合を扱っている。異なる集合の二点がどの対も共通の正整数 λ 回ずつブロックに含まれるように、重複を許してブロックを選ぶ。Cameron はこの型 (1,1,1) について、負のブロックを同時に一つまで許す交換で任意の二つの選び方を結べることの証明概略を与えた。

ブロックを三角形に、異なる集合から取った点の対を辺に置き換えると、対の出現回数が辺の被覆回数になる。逆に各三角形の頂点を部の順に読めば元のブロックが戻る。交換も負の係数もそのまま対応するので、**全辺を共通の正整数 λ 回ずつ覆う場合にも単一欠陥連結性が成立する**。

## 三つの問題の比較

上三行は同じ完全3部グラフ上での比較。最下行は完全グラフ上の関連する未解決問題である。

| 対象 | グラフ | 辺多重度 | 単一欠陥連結性 |
|---|---|---|---|
| ラテン方陣 | $K_{n,n,n}$ | すべて1 | 成立（Jacobson–Matthews） |
| 型 (1,1,1) のデザイン | $K_{n,n,n}$ | 共通の正整数 λ | 成立（Cameron） |
| 三次元分割表 | $K_{n,n,n}$ | 全辺で正、一様性を仮定しない | 反例あり（n = 72、系1） |
| Steiner 三つ組系 | $K_v$ | すべて1 | 未解決（[Cameron の予想 BCC18.9](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=52)） |

BCC18.9 は一つの頂点集合上で順序のない三つ組を用いる連鎖の連結性を問う。本稿の反例はこの予想を否定しない。

## サンプラーにとっての意味

[Markov Bases: A 25 Year Update, Theorem 4.3](https://arxiv.org/html/2306.06270v3#S4) は、一般の制約行列で移動が整数核を生成しても、必要な負の値の深さに一律の上限がないことを示す。三次元分割表の基本移動については、[同総説の Problem 5.1](https://arxiv.org/html/2306.06270v3#S5) や [Yoshida–Barnhill の予想14](https://arxiv.org/abs/2205.07167) が、各セルの下限を −1 としたときの連結性を問うている。

本稿で問うのは**同時に負になるセルの数**である。定理1の端点を各セル −1 以上で結ぶ経路では、必ず二つ以上のセルが同時に −1 になる。欠陥を一つに制限したまま提案確率を工夫しても、この二表は結べない。目標分布の実現や混合速度、非負表への復帰時間は別途検討が必要である。

## 反例の証明と検証範囲

周期6のトーラスで、反転した面が初めて32枚以上になる時点を考える。反転面は32〜39枚で、三方向の閉路を使うと境界長は12以上となる。一方、境界長は総赤字の10倍以下である。この長方形の反例と一般命題の否定を Lean 4 で検証した。

論文第4節では任意の正整数倍の端点にも同じ下界を示し、18倍の場合に適用して **72 × 72 × 72** の反例を導く。倍率の拡張と等部の系は紙上の証明である。寸法の最小性や最適な最大赤字がちょうど2であることは主張しない。

## PDF の生成

`paper-tripartite/` で Tectonic を実行する。日本語フォントにはヒラギノ明朝 ProN、または Noto Serif CJK JP を使用する。

```sh
cd paper-tripartite
tectonic main.tex
tectonic main-en.tex
```

## Lean での再現

リポジトリ直下から実行する。[Lean 4.19.0](lean/lean-toolchain) を使用し、外部パッケージは不要。新旧のグラフ定理は同じ定義を使うため、先に旧版をビルドする。旧版の全144層を検査する V014Load は時間がかかる。

```sh
cd lean
lake build Connectivity || exit 1
for module in V015Spec V014Counterexample V014Boundary V014Load V014Tripartite \
  V014SmallDefs V014SmallCounterexample V014SmallCycles V014SmallBoundary \
  V014SmallResidual V014SmallMask V014SmallLoad V014SmallTripartite V014SmallAudit
do
  lake env lean -j1 -o ".lake/build/lib/lean/$module.olean" "$module.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import V014SmallAudit
#check MinusOne.V014.Torus6.counterexample_at_6
#check MinusOne.Tripartite.positive_nonuniform_counterexample_small
#print axioms MinusOne.Tripartite.not_always_singleDefectConnected_small
LEAN
```

[表の主定理](lean/V014SmallLoad.lean)には証明書の仮定がない。[グラフの主定理](lean/V014SmallTripartite.lean)は `Edge 24 24 36` 上の正かつ非一様な多重度で単一欠陥連結性が成立しない例を与える。[監査ファイル](lean/V014SmallAudit.lean)のコンパイル時に新旧各5定理の型と使用公理を表示する。使用公理は `propext`、`Classical.choice`、`Quot.sound` のみ。

## 独立した数値検算

NumPy のある Python 3 で、リポジトリ直下から実行する。両方の `cmp` が出力なしで終了すれば保存結果と一致する。

```sh
d=$(mktemp -d)
for m in small independent; do
  python3 "audit/v014_$m.py" > "$d/$m.json" || exit 1
  cmp "$d/$m.json" "audit/v014_${m}_result.json" || exit 1
done
```

[小型版の検算器](audit/v014_small.py)は Lean の出力を使わず、各色12点、各側36面、108辺を再構成する。[検算結果](audit/v014_small_result.json)では各端点の総数は1,452、周辺成分2,304個が一致し、三方向の最小値は各1。多重度36と24の辺がある。全20,736セルで重みは0〜4、重み0で残差係数は消え、係数の絶対値和の最大は2。各辺は二族に現れ、異族の閉路対はそれぞれ二面で交わる。全経路に対する下界は本文と Lean で証明した。

## 周期12の旧版

[旧 README](https://github.com/satoof2/positive-tripartite-counterexample/blob/c32b2491aec43eb66958f78006f755b7d434e17f/README.md)・[旧原稿](https://github.com/satoof2/positive-tripartite-counterexample/blob/c32b2491aec43eb66958f78006f755b7d434e17f/paper-tripartite/main.tex)・[旧 PDF](https://github.com/satoof2/positive-tripartite-counterexample/blob/c32b2491aec43eb66958f78006f755b7d434e17f/paper-tripartite/main.pdf)

旧版は 96 × 96 × 144 の反例と等部 288³ の系を扱う。旧版だけを再現するには、上の Lean のモジュール列を V014Tripartite までに絞り、次を lean/ で実行する。[旧検算器](audit/v014_independent.py)の[保存結果](audit/v014_independent_result.json)では各端点の総数は23,088である。

```sh
lake env lean --stdin <<'LEAN'
import V014Tripartite
#check MinusOne.V014.Torus12.counterexample_at_12
#print axioms MinusOne.Tripartite.positive_nonuniform_counterexample
#print axioms MinusOne.Tripartite.not_always_singleDefectConnected
LEAN
```
