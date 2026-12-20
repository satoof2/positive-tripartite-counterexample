# 正の辺多重度をもつ完全3部グラフの三角形分解

[論文 PDF](paper-tripartite/main.pdf) · [日本語 LaTeX 原稿](paper-tripartite/main.tex)

ラテン方格では、途中で一つのセルにだけ `-1` を許すと、基本移動で任意の二つの方格を結べる。Cameron は、完全3部グラフの全辺を共通の正整数回だけ覆う三角形分解にも議論を拡張した。

辺ごとに多重度を変えると、すべての辺多重度が正でも単一欠陥による連結性は失われ得る。**24 × 24 × 36** の二つの非負整数表を構成し、同じ正の二次周辺和を保って両者を結ぶどの基本移動列にも、総赤字が2以上になる中間表があることを示した。

周期6のトーラスで、反転した面が初めて32枚以上になる時点を考える。反転面は32〜39枚で、三方向の閉路を使うと境界長は12以上となる。一方、境界長は総赤字の10倍以下である。この長方形の反例と一般命題の否定を Lean 4 で検証した。

論文第4節では任意の正整数倍の端点にも同じ下界を示し、18倍の場合に適用して **72 × 72 × 72** の反例を導く。倍率の拡張と等部の系は紙上の証明である。寸法の最小性や最適な最大赤字がちょうど2であることは主張しない。

## PDF の生成

`paper-tripartite/` で Tectonic を実行する。日本語フォントにはヒラギノ明朝 ProN、または Noto Serif CJK JP を使用する。

```sh
cd paper-tripartite
tectonic main.tex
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
