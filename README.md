# 正の辺多重度をもつ完全3部グラフの三角形分解

[論文 PDF](paper-tripartite/main.pdf) · [日本語 LaTeX 原稿](paper-tripartite/main.tex)

ラテン方格では、途中で一つのセルにだけ `-1` を許すと、基本移動で任意の二つの方格を結べる。Cameron は、完全3部グラフの全辺を共通の正整数回だけ覆う三角形分解にも議論を拡張した。

この論文は、全辺の多重度が正でも、それらが全辺で同じとは限らない場合には連結性が失われ得ることを示す。共通の二次周辺和がすべて正の二つの非負整数表（96 × 96 × 144）を構成し、任意の基本移動列が総赤字2以上の中間表を通ることを証明する。等部の 288 × 288 × 288 でも反例が得られる。有限反例の主定理は Lean 4 で形式検証した。

## PDF の生成

`paper-tripartite/` で Tectonic を実行する。日本語フォントにはヒラギノ明朝 ProN、または Noto Serif CJK JP を使用する。

```sh
cd paper-tripartite
tectonic main.tex
```

## 主定理の再現

以下をリポジトリ直下から実行する。Lean のバージョンはリポジトリの [lean-toolchain](lean/lean-toolchain) で 4.19.0 に固定されている。既存の経路・総赤字の定義、トーラスの境界下界、残差係数の上界の順に読み込む。

```sh
cd lean
lake build Connectivity
for module in V015Spec V014Counterexample V014Boundary V014Load V014Tripartite
do
  lake env lean -j1 -o ".lake/build/lib/lean/$module.olean" "$module.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import V014Tripartite
#check MinusOne.Tripartite.positive_nonuniform_counterexample
#print axioms MinusOne.Tripartite.positive_nonuniform_counterexample
#print axioms MinusOne.Tripartite.not_always_singleDefectConnected
LEAN
```

両定理の使用公理は `[propext, Classical.choice, Quot.sound]`。形式定理の対象は定理1の有限反例で、第4節の $K_{288,288,288}$ への系は本文の拡大・射影によって導く。[グラフ上の定理](lean/V014Tripartite.lean)・[元の検証記録](https://github.com/satoof2/minus-one-connectivity/blob/a62e571/notes/tickets/V-014-counterexample-lean.md)

数値の照合には NumPy を用いた[独立実装](audit/v014_independent.py)がある。リポジトリ直下で `python3 audit/v014_independent.py` を実行すると、二つの端点の総数が各23,088、三方向の周辺成分の最小値が各1であることなどを確認できる。全経路に対する下界は本文第3・4節および Lean の証明が与える。[照合値](audit/v014_independent_result.json)
