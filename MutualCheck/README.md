# MutualCheck

実 9×9 盤面の将棋において、先手・後手の双方が互いに王手をかけ続けながら同一局面を繰り返す手順（双方連続王手の千日手）が存在しないことを、Lean 4 で形式化し証明したライブラリです。4 回反復に限らず、2 回目の同一局面反復の時点で既に不可能であることを示しています。

この結果は [RuleAnalysis/Classification.lean](../RuleAnalysis/Classification.lean) と [RuleAnalysis/Results.lean](../RuleAnalysis/Results.lean) から直接 `import` され、`five_iff`・`game_five_iff`・`hirate_game_five_iff` において「双方の連続王手を除く」という仮定をなくすために使われています。

## 元の証明への参照

本証明の数学的な骨格は、志村将也氏による以下の証明に基づいています。

- 志村将也（名古屋大学）「双方連続王手による同一局面反復の不可能性について」『ゲームプログラミングワークショップ2026（GPW2026）論文集』pp. 85–92, 2026（研究奨励賞受賞、[GPW2026 プログラムページ](https://www.gi-ipsj.org/gpw/2026/program.html)）
- 著者による公開版 PDF（2024 年 3 月）：`mutual_perpetual_check.pdf`（[Google Drive](https://drive.google.com/file/d/112O0pL7sObJCkxaviVEEHNerLvTwpXCD/view?usp=drive_link) / [元投稿](https://x.com/nanka2018/status/1763835622408765471)）
- 問題提起と経緯：[やねうら王公式サイトの記事（2024 年 3 月 3 日）](https://yaneuraou.yaneu.com/2024/03/03/proof-of-the-impossibility-of-perpetual-check-in-shogi/)

## 証明のポイント

証明は大きく 4 つの段階に分かれます。

1. 玉の不動性と睨み・非睨み駒の分類（[Cycle.lean](Cycle.lean)）
   双方連続王手の閉路では、先後どちらの玉も一度も動けません（`kings_immobile`）。さらに、閉路中で不動の駒だけを残した盤面で相手玉を睨むかどうかに応じて駒を分類すると、動く非睨み駒は捕獲されず成ることもなく、各時点の王手駒の位置 `chkSq` は常に一意に定まります。

2. 幾何的不変量と双方開き王手の存在（[Geometry.lean](Geometry.lean)）
   動く非睨み駒の背後には常に味方の睨み飛び駒があり、動く非睨み駒も王手駒も両玉を結ぶ直線上には現れません。その直線で盤面を 2 つに分けた各開半平面では、「開半平面内の動く非睨み駒の個数＋王手駒がその開半平面にあるか」が閉路全体で不変になります（`discHCount_const`）。この不変量と、最小限の自前有理数 `RatQ` で構成した余接スコア `cotScore` の単調性から、先後双方に少なくとも 1 枚ずつ動く非睨み駒があることを導きます（`both_sides_have_discovered_check`）。

3. 駒種ごとの排除と有限全数検査（[PieceElim.lean](PieceElim.lean)）
   動く非睨み駒の移動には同じ盤面上に 2 枚の相異なる味方睨み飛び駒が必要になることから、駒種を順に排除します。歩・香・桂・金および成駒（と・成香・成桂・成銀）は段の単調性から除外でき、飛・龍は角・馬の枚数上限（計 2 枚）に反するため除かれます。残る銀の配置と、先後 1 枚ずつ角・馬が残る最終ケースは、半径不変性・各半径最大 2 マス・飛車枚数・進路遮蔽・開半平面不変量で候補を絞り込んだ上で、Lean 4 カーネルの `decide` による全数検査で否定します。これにより、閉路の不存在 `MutualCheckCycle.no_mutual_check_cycle` を得ます。

4. 対局履歴の規則判定への接続（[Main.lean](Main.lean)）
   閉路版の不可能性を `ShogiRules.History` 上の連続王手判定 `isPerpetualCheckByAt` へ接続します。Mathlib 等の外部ライブラリや `native_decide`・`sorry` は使わず、すべての主定理が Lean 4 の標準公理 `[propext, Classical.choice, Quot.sound]` のみで検証されています。

## モジュール構成

| ファイル | 主な内容 |
| --- | --- |
| [BoardProps.lean](BoardProps.lean) | 盤面の整列不変条件 `BoardWF`、正規局面条件 `ValidPos`（先後玉各 1 枚・飛 2 枚以下・角 2 枚以下）、直線経路 `pathClear` の幾何学的性質 |
| [Cycle.lean](Cycle.lean) | 閉路構造体 `MutualCheckCycle`、玉の不動性、睨み・非睨み駒の保存則、王手駒の一意性 |
| [Geometry.lean](Geometry.lean) | 自前有理数 `RatQ`、動く非睨み駒の述語 `isMovableNonStaring`、開半平面不変量、双方開き王手の存在 |
| [PieceElim.lean](PieceElim.lean) | 全駒種の排除と閉路版の主定理 `MutualCheckCycle.no_mutual_check_cycle` |
| [Main.lean](Main.lean) | 履歴・反則判定への接続（`no_mutual_check_repetition`、`no_mutual_perpetual_check`、`hirate_no_mutual_perpetual_check`、`hirate_no_double_perpetual_check_loss`） |

## 検証コマンド

リポジトリ直下で次を実行します。

```sh
lake build MutualCheck
```
