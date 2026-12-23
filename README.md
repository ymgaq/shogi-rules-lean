# shogi-rules-lean

日本将棋連盟の盤上の対局規則を Lean 4 で形式化し、「双方負け」をはじめとする勝敗が一意に定まらない5つのコーナーケースと、それを解消する規定案を機械的に証明したリポジトリです。`sorry` や `native_decide` を使わず、Lean 4 の標準公理のみで検証しています。

## 検証している主な例

### ケース1：不可能な着手と連続王手の千日手（双方負け）

17手目☗3三馬の局面（下図）から後手が香を飛び越えて☖1三玉と指すと、後手の反則負けと先手の連続王手の千日手（同一局面4回目）が18手目に同時に成立します（`RuleAnalysis.warp_check`）。

<p align="center">
  <img src="assets/warp.png" alt="17手目☗3三馬まで" width="380" />
</p>

### ケース2：打歩詰と連続王手の千日手（双方負け）

駒の動かし方に違反がない手順でも、局面Aと局面Bの連続王手のループを1手ずらして重ねることで、26手目の☖4二歩打の時点で先手の連続王手の千日手と後手の打歩詰が同時に成立します（`RuleAnalysis.two_loops`, `RuleAnalysis.double_loss`）。

<p align="center">
  <img src="assets/two-loops.png" alt="2つの連続王手のループ" width="560" />
</p>

### 網羅分類と規定案の証明

- **網羅分類（`RuleAnalysis.game_five_iff`, `RuleAnalysis.hirate_game_five_iff`）**：妥当な初期局面（平手初期局面では局面側の仮定も不要）から判定時点まで手番どおりの盤上の着手が続くとき、結果が割れるのは上記2例に加え「500手目に連続王手の千日手」「500手目に王手にならない反則（一般定理 `RuleAnalysis.foul500_conflict`）」「通常の千日手と反則（具体例 `RuleAnalysis.quiet_warp_conflict`・一般定理 `RuleAnalysis.sennichite_foul_conflict`）」の5通りに限られることを証明しています。打歩詰は500手持将棋と重ならず（`RuleAnalysis.pawn_not_limit`）、直前まで基礎合法手であれば通常の千日手とも重なりません（`RuleAnalysis.pawn_not_ordinary`）。
- **双方連続王手の千日手の不可能性（`MutualCheck.hirate_no_mutual_perpetual_check`）**：実9×9盤面の将棋では、先手・後手の双方が互いに王手をかけ続けながら同一局面を繰り返す手順（双方連続王手の千日手）が存在しないことを仮定なしで証明しています（4回反復どころか2回目の同一局面反復で既に不可能）。この定理を `RuleAnalysis/` から直接 `import` することで、網羅分類から「双方の連続王手を除く」という仮定をなくしています。証明の概要と元論文への参照は [MutualCheck/README.md](MutualCheck/README.md) にまとめています。
- **規定案の正当性（`RuleAnalysis.no_conflict`, `RuleAnalysis.final_result`）**：同一の着手について「着手者の反則負け → 相手の反則負け → 千日手による指し直し → 500手到達による持将棋」の優先順位を1文加えることで、結果が必ず1つに定まり先後の得点の和が0になることを証明しています。

## 構成

- `ShogiRules/` — 9×9盤面・駒・履歴・反則・500手ルールなど、対局規則の形式化本体と公理監査（`ProofAudit.lean`）
- [`MutualCheck/`](MutualCheck/README.md) — 実9×9盤面における双方連続王手の千日手の不可能性証明（`BoardProps.lean`, `Cycle.lean`, `Geometry.lean`, `PieceElim.lean`, `Main.lean`）
- `RuleAnalysis/` — 5つのケースの具体例（`Examples.lean`, `Scope.lean`）、『最後の審判』の検証（`Judgment.lean`）、網羅分類（`Classification.lean`, `Results.lean`）、優先順位規定案の証明（`Priority.lean`, `ResultChecks.lean`）、公理監査（`Audit.lean`）

## 再現方法

`lean-toolchain`（`leanprover/lean4:v4.37.1`）に対応する Lean 4 を [elan](https://github.com/leanprover/elan) などで導入し、リポジトリ直下で次を実行します。

```bash
lake build
```

`ShogiRules`・`MutualCheck`・`RuleAnalysis` の全定理がコンパイル・検証されます。

## ライセンス

Apache License 2.0（[LICENSE](LICENSE)）
