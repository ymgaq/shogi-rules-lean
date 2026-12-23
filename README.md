# shogi-rules-lean

日本将棋連盟の盤上の対局規則を Lean 4 で形式化し、「双方負け」をはじめとする勝敗が一意に定まらない5つのコーナーケースと、それを解消する規定案を機械的に証明したリポジトリです。`sorry` や `native_decide` を使わず、Lean 4 の標準公理のみで検証しています。

## 検証している主な例

### ケース1：不可能な着手と連続王手の千日手（双方負け）

17手目☗3三馬の局面（下図）から後手が香を飛び越えて☖1三玉と指すと、後手の反則負けと先手の連続王手の千日手（同一局面4回目）が18手目に同時に成立します（`Proofs.warp_check`）。

<p align="center">
  <img src="assets/warp.png" alt="17手目☗3三馬まで" width="380" />
</p>

### ケース2：打歩詰と連続王手の千日手（双方負け）

駒の動かし方に違反がない手順でも、局面Aと局面Bの連続王手のループを1手ずらして重ねることで、26手目の☖4二歩打の時点で先手の連続王手の千日手と後手の打歩詰が同時に成立します（`Proofs.two_loops`, `Proofs.double_loss`）。

<p align="center">
  <img src="assets/two-loops.png" alt="2つの連続王手のループ" width="560" />
</p>

### 網羅分類と規定案の証明

- **網羅分類（`Proofs.game_five_iff`）**：判定時点まで手番どおりの盤上の着手が続き、双方の連続王手を除く範囲では、結果が割れるのは上記2例に加え「500手目に連続王手の千日手」「500手目に王手にならない反則（一般定理 `Proofs.foul500_conflict`）」「通常の千日手と反則（具体例 `Proofs.quiet_warp_conflict`・一般定理 `Proofs.sennichite_foul_conflict`）」の5通りに限られることを証明しています。また、打歩詰は500手持将棋と重ならず（`Proofs.pawn_not_limit`）、直前まで基礎合法手であれば通常の千日手とも重ならない（`Proofs.pawn_not_ordinary`）ことを示しています。
- **規定案の正当性（`Proofs.no_conflict`, `Proofs.final_result`）**：同一の着手について「着手者の反則負け → 相手の反則負け → 千日手による指し直し → 500手到達による持将棋」の優先順位を1文加えることで、結果が必ず1つに定まり先後の得点の和が0になることを証明しています。

## 構成

- `ShogiRules/` — 9×9盤面・駒・履歴・反則・500手ルールなど、対局規則の形式化本体と公理監査（`ProofAudit.lean`）
- `Proofs/` — 5つのケースの具体例（`Examples.lean`, `Scope.lean`）、『最後の審判』の検証（`Judgment.lean`）、網羅分類（`Classification.lean`, `Results.lean`）、優先順位規定案の証明（`Priority.lean`, `ResultChecks.lean`）、公理監査（`Audit.lean`）

## 再現方法

`lean-toolchain`（`leanprover/lean4:v4.37.1`）に対応する Lean 4 を [elan](https://github.com/leanprover/elan) などで導入し、リポジトリ直下で次を実行します。

```bash
lake build
```

`ShogiRules` と `Proofs` の全定理がコンパイル・検証されます。

## ライセンス

Apache License 2.0（[LICENSE](LICENSE)）
