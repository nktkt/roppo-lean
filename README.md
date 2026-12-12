# Roppo Lean ｜ 六法と日本の法令を Lean 4 で検証する

[条文から証明を探す](ARTICLES.md) · [全法令の索引](data/laws.tsv) · [実行例](tests/Examples.lean) · [出典と検証範囲](SOURCES.md)

日本の法令を、仮定と結論を明示した Lean 4 の定義と定理に翻訳するプロジェクトです。現時点で **13法令の100条から選んだ要件について120定理** を証明しています。日本の全条文の形式化は未完了です。

たとえば、憲法改正の発議に必要な賛成数を両院合計で判定すると、どんな誤りが起きるでしょうか。両院の総議員をそれぞれ6人と仮定し、一方で6人、もう一方で2人が賛成すれば、合計は12人中8人です。それでも後者の院では必要な4人に届きません。[憲法96条の反例](RoppoLean/Rules/Constitution.lean#L276)では、両院それぞれで出席者の3分の2以上が賛成しても、同じ誤りが起き得ることを示します。

## 何を証明したか

| 対象 | 実装した範囲 | Lean が保証すること |
| --- | ---: | --- |
| [個々の条文](ARTICLES.md) | 13法令・100条の一部 | 定義した要件の下での120定理。例外、境界、反例、計算と仕様の一致 |
| [改正履歴](RoppoLean/Timeline.lean) | 8,999法令 | 基準日以前の収録日の最大値が、各法令の一覧に記された日付に一致すること |
| [附則の施行期日](RoppoLean/Commencement.lean) | 定型に一致した63,981ファイル | 公布日または指定日を起点とする判定の性質と、異なる9,309日分の和暦からの算術変換 |
| [数値の比較](RoppoLean/Threshold.lean) | 38,053か所の抽出候補 | 比較演算子と境界値の1,044組について、同じ単位の非負整数を半開区間で判定しても結果が一致すること |

各行の対象は重なります。抽出件数は条文の証明数に加えません。原文から定義への翻訳、事実認定、例外の網羅性、法体系全体の整合性には別途検討が必要です。

## 証明を読む

| モジュール | 条文数 | 定理数 | 検証例 |
| --- | ---: | ---: | --- |
| [憲法・国会法・国民投票法](RoppoLean/Rules/Constitution.lean) | 24 | 26 | 再議決の判定手順、各院の発議要件、票差と訂正の関係 |
| [民法・公職選挙法](RoppoLean/Rules/Capacity.lean) | 13 | 13 | 取消しと追認の順序、遺言能力と未成年の重なり |
| [民法の相続](RoppoLean/Rules/Inheritance.lean) | 5 | 8 | 相続人がいる場合の配分総和、代襲、全血・半血の比 |
| [商法・会社法](RoppoLean/Rules/Commerce.lean) | 13 | 14 | 不適合の通知、株主総会の特別決議の必要票数 |
| [刑法・刑事訴訟法](RoppoLean/Rules/CriminalProcedure.lean) | 21 | 15 | 年齢・責任能力の条件、上訴期間の比較 |
| [民事訴訟法](RoppoLean/Rules/CivilProcedure.lean) | 7 | 11 | 少額訴訟の通常手続への移行、末日が休日の場合 |
| [労働基準法](RoppoLean/Rules/Labor.lean) | 3 | 13 | 休憩時間の下限と年休の通常付与日数 |
| [利息制限法・同施行令](RoppoLean/Rules/Interest.lean) | 14 | 20 | 元本区分の変化、保証料と利息の合計上限 |

## 手元で検証する

Lean 4.24.0 と Lake を使います。Lean の外部パッケージは不要です。データの検索と検査には Python 3.10 以降の標準ライブラリを使います。

```sh
lake build
lake env lean tests/Examples.lean
lake env lean tests/Audit.lean
python3 -m unittest discover -s tests -v
python3 tools/catalog.py --check
```

[公理の監査](tests/Audit.lean)は、読み込んだプロジェクト内の定理が依存する公理をたどります。許容するのは Lean 標準の `propext`、`Classical.choice`、`Quot.sound` だけです。計算で証明する箇所も Lean カーネルで検証します。

### 境界を計算する

```lean
import RoppoLean
open RoppoLean

#eval [360, 361, 480, 481].map Labor.minimumBreak
-- [0, 45, 45, 60]
#check Labor.minimumBreak_spec
#check Inheritance.conservation
#check Snapshot.latest_129AC0000000089
```

上の例では、働いた時間も休憩時間も分単位です。労働基準法34条1項の時間数の条件だけを取り出すと、480分と481分では下限が変わります。`minimumBreak_spec` は、この関数による判定と二つの条件を直接書いた仕様が、任意の非負整数分の組に対して一致することを示します。業種ごとの特例や休憩の取り方は扱いません。

### 法令から探す

```sh
python3 tools/lookup.py 民法 --article 900
python3 tools/lookup.py 労働基準法 --article 34
python3 tools/lookup.py 国会法 --article 57-2
python3 tools/lookup.py 321CONSTITUTION --supplements
```

条文別のモデルが見つからない場合も、収録日と自動抽出候補は別に表示します。該当ファイルの未登録や条番号の範囲表記もあり得るため、検索結果が0件でも、条文が存在しないとは結論できません。

## 収録範囲

基準日は **2026年12月10日** です。[lexifina/japan-law の固定版](https://github.com/lexifina/japan-law/tree/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d) から憲法、法律2,080件、政令、府省令等を含む8,999件のフォルダを取得しました。地方条例、判例、失効済みの法令全体、画像の様式、あらゆる過去版を収録するプロジェクトではありません。

出典は [e-Gov 法令検索](https://laws.e-gov.go.jp/)（デジタル庁）です。Lexifina が分割・整理したデータをさらに加工しています。[固定版からの再生成、利用条件、未確認事項](SOURCES.md) を参照してください。本プロジェクトは非公式の研究用資料で、個別の法律判断を提供しません。
