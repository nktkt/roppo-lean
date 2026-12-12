# Roppo Lean ｜ 六法と日本の法令を Lean 4 で検証する

[条文と定理の対応](ARTICLES.md) · [全法令の索引](data/laws.tsv) · [法令ごとの進捗](data/coverage.tsv) · [全件の集計](data/corpus.json) · [出典と再現手順](SOURCES.md)

[lexifina/japan-law の固定版](https://github.com/lexifina/japan-law/tree/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d) の **8,999法令に含まれる全446,357資料** を、原文と位置情報を保ったまま Lean 4 で読める構造に変換しました。任意の収録条文について、適用条件・例外・効果の候補を調べ、Lean の命題と検証用コードを出力できます。

**日本国憲法の全103条を含む13法令・192条** には、条文ごとに選んだ要件の定義と **243定理** があります。全条文の法的意味の形式化は途中です。以下では、全件の機械処理と個別の証明を区別しています。

## 条文を開く

Python 3.10 以降の標準ライブラリで検索できます。初回にリポジトリを取得すれば、上流への接続は不要です。

```sh
python3 tools/provision.py 民法 --article 715
python3 tools/provision.py 321CONSTITUTION --article 96
python3 tools/provision.py 国会法 --article 57-2
python3 tools/provision.py 労働基準法 --file suppl/original.md
```

民法715条1項では、ただし書の「相当の注意をした」と「注意をしても損害が生じる」の二つを例外の候補として分けます。どちらかが真なら本文の義務候補は不適用となります。片方が偽で他方が不明なら、例外の有無は不明のままです。[実データを使ったテスト](tests/CorpusExamples.lean)には、適用範囲や事実をどう与えるかも示しています。

```sh
lake build roppo
python3 tools/provision.py 民法 --article 715 --tsv | .lake/build/bin/roppo --show
python3 tools/provision.py 民法 --article 715 --lean > /tmp/Article715.lean
lake env lean /tmp/Article715.lean
```

出力される `selectedSpecification` は、入力した解釈の下で抽出した命題がすべて成り立つという仕様です。`selected_sound` は、観測済みの事実に矛盾しない解釈でこの仕様を満たすなら、確定済みの文書評価が偽にはならないことを証明します。

## 全件をどこまで変換できたか

本則の `art-*.md` と `main.md` が243,884ファイル、附則が160,973ファイル、別表等が23,367ファイル、前文が54ファイル、題名・目次などが18,079ファイルです。削除条文や範囲表記もあるため、ファイル数を有効な条文数とはみなしません。

| 自動抽出の結果 | 本則のファイル | 全資料 |
| --- | ---: | ---: |
| すべての抽出箇所に分類候補あり | 139,625 | 275,418 |
| 分類候補と未分類の両方あり | 88,892 | 110,471 |
| 抽出箇所がすべて未分類 | 11,796 | 43,062 |
| 本文の抽出箇所なし。表、見出し、削除表示など | 3,571 | 17,406 |
| **合計** | **243,884** | **446,357** |

[全4,535,051行の構造](RoppoLean/Corpus.lean)を保持し、1,684,481か所の文や列挙項目を抽出しました。900,854か所に義務・禁止・許可・定義などの候補があり、783,627か所は未分類です。[文書の仕様](RoppoLean/Theory.lean)では未分類の文と278,474行の表をそれぞれ未解決の命題として保持します。分類済みでも原文との意味の一致は未保証です。

各候補の適用には `scope`（その事案に適用できること）の明示的な確認が必要です。[三値論理](RoppoLean/Norm.lean)で真・偽・不明を区別し、未解決の命題が一つでも残る場合に文書全体を充足と判定できないことを証明しています。全資料を事実の入力なしで評価した結果、充足・不充足が確定したものは0件でした。

### 号や細目をまとめて検討する

未分類783,627か所のうち675,628か所は「一」「二」「イ」などの列挙項目に属します。親の文と合わせて検討できるように、[全701,367行の列挙項目](RoppoLean/Lists.lean)のうち694,671行を166,565組にまとめました。残る6,696行は親が未特定です。元の未分類件数には変更を加えていません。

```sh
python3 tools/provision.py 民法 --article 37 --tsv | .lake/build/bin/roppo --show
```

この例で親の3行目に対応するのは5・7・9・11・13・15行目です。結合方法の候補は `allOf` です。個別の[民法37条のモデル](RoppoLean/Rules/ListedActs.lean)では、第5号の存続期間が必要となる条件を分けています。各号の適用範囲や例外の確認が必要です。

[列挙の評価](RoppoLean/Enumeration.lean)では、全項目が条件を満たすか、一つでも該当するか、どれにも該当しないかを三値で判定できます。結論を決めた一つの項目があれば `witness?` で原文の行番号を取り出せます。文言から結合方法を提案できたのは11,163組です。`Group.check` には確認した読み方を渡します。提案をそのまま自動適用することはありません。

## 個別の証明例

たとえば、憲法改正の発議に必要な賛成数を両院合計で判定すると、どんな誤りが起きるでしょうか。両院の総議員をそれぞれ6人と仮定し、一方で6人、もう一方で2人が賛成すれば、合計は12人中8人です。それでも後者の院では必要な4人に届きません。[憲法96条の反例](RoppoLean/Rules/Constitution.lean#L276)では、両院それぞれで出席者の3分の2以上が賛成しても、同じ誤りが起き得ることを示します。

## 何を証明したか

| 対象 | 実装した範囲 | Lean が保証すること |
| --- | ---: | --- |
| [個々の条文](ARTICLES.md) | 13法令・192条の一部 | 定義した要件の下での243定理。例外、境界、反例、計算と仕様の一致 |
| [改正履歴](RoppoLean/Timeline.lean) | 8,999法令 | 基準日以前の収録日の最大値が、各法令の一覧に記された日付に一致すること |
| [附則の施行期日](RoppoLean/Commencement.lean) | 定型に一致した63,981ファイル | 公布日または指定日を起点とする判定の性質と、異なる9,309日分の和暦からの算術変換 |
| [数値の比較](RoppoLean/Threshold.lean) | 38,053か所の抽出候補 | 比較演算子と境界値の1,044組について、同じ単位の非負整数を半開区間で判定しても結果が一致すること |

各行の対象は重なります。抽出件数は条文の証明数に加えません。原文から定義への翻訳、事実認定、例外の網羅性、法体系全体の整合性には別途検討が必要です。

## 証明を読む

| モジュール | 条文数 | 定理数 | 検証例 |
| --- | ---: | ---: | --- |
| [憲法1〜20条](RoppoLean/Rules/ConstitutionI.lean) | 20 | 21 | 国事行為、国籍、基本的人権の条件 |
| [憲法21〜40条](RoppoLean/Rules/ConstitutionII.lean) | 20 | 20 | 表現の自由、刑事手続、補償 |
| [憲法41〜52条・62〜66条](RoppoLean/Rules/ConstitutionIII.lean) | 17 | 17 | 国会の組織、議員、内閣 |
| [憲法70〜86条](RoppoLean/Rules/ConstitutionIV.lean) | 17 | 30 | 国務大臣の在任、裁判官の任期、財政 |
| [憲法87〜94条・97〜103条](RoppoLean/Rules/ConstitutionV.lean) | 15 | 20 | 財政、地方自治、施行と経過規定 |
| [憲法・国会法・国民投票法](RoppoLean/Rules/Constitution.lean) | 24 | 26 | 再議決の判定手順、各院の発議要件、票差と訂正の関係 |
| [民法・公職選挙法](RoppoLean/Rules/Capacity.lean) | 13 | 13 | 取消しと追認の順序、遺言能力と未成年の重なり |
| [民法の相続](RoppoLean/Rules/Inheritance.lean) | 5 | 8 | 相続人がいる場合の配分総和、代襲、全血・半血の比 |
| [民法・商法の列挙規定](RoppoLean/Rules/ListedActs.lean) | 3 | 15 | 外国法人の登記、残余財産分割の総和、競業禁止と損害額推定 |
| [商法・会社法](RoppoLean/Rules/Commerce.lean) | 13 | 14 | 不適合の通知、株主総会の特別決議の必要票数 |
| [刑法・刑事訴訟法](RoppoLean/Rules/CriminalProcedure.lean) | 21 | 15 | 年齢・責任能力の条件、上訴期間の比較 |
| [民事訴訟法](RoppoLean/Rules/CivilProcedure.lean) | 7 | 11 | 少額訴訟の通常手続への移行、末日が休日の場合 |
| [労働基準法](RoppoLean/Rules/Labor.lean) | 3 | 13 | 休憩時間の下限と年休の通常付与日数 |
| [利息制限法・同施行令](RoppoLean/Rules/Interest.lean) | 14 | 20 | 元本区分の変化、保証料と利息の合計上限 |

## 手元で検証する

Lean 4.24.0 と Lake を使います。Lean の外部パッケージは不要です。データの検索と検査には Python 3.10 以降の標準ライブラリを使います。

```sh
lake build
lake build roppo
lake env lean tests/CorpusExamples.lean
lake env lean tests/Lists.lean
lake env lean tests/Examples.lean
lake env lean tests/Audit.lean
python3 -m unittest discover -s tests -v
python3 tools/catalog.py --check
python3 tools/coverage.py --check
python3 tools/check_corpus.py
xz -dc data/corpus/*.tsv.xz | .lake/build/bin/roppo
```

最後の2行で原文と集計を照合し、全件の命題を Lean で生成・評価します。展開には `xz` を使います。出力例は次のとおりです。

```text
corpus OK laws=8999 D=446357 L=4535051 R=1684481 opaque=783627
documents=446357 lines=4535051 clauses=1684481 formulas=1962955 decidedWithoutEvidence=0
groups=166565 linked=694671 detached=6696 suggestions=11163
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
