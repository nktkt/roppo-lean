# 出典、検証範囲、再現手順

## 原文と派生データ

出典は [e-Gov 法令検索](https://laws.e-gov.go.jp/)（デジタル庁）、[公共データ利用規約第1.0版](https://www.digital.go.jp/resources/open_data/public_data_license_v1.0) です。Lexifina が分割し履歴化した日本語本文を Roppo Lean で構造化し、規範候補の抽出と一部の要件の形式化を行いました。政府やデジタル庁による公式な解釈ではありません。

参照元は [lexifina/japan-law](https://github.com/lexifina/japan-law/tree/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d) のコミット `b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d` です。[上流の利用条件](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/LICENSE) によると、Lexifina の表・履歴・ツール等は CC0 1.0 です。上流の条件と本プロジェクト固有のコードは区別してください。

以下の一次資料等も、各モジュールの対象を定めるために参照しました。

- 衆議院の[日本国憲法](https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm)、[国会法](https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-dietlaw.htm)、[憲法改正手続法](https://www.shugiin.go.jp/internet/itdb_kenpou.nsf/html/kenpou/tetsuzuki.htm)
- 厚生労働省の[労働基準法](https://www.mhlw.go.jp/web/t_doc?dataId=73022000&dataType=0)
- 裁判所の[少額訴訟](https://www.courts.go.jp/saiban/syurui/syurui_minzi/minzi_25_02/index.html)と[民事訴訟規則](https://www.courts.go.jp/assets/080521minnsokisoku.pdf)。民事訴訟規則223条の回数を民訴法368条のモデルに使いました。補足資料の条文を192条の集計に追加していません。

## 判定の境界

1. **条文ごとのモデル**　[対応表](data/rules.tsv) に、該当箇所、定義名、定理名と扱った範囲を記録しました。法令の文章と Lean の定義があらゆる事例で対応するという保証はありません。法律専門家による網羅的な校閲は未実施です。契約の内容、実際の親族関係、故意、詐術、日数の起算、休日などは、各定義が明記した範囲で外部入力です。
2. **施行日**　上流の `data/laws.json` に載る9,004件から終了済み5件を除き、`data/paths.json` と実際の Git ツリーの対応を確認しました。現存する8,999フォルダのうち、8,998件に `CurrentEnforced` のラベルがあります。[復興特別所得税に関する政令](https://github.com/lexifina/japan-law/tree/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2012/016)（424CO0000000016）にはその印がありません。2026年5月25日は収録日を比較した結果であり、当該政令の現行性は未確認です。
3. **履歴の選択**　`data/revisions.json` の基準日以前49,097行と基準日より後の1,321行を使います。各 `latest_法令ID` は上流一覧の `last_in_force` が収録日集合の要素で、基準日以下で、その範囲で最大であることを証明します。履歴の欠落や同日内での改正順、特定の事案への経過措置は扱いません。初回の収録以前は `none` を返します。
4. **施行期日の個別検証**　附則160,973ファイルのうち、見出しと単一の無条件の施行文から成るものだけを対象にしました。63,981件の一致は7,060フォルダにまたがり、内容が同じものをまとめると36,286個の Git blob です。改正法の附則の起点は改正法に属し、親フォルダの法令全体の施行日には置き換えません。指定日38,590件、公布日25,391件で、公布日が本文にない1,550件は変数のまま残しました。和暦の元号境界をまたぐ将来日表記など、厳格な暦日検査に通らないものは [除外した blob 一覧](data/summary.json) に残します。暦の妥当性と漢数字の読取りは Python 側、変換式と起点の性質は Lean 側の検証です。
5. **数値表現**　本則の `art-*.md` 242,682ファイルと `main.md` 1,202ファイルを走査します。枝番・範囲・削除条文があるため、ファイル数と有効な条文数は一致しません。数量の抽出は表層形に基づき、誤検出と見落としがあり得ます。上位節の否定や例外を推定せず、一つの比較だけを扱います。例えば整数時間の「6時間を超える」と「7時間以上」は一致しますが、分まで扱う場合の下限は361分です。分の値を整数時間に切り捨てて判定する使い方はできません。
6. **証明の境界**　Lean は形式化した前提からの帰結を検証します。日本語の翻訳、データ生成、Git の取得、外部入力の妥当性は別の作業です。手作業で定義した規則が全条文の権利・義務・例外を覆う法令は、現時点では認定していません。

## 条文全体の表現と検査

上流の法令ディレクトリごとに、案内と並び順を示す `README.md` と `order.txt` の計9,152ファイルだけを本文の対象外としました。残る446,357ファイルは空行を含めてUTF-8、LFのまま収録しています。法令IDとファイル名で整列し、36個に分割して圧縮しました。同じ法令が複数の分割ファイルにまたがることがあります。

| 行頭 | 後続の列を左から順に記載 |
| --- | --- |
| `D` | 法令ID、法令内のパス、Git blob ID、資料種別 |
| `L` | 行種別、親の行番号、原文。資料内で1始まり、親なしは0 |
| `R` | 分類、始点、終点、主体・主題、条件、例外、効果、注記。直前の原文行を参照 |

各レコードはタブ区切りです。原文中の区間は Unicode 符号位置を0から数え、終点を含みません。表・題名・見出し等は行として残します。括弧内の句点では分割せず、列挙項目にはインデントで推定した親を記録します。親番号は本文の階層を完全に表すものではありません。

[抽出器](tools/clauses.py)は語尾、主題、条件節、ただし書のパターンに基づきます。主題が実際に義務を負う者であるか、参照元と参照先の事実が同じか、後続の規定が優先するかは判定しません。例えば「できない」を宣言候補に含めているため、その語だけから禁止と権限の欠如を区別できません。`review-proviso` は本文に組み込めなかったただし書、`reference` は条項等への参照の候補です。確認していない適用範囲を真と設定しないでください。

- [Corpus](RoppoLean/Corpus.lean) は条件の `∧` を連言、`∥` を選言に変換します。連言が先です。空の条件は真、空の例外は偽です。適用条件には必ず `scope` を追加します。個別の未分類箇所は `Clause.rule?` が `none` を返します。
- [Theory](RoppoLean/Theory.lean) は「適用条件かつ例外なし」からの含意を作ります。義務・禁止の結果は対象行為の実行・不実行、他の分類は解釈を外部に残した効果です。各命題は法令ID、パス、版のblob、行番号、区間で識別できます。未分類の文と表の `:pending` は未解釈の命題です。原文中の予約語は別のキーに変換します。見出し等だけの空の命題集合では `assess` は不明です。
- [Norm](RoppoLean/Norm.lean) は強クリーネの三値論理を用います。確定した判定がすべての整合的な補完で保たれることを証明します。逆向きは成立しません。例えば、原子の真偽が不明なら排中律の式も不明になります。
- [照合プログラム](tools/check_corpus.py) は各原文を復元し、blob ID と法令ごとの Git tree ID を再計算します。原文区間、親、集計、分割ファイルの展開後の SHA-256 も検査します。元の分類規則から同じ出力が得られるかは別途 `compile_corpus.py --check` で照合します。いずれも日本語の意味の正しさを保証しません。

### 各号の解釈

[Lists](RoppoLean/Lists.lean) は親行ごとに一つのグループを作り、直接の子だけを原文順に並べます。親を特定できない項目をまとめて一つの列挙とみなすことはありません。`Group.check` の入力は、当該グループが事案に適用できることを確認した上で選ぶ結合方法と、各子の行番号を引数に取る述語です。親のただし書、子の条件や例外の解釈は入力に含めます。グループが空か結合方法が未確認なら判定は不明です。

[Enumeration](RoppoLean/Enumeration.lean) は全称・存在・全否定の三値評価を定義します。既知の事実を変えない補完によって結論が変わらないこと、一つの行で結論が決まる場合にはその行だけで同じ評価が得られることを証明します。個別の項目や文書全体の `:pending` をこの判定で書き換える処理は行いません。読み方の例は [tests/Lists.lean](tests/Lists.lean) にあります。

## ファイルの読み方

| ファイル | キーと内容 |
| --- | --- |
| [corpus/](data/corpus/) | 原文、構造、規範候補を収めた圧縮TSV |
| [blocks.tsv](data/blocks.tsv) | 法令IDの範囲、資料・行・抽出箇所の数、展開後のSHA-256 |
| [excluded.tsv](data/excluded.tsv) | 案内・並び順ファイルのGit blob ID |
| [coverage.tsv](data/coverage.tsv) | 法令ID別の資料数、本則の資料数、分類候補あり・未分類の箇所、列挙内の未分類箇所、表の行数、個別モデルを作った資料数 |
| [corpus.json](data/corpus.json) | 自動分類、未分類、条件・例外、資料種別等の件数 |
| [laws.tsv](data/laws.tsv) | e-Gov ID、法令名、パス、Git tree ID、最新収録日、現行ラベル有無、ファイル数、生成モジュール |
| [sources.tsv](data/sources.tsv) | 条文別モデルの参照元パスと Git blob ID |
| [rules.tsv](data/rules.tsv) | モジュール、参照元、定義、定理、扱った要件 |
| [commencement.tsv](data/commencement.tsv) | 親法令ID、附則パス、法令種別、起点の種類、日付、Lean の日付グループ、blob ID。空欄は未確定 |
| [thresholds.tsv](data/thresholds.tsv) | 法令ID、相対ファイル名、原文の1始まりの行・文字位置、漢数字、単位、演算子、整数。Unicode コードポイントで数えます |
| [summary.json](data/summary.json) | 全体の内訳と除外記録 |

## 元データからの再現

全体の再現に Git と Python 3.10 以降を使います。上流リポジトリのプログラムは実行しません。固定コミットを取得し、チェックアウトせずに Git オブジェクトから読みます。

```sh
git init -q .upstream
git -C .upstream fetch --depth=1 https://github.com/lexifina/japan-law.git b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d
python3 tools/snapshot.py .upstream --check
python3 tools/compile_corpus.py .upstream --check --jobs 4
python3 tools/check_corpus.py
python3 tools/coverage.py --check
python3 tools/catalog.py --check
```

`--check` は生成物をバイト単位で比較します。圧縮ファイルは展開した内容の SHA-256 で照合します。再生成するときだけ外します。通常のビルドは上流への接続を必要としません。

新たな条文を扱うときは、適用要件・効果・例外・時点・外部入力を整理し、モデルと反例や境界例を `RoppoLean/Rules/` に加えます。対応表と参照元の更新後にテストの対象件数も更新します。モデルを追加しただけの条文や、解釈上の争点を残す条文を丸ごと証明済みと扱わないでください。
