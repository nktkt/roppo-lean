# 条文と定理の対応

左端は固定した原文、右端は Lean の定理です。各行は条文の一部を扱います。複数の条文から導かれる定理は関係する各行に掲載しました。

適用場面、外部で認定する事実、モデルの対象外とした条件は、各定理の近くにあるコメントと定義で確認できます。法令名には e-Gov のリンクを付けました。リンク先の最新版は固定した原文と異なる場合があります。

## [日本国憲法](https://laws.e-gov.go.jp/law/321CONSTITUTION)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第1条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-001.md) | 天皇の二つの象徴的地位と主権者・総意の主体の一致 | [symbolicStatus_iff](RoppoLean/Rules/ConstitutionI.lean#L34) |
| [第2条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-002.md) | 皇位の世襲と国会議決を経た皇室典範による継承者指定 | [designated_successor](RoppoLean/Rules/ConstitutionI.lean#L55) |
| [第3条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-003.md) | 国事行為への内閣の助言・承認と責任の帰属 | [cabinet_failure_iff](RoppoLean/Rules/ConstitutionI.lean#L71) |
| [第4条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-004.md) | 憲法上の国事行為への限定と法定委任による権能の不拡大 | [no_enlargement](RoppoLean/Rules/ConstitutionI.lean#L96) · [delegation_iff](RoppoLean/Rules/ConstitutionI.lean#L102) |
| [第5条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-005.md) | 摂政の設置・天皇名義と国事行為の権能制限の準用 | [regency_equivalence](RoppoLean/Rules/ConstitutionI.lean#L108) · [no_enlargement](RoppoLean/Rules/ConstitutionI.lean#L96) |
| [第6条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-006.md) | 内閣総理大臣・最高裁判所長官の任命における指名機関と人物の対応 | [appointment_unique](RoppoLean/Rules/ConstitutionI.lean#L132) |
| [第7条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-007.md) | 十種の国事行為の類型と第5号・第8号の法律による指定 | [excluded_subjects](RoppoLean/Rules/ConstitutionI.lean#L175) |
| [第8条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-008.md) | 皇室の三態様の財産授受に国会議決の根拠を欠く事例の検出 | [transfer_failure_iff](RoppoLean/Rules/ConstitutionI.lean#L197) |
| [第9条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-009.md) | 国際紛争解決の手段に関する放棄と第2項の規範の時間的継続 | [peace_successor](RoppoLean/Rules/ConstitutionI.lean#L230) |
| [第10条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-010.md) | 国籍判定における法律上の根拠と判断留保の区別 | [nationality_result_iff](RoppoLean/Rules/ConstitutionI.lean#L248) |
| [第11条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-011.md) | 現在及び将来の国民の基本的人権の享有妨害又は侵害の特定 | [rights_counterexample_iff](RoppoLean/Rules/ConstitutionI.lean#L265) |
| [第12条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-012.md) | 権利保持の継続的努力と行使時の濫用禁止・公共の福祉のための利用 | [continuous_duties_iff](RoppoLean/Rules/ConstitutionI.lean#L285) |
| [第13条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-013.md) | 個人の尊重と生命・自由・幸福追求の各利益への最大の尊重の条件 | [respect_iff](RoppoLean/Rules/ConstitutionI.lean#L301) |
| [第14条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-014.md) | 平等・差別禁止・貴族制度の禁止と栄典の無特権・非承継 | [no_inherited_honour](RoppoLean/Rules/ConstitutionI.lean#L341) |
| [第15条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-015.md) | 公務員の選定罷免と奉仕・成年普通選挙・投票の秘密と選択責任の禁止 | [ballot_failure_iff](RoppoLean/Rules/ConstitutionI.lean#L364) |
| [第16条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-016.md) | 平穏な請願への妨害と請願を理由とする差別待遇の区別 | [retaliation_independent](RoppoLean/Rules/ConstitutionI.lean#L384) |
| [第17条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-017.md) | 公務員の不法行為による損害と法律上の賠償請求先 | [claim_available_iff](RoppoLean/Rules/ConstitutionI.lean#L400) |
| [第18条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-018.md) | 奴隷的拘束と意に反する苦役に対する処罰例外の射程 | [punishment_changes_result_iff](RoppoLean/Rules/ConstitutionI.lean#L417) |
| [第19条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-019.md) | 思想と良心の各自由についての侵害事例の不存在 | [innerFreedom_iff](RoppoLean/Rules/ConstitutionI.lean#L430) |
| [第20条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-020.md) | 信教の自由・宗教団体への制限・参加強制禁止・国等の宗教活動禁止 | [religionCheck_iff](RoppoLean/Rules/ConstitutionI.lean#L460) |
| [第21条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-021.md) | 集会・結社・表現の自由の保障と検閲・通信の秘密侵害の禁止 | [expression_iff](RoppoLean/Rules/ConstitutionII.lean#L29) |
| [第22条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-022.md) | 居住・移転・職業選択の留保と外国移住・国籍離脱の区別 | [welfareIndependent_iff](RoppoLean/Rules/ConstitutionII.lean#L51) |
| [第23条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-023.md) | 学問の自由に対する侵害の有無を活動別に集計 | [academicFailure_iff](RoppoLean/Rules/ConstitutionII.lean#L63) |
| [第24条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-024.md) | 婚姻の合意・同権・協力と家族法の尊厳・平等原則 | [familyPrinciples_iff](RoppoLean/Rules/ConstitutionII.lean#L83) |
| [第25条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-025.md) | 健康で文化的な最低生活の権利と全生活部面での国の努力義務 | [effortsGap](RoppoLean/Rules/ConstitutionII.lean#L108) |
| [第26条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-026.md) | 能力に応じた平等な教育・保護者の義務と義務教育の無償 | [educationFailure_iff](RoppoLean/Rules/ConstitutionII.lean#L132) |
| [第27条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-027.md) | 勤労の権利義務・勤労条件の基準の法定と児童酷使の禁止 | [labourConsequences](RoppoLean/Rules/ConstitutionII.lean#L153) |
| [第28条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-028.md) | 勤労者の団結・団体交渉・その他の団体行動の保障 | [collectiveGap_iff](RoppoLean/Rules/ConstitutionII.lean#L176) |
| [第29条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-029.md) | 財産権の不可侵・内容形成と私有財産の公共利用に必要な補償 | [propertyUseGap_iff](RoppoLean/Rules/ConstitutionII.lean#L195) |
| [第30条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-030.md) | 法定の納税義務の対象税目と不履行の存在 | [taxArrears_iff](RoppoLean/Rules/ConstitutionII.lean#L207) |
| [第31条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-031.md) | 生命・自由の剝奪や刑罰に必要な法定手続 | [dueProcessGap_iff](RoppoLean/Rules/ConstitutionII.lean#L223) |
| [第32条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-032.md) | 対象者ごとの裁判を受ける権利の剝奪の有無 | [courtAccessGap_iff](RoppoLean/Rules/ConstitutionII.lean#L237) |
| [第33条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-033.md) | 現行犯逮捕の例外と令状の発付権限・犯罪明示 | [arrestExceptionNeeded_iff](RoppoLean/Rules/ConstitutionII.lean#L248) |
| [第34条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-034.md) | 抑留・拘禁時の告知・弁護人依頼権と拘禁理由の開示 | [requestedHearing_iff](RoppoLean/Rules/ConstitutionII.lean#L274) |
| [第35条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-035.md) | 通常の侵入・捜索・押収の令状要件と33条関係の判断留保 | [warrantStrength_iff](RoppoLean/Rules/ConstitutionII.lean#L306) |
| [第36条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-036.md) | 公務員による拷問・残虐な刑罰の絶対的禁止 | [absoluteBanPersists](RoppoLean/Rules/ConstitutionII.lean#L322) |
| [第37条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-037.md) | 刑事被告人の公平・迅速・公開裁判と証人・弁護人の保障 | [witnessAndCounsel](RoppoLean/Rules/ConstitutionII.lean#L349) |
| [第38条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-038.md) | 不利益供述の強要禁止・自白の証拠排除と唯一の証拠の場合の制限 | [confessionFailure_iff](RoppoLean/Rules/ConstitutionII.lean#L377) |
| [第39条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-039.md) | 行為時の適法性・既判無罪・同一犯罪の重複責任追及の禁止 | [barMonotone](RoppoLean/Rules/ConstitutionII.lean#L393) |
| [第40条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-040.md) | 抑留・拘禁と無罪裁判の時間順序と法律に基づく補償請求 | [compensation_iff](RoppoLean/Rules/ConstitutionII.lean#L407) |
| [第41条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-041.md) | 国権の最高機関としての地位と国の立法機関の一意性 | [legislature_unique](RoppoLean/Rules/ConstitutionIII.lean#L30) |
| [第42条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-042.md) | 衆議院と参議院だけによる国会の構成 | [bicameral_iff](RoppoLean/Rules/ConstitutionIII.lean#L51) |
| [第43条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-043.md) | 選挙と全国民代表の要件、法定定数と欠員補充 | [fill_vacancy_iff](RoppoLean/Rules/ConstitutionIII.lean#L73) |
| [第44条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-044.md) | 議員・選挙人の資格の法定と列挙された八属性についての直接差別の禁止 | [neutral_qualification_iff](RoppoLean/Rules/ConstitutionIII.lean#L104) |
| [第45条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-045.md) | 衆議院議員の四年の任期と解散による早期終了 | [shortened_iff](RoppoLean/Rules/ConstitutionIII.lean#L121) |
| [第46条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-046.md) | 参議院の定数一定の通常改選での三年ごとの半数改選と六年周期 | [upper_cycle](RoppoLean/Rules/ConstitutionIII.lean#L132) |
| [第47条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-047.md) | 両院の選挙区、投票方法、その他の選挙事項の法定 | [election_residual_iff](RoppoLean/Rules/ConstitutionIII.lean#L149) |
| [第48条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-048.md) | 同一人の両院兼職禁止と在任期間の重なり | [no_overlap_iff](RoppoLean/Rules/ConstitutionIII.lean#L173) |
| [第49条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-049.md) | 議員歳費の法定額、相当性、国庫支給と受取総額 | [allowance_totals](RoppoLean/Rules/ConstitutionIII.lean#L195) |
| [第50条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-050.md) | 会期中の逮捕禁止の法定例外と会期前の逮捕に対する所属院の釈放要求 | [release_despite_exception](RoppoLean/Rules/ConstitutionIII.lean#L215) |
| [第51条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-051.md) | 議院での演説・討論・表決について院外で責任を問われない範囲 | [external_claim_iff](RoppoLean/Rules/ConstitutionIII.lean#L236) |
| [第52条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-052.md) | 一年分の召集記録における常会の回数 | [annual_split](RoppoLean/Rules/ConstitutionIII.lean#L254) |
| [第53条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-053.md) | 臨時会の召集決定を義務づける一院の要求人数 | [sessionRequest_iff](RoppoLean/Rules/Constitution.lean#L30) · [aggregate_suffices_for_request](RoppoLean/Rules/Constitution.lean#L37) |
| [第54条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-054.md) | 解散後の総選挙と召集の二つの期限 | [electionSchedule_bound](RoppoLean/Rules/Constitution.lean#L52) |
| [第55条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-055.md) | 資格争訟で議席を失わせる議決の人数要件 | [supermajority_iff](RoppoLean/Rules/Constitution.lean#L94) · [supermajority_bounds](RoppoLean/Rules/Constitution.lean#L101) |
| [第56条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-056.md) | 定足数と賛否二択の通常議決における議長裁決 | [quorum_iff](RoppoLean/Rules/Constitution.lean#L73) · [chair_decisive_iff](RoppoLean/Rules/Constitution.lean#L82) |
| [第57条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-057.md) | 秘密会の議決と表決の会議録記載を求める人数 | [supermajority_iff](RoppoLean/Rules/Constitution.lean#L94) · [recordRequest_iff](RoppoLean/Rules/Constitution.lean#L111) |
| [第58条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-058.md) | 議員除名の議決の人数要件 | [supermajority_iff](RoppoLean/Rules/Constitution.lean#L94) · [supermajority_bounds](RoppoLean/Rules/Constitution.lean#L101) |
| [第59条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-059.md) | 衆議院先議の通常法律案の可決経路とみなし否決の選択 | [different_bill_iff](RoppoLean/Rules/Constitution.lean#L133) · [pending_bill_iff](RoppoLean/Rules/Constitution.lean#L138) · [no_automatic_bill](RoppoLean/Rules/Constitution.lean#L144) · [checkBill_correct](RoppoLean/Rules/Constitution.lean#L161) |
| [第60条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-060.md) | 予算の議決で衆議院が優越する条件と期限 | [priority_gap](RoppoLean/Rules/Constitution.lean#L191) |
| [第61条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-061.md) | 条約承認への予算議決規定の準用 | [priority_gap](RoppoLean/Rules/Constitution.lean#L191) |
| [第62条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-062.md) | 各院の国政調査と関連する証人の出頭・証言及び記録提出の要求権 | [inquiry_bundle_iff](RoppoLean/Rules/ConstitutionIII.lean#L287) |
| [第63条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-063.md) | 総理と国務大臣の議席に依存しない議案発言のための出席と答弁・説明のための出席義務 | [minister_appearance](RoppoLean/Rules/ConstitutionIII.lean#L319) |
| [第64条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-064.md) | 弾劾裁判所の設置、両院議員による組織、罷免訴追を受けた裁判官と弾劾事項の法定 | [impeachment_panel_bound](RoppoLean/Rules/ConstitutionIII.lean#L341) |
| [第65条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-065.md) | 内閣への行政権の帰属と立法機関との区別 | [separate_organs](RoppoLean/Rules/ConstitutionIII.lean#L366) |
| [第66条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-066.md) | 内閣の法定組織、首長、全閣僚の文民要件と行政権行使に関する国会への連帯責任 | [cabinet_violation_iff](RoppoLean/Rules/ConstitutionIII.lean#L390) |
| [第67条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-067.md) | 内閣総理大臣の指名で衆議院が優越する条件と期限 | [priority_gap](RoppoLean/Rules/Constitution.lean#L191) |
| [第68条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-068.md) | 任命される国務大臣のうち国会議員が占める割合 | [ministers_outnumber_others](RoppoLean/Rules/Constitution.lean#L199) |
| [第69条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-069.md) | 不信任案可決又は信任案否決と解散期限による総辞職の条件 | [dissolution_iff](RoppoLean/Rules/Constitution.lean#L212) |
| [第70条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-070.md) | 総理大臣の欠缺と総選挙後初の国会召集による総辞職 | [first_after_unique](RoppoLean/Rules/ConstitutionIV.lean#L22) · [repeated_trigger_needs_vacancy](RoppoLean/Rules/ConstitutionIV.lean#L34) |
| [第71条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-071.md) | 第69条・第70条による総辞職後の職務続行の終期 | [continuation_cutoff](RoppoLean/Rules/ConstitutionIV.lean#L46) |
| [第72条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-072.md) | 総理大臣の職務ごとの相手方と国会報告の類型 | [reports_iff](RoppoLean/Rules/ConstitutionIV.lean#L71) |
| [第73条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-073.md) | 内閣の列挙事務、条約の事後承認と罰則付き政令の条件 | [treaty_without_prior](RoppoLean/Rules/ConstitutionIV.lean#L100) · [penal_order_iff](RoppoLean/Rules/ConstitutionIV.lean#L105) |
| [第74条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-074.md) | すべての法律・政令に必要な主任大臣の署名と総理の連署 | [signatures_missing_iff](RoppoLean/Rules/ConstitutionIV.lean#L120) |
| [第75条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-075.md) | 国務大臣の在任中の同意要件と訴追権の存続 | [prosecution_restored](RoppoLean/Rules/ConstitutionIV.lean#L148) |
| [第76条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-076.md) | 裁判機関の区分と各裁判官の独立性 | [final_forum_iff](RoppoLean/Rules/ConstitutionIV.lean#L171) · [judicial_checks_separate](RoppoLean/Rules/ConstitutionIV.lean#L181) |
| [第77条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-077.md) | 最高裁規則の事項、下級裁判所への委任、検察官の服従義務 | [delegated_rule_iff](RoppoLean/Rules/ConstitutionIV.lean#L200) · [binding_rule_iff](RoppoLean/Rules/ConstitutionIV.lean#L206) |
| [第78条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-078.md) | 公の弾劾を経ない罷免の例外と行政機関による懲戒の禁止 | [removal_without_impeachment](RoppoLean/Rules/ConstitutionIV.lean#L216) · [no_executive_discipline](RoppoLean/Rules/ConstitutionIV.lean#L221) |
| [第79条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-079.md) | 最高裁の構成、国民審査の時期と多数要件、退官、報酬 | [supreme_size](RoppoLean/Rules/ConstitutionIV.lean#L232) · [initial_review_iff](RoppoLean/Rules/ConstitutionIV.lean#L243) · [repeat_review_unique](RoppoLean/Rules/ConstitutionIV.lean#L247) · [removal_needs_lead](RoppoLean/Rules/ConstitutionIV.lean#L256) · [supreme_exit_iff](RoppoLean/Rules/ConstitutionIV.lean#L269) · [pay_never_decreases](RoppoLean/Rules/ConstitutionIV.lean#L284) |
| [第80条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-080.md) | 下級裁判所裁判官の任命、10年の任期、再任、定年と報酬 | [lower_term_ends](RoppoLean/Rules/ConstitutionIV.lean#L304) · [fresh_term_iff](RoppoLean/Rules/ConstitutionIV.lean#L311) · [pay_never_decreases](RoppoLean/Rules/ConstitutionIV.lean#L284) |
| [第81条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-081.md) | 法律・命令・規則・処分の合憲性を判断する終審裁判所 | [final_review_complete](RoppoLean/Rules/ConstitutionIV.lean#L326) |
| [第82条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-082.md) | 対審の非公開を許す条件と公開が必須の事件・判決 | [closure_iff](RoppoLean/Rules/ConstitutionIV.lean#L350) · [always_public](RoppoLean/Rules/ConstitutionIV.lean#L357) |
| [第83条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-083.md) | 国の財政処理行為ごとの国会議決による根拠 | [uncovered_act](RoppoLean/Rules/ConstitutionIV.lean#L374) |
| [第84条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-084.md) | 新たな課税と既存の租税の変更に必要な法的根拠 | [tax_failure_iff](RoppoLean/Rules/ConstitutionIV.lean#L385) |
| [第85条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-085.md) | 国費支出と債務負担の双方に対する議決要件 | [spending_and_debt_iff](RoppoLean/Rules/ConstitutionIV.lean#L397) |
| [第86条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-086.md) | 各会計年度の予算の作成・提出・審議・議決の順序 | [annual_budgets_split](RoppoLean/Rules/ConstitutionIV.lean#L422) · [missing_deliberation](RoppoLean/Rules/ConstitutionIV.lean#L433) |
| [第87条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-087.md) | 予備費の設置・支出条件と各支出に対する国会の事後承諾 | [priorVoteInsufficient](RoppoLean/Rules/ConstitutionV.lean#L38) · [reserveAppend](RoppoLean/Rules/ConstitutionV.lean#L45) |
| [第88条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-088.md) | 皇室財産の国への帰属と皇室費用の予算計上・国会議決の全件検査 | [imperialCheck_iff](RoppoLean/Rules/ConstitutionV.lean#L58) |
| [第89条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-089.md) | 公の財産の支出・利用について宗教目的と公の支配を区別する禁止条件 | [controlDecisive](RoppoLean/Rules/ConstitutionV.lean#L75) |
| [第90条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-090.md) | 会計検査院の組織・権限の法定、決算検査と検査報告を伴う次年度の提出 | [distinctFilingYears](RoppoLean/Rules/ConstitutionV.lean#L94) |
| [第91条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-091.md) | 内閣の財政報告の定期性と国会・国民のそれぞれに対する年ごとの最低回数 | [reportingSplit](RoppoLean/Rules/ConstitutionV.lean#L112) |
| [第92条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-092.md) | 地方公共団体の組織・運営に関する法律の根拠と地方自治の本旨の両要件 | [autonomyStillRequired](RoppoLean/Rules/ConstitutionV.lean#L135) |
| [第93条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-093.md) | 法定の議事機関と住民による直接選挙を要する役職の範囲 | [localElections_iff](RoppoLean/Rules/ConstitutionV.lean#L169) |
| [第94条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-094.md) | 地方公共団体の列挙された権能と条例制定に対する法律の範囲の条件 | [ordinanceQualification](RoppoLean/Rules/ConstitutionV.lean#L199) |
| [第95条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-095.md) | 一団体だけに適用される特別法の住民投票の過半数 | [localConsent_iff](RoppoLean/Rules/Constitution.lean#L220) |
| [第96条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-096.md) | 憲法改正の各院別の発議要件と国民投票の承認票数 | [initiation_implies_supermajorities](RoppoLean/Rules/Constitution.lean#L265) · [aggregate_insufficient](RoppoLean/Rules/Constitution.lean#L276) · [amendment_counts](RoppoLean/Rules/Constitution.lean#L308) · [tied_referendum_fails](RoppoLean/Rules/Constitution.lean#L317) |
| [第97条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-097.md) | 保障された基本的人権の不可侵性・永久性から導く世代による期限の排除 | [noExpiry](RoppoLean/Rules/ConstitutionV.lean#L211) |
| [第98条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-098.md) | 憲法に抵触する全部又は一部の効力の否定と条約・確立された国際法規の誠実遵守 | [invalidOnConflict](RoppoLean/Rules/ConstitutionV.lean#L223) · [internationalDuty_iff](RoppoLean/Rules/ConstitutionV.lean#L233) |
| [第99条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-099.md) | 憲法尊重擁護義務を負う資格の重複と二つの履行条件 | [defenseBreach](RoppoLean/Rules/ConstitutionV.lean#L246) |
| [第100条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-100.md) | 公布から六か月後の施行月と施行前に認められる準備行為の類型 | [startInMay](RoppoLean/Rules/ConstitutionV.lean#L265) · [earlyWindow](RoppoLean/Rules/ConstitutionV.lean#L283) |
| [第101条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-101.md) | 施行から参議院成立まで衆議院が国会の権限を行う期間 | [interimWindow](RoppoLean/Rules/ConstitutionV.lean#L297) · [interimDays](RoppoLean/Rules/ConstitutionV.lean#L306) · [interimEnds](RoppoLean/Rules/ConstitutionV.lean#L316) |
| [第102条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-102.md) | 第一期参議院の法律に従う選定と三年任期の半数の人数条件 | [firstCohort_iff](RoppoLean/Rules/ConstitutionV.lean#L325) |
| [第103条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/constitution/1946/art-103.md) | 対応する地位に在職する公務員の施行時の地位、特別法の留保と後任決定時の当然失職 | [transitionCases](RoppoLean/Rules/ConstitutionV.lean#L348) |

## [民法](https://laws.e-gov.go.jp/law/129AC0000000089)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第4条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-004.md) | 成年年齢と婚姻・遺言等の年齢要件の関係 | [marriageAges_iff](RoppoLean/Rules/Capacity.lean#L21) · [initiallyVoidable_iff](RoppoLean/Rules/Capacity.lean#L58) · [minorWillWindow](RoppoLean/Rules/Capacity.lean#L143) |
| [第5条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-005.md) | 未成年者の同意要件と処分許可等の例外及び行為直後の取消可能性 | [initiallyVoidable_iff](RoppoLean/Rules/Capacity.lean#L58) · [protectedExceptions](RoppoLean/Rules/Capacity.lean#L68) · [consentAndWill_iff](RoppoLean/Rules/Capacity.lean#L150) |
| [第6条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-006.md) | 許可された営業の範囲内での同意要件の特例 | [protectedExceptions](RoppoLean/Rules/Capacity.lean#L68) · [initiallyVoidable_iff](RoppoLean/Rules/Capacity.lean#L58) |
| [第21条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-021.md) | 詐術の成立を前提とする取消しの制限 | [deceptionBlocks](RoppoLean/Rules/Capacity.lean#L74) · [initiallyVoidable_iff](RoppoLean/Rules/Capacity.lean#L58) |
| [第37条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-037.md) | 外国法人の登記事項・変更や仮処分の対抗制限・事務所移転の管轄特例・過料上限 | [details_iff](RoppoLean/Rules/ListedActs.lean#L42) · [duration_decisive](RoppoLean/Rules/ListedActs.lean#L59) · [registration_limit_iff](RoppoLean/Rules/ListedActs.lean#L88) · [opposability_cutoff](RoppoLean/Rules/ListedActs.lean#L93) · [foreign_start_iff](RoppoLean/Rules/ListedActs.lean#L97) · [challenge_ends](RoppoLean/Rules/ListedActs.lean#L105) · [no_new_filing_iff](RoppoLean/Rules/ListedActs.lean#L115) · [additional_week](RoppoLean/Rules/ListedActs.lean#L119) · [ceiling_breach](RoppoLean/Rules/ListedActs.lean#L130) |
| [第121条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-121.md) | 有効な取消しによる遡及的無効と後続の行為 | [terminal](RoppoLean/Rules/Capacity.lean#L114) · [cancellationFinal](RoppoLean/Rules/Capacity.lean#L123) |
| [第122条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-122.md) | 同一原因について追認後の取消しを制限 | [terminal](RoppoLean/Rules/Capacity.lean#L114) · [ratification_iff](RoppoLean/Rules/Capacity.lean#L129) |
| [第124条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-124.md) | 取消権の認識と原因消滅又は例外による追認の効力 | [ratification_iff](RoppoLean/Rules/Capacity.lean#L129) |
| [第688条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-688.md) | 組合の清算人の三職務と必要な行為の権限・出資価額に応じた残余財産の分割 | [all_duties_iff](RoppoLean/Rules/ListedActs.lean#L146) · [power_iff](RoppoLean/Rules/ListedActs.lean#L159) · [shares_conserved](RoppoLean/Rules/ListedActs.lean#L175) |
| [第731条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-731.md) | 婚姻当事者双方の年齢要件 | [marriageAges_iff](RoppoLean/Rules/Capacity.lean#L21) |
| [第887条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-887.md) | 子の優先順位と直系卑属による代襲の原因 | [substitution_iff](RoppoLean/Rules/Inheritance.lean#L35) · [child_priority](RoppoLean/Rules/Inheritance.lean#L130) |
| [第889条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-889.md) | 直系尊属の親等と兄弟姉妹を含む相続順位 | [nearest_nonempty](RoppoLean/Rules/Inheritance.lean#L47) · [child_priority](RoppoLean/Rules/Inheritance.lean#L130) · [ascendant_priority](RoppoLean/Rules/Inheritance.lean#L137) · [sibling_ratio](RoppoLean/Rules/Inheritance.lean#L146) |
| [第890条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-890.md) | 配偶者の相続資格と他の相続人との組合せ | [accounting](RoppoLean/Rules/Inheritance.lean#L113) · [child_priority](RoppoLean/Rules/Inheritance.lean#L130) · [ascendant_priority](RoppoLean/Rules/Inheritance.lean#L137) · [sibling_ratio](RoppoLean/Rules/Inheritance.lean#L146) |
| [第900条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-900.md) | 法定相続分の総和と配偶者割合及び全血・半血の比 | [accounting](RoppoLean/Rules/Inheritance.lean#L113) · [conservation](RoppoLean/Rules/Inheritance.lean#L121) · [child_priority](RoppoLean/Rules/Inheritance.lean#L130) · [ascendant_priority](RoppoLean/Rules/Inheritance.lean#L137) · [sibling_ratio](RoppoLean/Rules/Inheritance.lean#L146) |
| [第901条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-901.md) | 有資格の代襲者の各枝に一段均分したときの総和 | [substitution_conservation](RoppoLean/Rules/Inheritance.lean#L165) |
| [第961条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-961.md) | 遺言可能年齢と未成年期間の重なり | [minorWillWindow](RoppoLean/Rules/Capacity.lean#L143) · [consentAndWill_iff](RoppoLean/Rules/Capacity.lean#L150) |
| [第962条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-962.md) | 遺言に対する未成年者の同意規定の不適用 | [consentAndWill_iff](RoppoLean/Rules/Capacity.lean#L150) |
| [第963条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1896/089/art-963.md) | 遺言時に能力があることを入力とする年齢判定 | [minorWillWindow](RoppoLean/Rules/Capacity.lean#L143) |

## [商法](https://laws.e-gov.go.jp/law/132AC0000000048)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第23条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-023.md) | 支配人の競業禁止四類型と無許可の第2号取引だけに適用する損害額の推定 | [any_violation_iff](RoppoLean/Rules/ListedActs.lean#L223) · [presumption_iff](RoppoLean/Rules/ListedActs.lean#L237) · [violation_without_presumption](RoppoLean/Rules/ListedActs.lean#L243) |
| [第524条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-524.md) | 商人間売買での催告なしの競売の条件と代価の充当・供託額 | [auction_without_demand](RoppoLean/Rules/Commerce.lean#L26) · [proceeds_conserved](RoppoLean/Rules/Commerce.lean#L34) |
| [第525条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-525.md) | 商人間の定期売買での履行遅滞と解除の擬制 | [cancellation_on_delay](RoppoLean/Rules/Commerce.lean#L46) |
| [第526条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-526.md) | 不適合の種類・発見時期と通知欠缺による制限及び例外 | [notice_exception](RoppoLean/Rules/Commerce.lean#L74) · [quantity_distinction](RoppoLean/Rules/Commerce.lean#L78) |
| [第527条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-527.md) | 解除後の保管・供託等と営業所等が同じ市町村の場合の例外 | [custody_scope](RoppoLean/Rules/Commerce.lean#L104) |
| [第528条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1899/048/art-528.md) | 異品又は数量超過分への保管・供託等の準用範囲 | [custody_scope](RoppoLean/Rules/Commerce.lean#L104) |

## [刑法](https://laws.e-gov.go.jp/law/140AC0000000045)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第12条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-012.md) | 有期拘禁刑の原則的な期間の範囲と加重時の関係 | [combinedNeverShorter](RoppoLean/Rules/CriminalProcedure.lean#L93) · [combinedCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L100) |
| [第14条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-014.md) | 有期拘禁刑を加重する場合の三十年の上限 | [combinedLimit_iff](RoppoLean/Rules/CriminalProcedure.lean#L86) · [combinedCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L100) · [repeatCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L110) · [combinedBoundByRepeat](RoppoLean/Rules/CriminalProcedure.lean#L116) |
| [第15条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-015.md) | 減軽等のない罰金の最低額と科料との境界 | [amountPartition](RoppoLean/Rules/CriminalProcedure.lean#L55) |
| [第17条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-017.md) | 科料の金額範囲と罰金との境界 | [amountPartition](RoppoLean/Rules/CriminalProcedure.lean#L55) |
| [第18条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-018.md) | 一部納付後の労役場留置日数の端数切上げ | [remainingDays_le_iff](RoppoLean/Rules/CriminalProcedure.lean#L66) · [paymentMonotone](RoppoLean/Rules/CriminalProcedure.lean#L72) |
| [第38条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-038.md) | 故意の有無と特別規定の適用を前提とする不処罰の条件 | [exempt_iff](RoppoLean/Rules/CriminalProcedure.lean#L37) · [reduction_iff](RoppoLean/Rules/CriminalProcedure.lean#L44) |
| [第39条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-039.md) | 心神喪失による不処罰と心神耗弱による減軽 | [exempt_iff](RoppoLean/Rules/CriminalProcedure.lean#L37) · [reduction_iff](RoppoLean/Rules/CriminalProcedure.lean#L44) |
| [第41条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-041.md) | 行為時に十四歳未満の場合の不処罰 | [exempt_iff](RoppoLean/Rules/CriminalProcedure.lean#L37) · [reduction_iff](RoppoLean/Rules/CriminalProcedure.lean#L44) |
| [第47条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-047.md) | 併合罪の有期拘禁刑の長期と各罪の長期の合計による制限 | [combinedLimit_iff](RoppoLean/Rules/CriminalProcedure.lean#L86) · [combinedNeverShorter](RoppoLean/Rules/CriminalProcedure.lean#L93) · [combinedCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L100) · [combinedBoundByRepeat](RoppoLean/Rules/CriminalProcedure.lean#L116) |
| [第57条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-057.md) | 再犯加重による長期の上限と併合罪加重との数値比較 | [repeatCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L110) · [combinedBoundByRepeat](RoppoLean/Rules/CriminalProcedure.lean#L116) |
| [第59条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1907/045/art-059.md) | 三犯以上の場合への再犯加重の上限の適用 | [repeatCeiling_iff](RoppoLean/Rules/CriminalProcedure.lean#L110) |

## [労働基準法](https://laws.e-gov.go.jp/law/322AC0000000049)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第32条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/049/art-032.md) | 原則的な日・週の労働時間上限と残り一日の許容時間 | [ordinaryHours_iff](RoppoLean/Rules/Labor.lean#L31) · [independent_limits](RoppoLean/Rules/Labor.lean#L43) · [minimumBreak_under_ordinary](RoppoLean/Rules/Labor.lean#L78) |
| [第34条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/049/art-034.md) | 労働時間に応じた休憩時間の長さの下限 | [minimumBreak_spec](RoppoLean/Rules/Labor.lean#L64) · [minimumBreak_mono](RoppoLean/Rules/Labor.lean#L71) · [minimumBreak_under_ordinary](RoppoLean/Rules/Labor.lean#L78) |
| [第39条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/049/art-039.md) | 年休の通常付与・時季指定の残日数と標準報酬月額方式の日額丸め | [requiredAttendance_iff](RoppoLean/Rules/Labor.lean#L106) · [normalLeave_table](RoppoLean/Rules/Labor.lean#L116) · [normalLeave_mono](RoppoLean/Rules/Labor.lean#L125) · [normalGrant_bounds](RoppoLean/Rules/Labor.lean#L133) · [normalGrant_twenty_iff](RoppoLean/Rules/Labor.lean#L139) · [designationRemaining_iff](RoppoLean/Rules/Labor.lean#L151) · [designation_for_normalGrant](RoppoLean/Rules/Labor.lean#L158) · [roundedDaily_iff](RoppoLean/Rules/Labor.lean#L171) |

## [国会法](https://laws.e-gov.go.jp/law/322AC1000000079)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第56条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/079/art-056.md) | 議員発議の賛成者数と予算を伴う法律案の特則 | [support_strict_order](RoppoLean/Rules/Constitution.lean#L247) · [upper_only_support](RoppoLean/Rules/Constitution.lean#L253) |
| [第57条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/079/art-057.md) | 修正動議の賛成者数と予算の増額等を伴う場合の特則 | [support_strict_order](RoppoLean/Rules/Constitution.lean#L247) · [upper_only_support](RoppoLean/Rules/Constitution.lean#L253) |
| [第57条の2](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/079/art-057-2.md) | 予算の修正動議を議題とする賛成者数 | [support_strict_order](RoppoLean/Rules/Constitution.lean#L247) · [upper_only_support](RoppoLean/Rules/Constitution.lean#L253) |
| [第68条の2](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/079/art-068-2.md) | 議員が憲法改正原案を発議するための賛成者数 | [support_strict_order](RoppoLean/Rules/Constitution.lean#L247) · [upper_only_support](RoppoLean/Rules/Constitution.lean#L253) |
| [第68条の4](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1947/079/art-068-4.md) | 憲法改正原案の修正動議を議題とする賛成者数 | [support_strict_order](RoppoLean/Rules/Constitution.lean#L247) · [upper_only_support](RoppoLean/Rules/Constitution.lean#L253) |

## [刑事訴訟法](https://laws.e-gov.go.jp/law/323AC0000000131)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第55条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-055.md) | 上訴期間の初日不算入と休日等が続く場合の末日の繰下げ | [nextOpen_iff](RoppoLean/Rules/CriminalProcedure.lean#L164) · [deadlineSpec](RoppoLean/Rules/CriminalProcedure.lean#L201) · [immediateNotLater](RoppoLean/Rules/CriminalProcedure.lean#L209) |
| [第351条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-351.md) | 検察官又は被告人の上訴主体としての地位 | [opposition_iff](RoppoLean/Rules/CriminalProcedure.lean#L137) · [oppositionCanOnlyRestrict](RoppoLean/Rules/CriminalProcedure.lean#L142) |
| [第353条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-353.md) | 被告人のための法定代理人又は保佐人の上訴 | [opposition_iff](RoppoLean/Rules/CriminalProcedure.lean#L137) · [oppositionCanOnlyRestrict](RoppoLean/Rules/CriminalProcedure.lean#L142) |
| [第355条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-355.md) | 被告人のための原審の代理人又は弁護人の上訴 | [opposition_iff](RoppoLean/Rules/CriminalProcedure.lean#L137) · [oppositionCanOnlyRestrict](RoppoLean/Rules/CriminalProcedure.lean#L142) |
| [第356条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-356.md) | 法定代理人・保佐人・原審の代理人等の上訴と被告人の明示の反対 | [opposition_iff](RoppoLean/Rules/CriminalProcedure.lean#L137) · [oppositionCanOnlyRestrict](RoppoLean/Rules/CriminalProcedure.lean#L142) |
| [第358条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-358.md) | 裁判告知日を基準とする上訴期間の計算 | [deadlineSpec](RoppoLean/Rules/CriminalProcedure.lean#L201) |
| [第361条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-361.md) | 放棄・取下げ又は被告人の同意が有効な場合の再度の上訴の制限 | [opposition_iff](RoppoLean/Rules/CriminalProcedure.lean#L137) |
| [第373条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-373.md) | 控訴の十四日の提起期間と即時抗告の末日との比較 | [deadlineSpec](RoppoLean/Rules/CriminalProcedure.lean#L201) · [immediateNotLater](RoppoLean/Rules/CriminalProcedure.lean#L209) |
| [第414条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-414.md) | 特別の定めがない上告への控訴の提起期間の準用 | [deadlineSpec](RoppoLean/Rules/CriminalProcedure.lean#L201) |
| [第422条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1948/131/art-422.md) | 即時抗告の三日の提起期間と控訴の末日との比較 | [deadlineSpec](RoppoLean/Rules/CriminalProcedure.lean#L201) · [immediateNotLater](RoppoLean/Rules/CriminalProcedure.lean#L209) |

## [公職選挙法](https://laws.e-gov.go.jp/law/325AC1000000100)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第9条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1950/100/art-009.md) | 国政・地方選挙の国籍・年齢・住所要件と同一都道府県内の住所特例 | [nationalVote_iff](RoppoLean/Rules/Capacity.lean#L177) · [prefectureOnly_iff](RoppoLean/Rules/Capacity.lean#L181) · [candidateImpliesNationalVote](RoppoLean/Rules/Capacity.lean#L205) |
| [第10条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1950/100/art-010.md) | 六つの公職の被選挙権の基本要件と選挙権との関係 | [candidateImpliesNationalVote](RoppoLean/Rules/Capacity.lean#L205) · [allOffices_iff](RoppoLean/Rules/Capacity.lean#L212) |

## [利息制限法](https://laws.e-gov.go.jp/law/329AC0000000100)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第1条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-001.md) | 元本別の利率区分と一年分の利息上限・超過額 | [rateBands](RoppoLean/Rules/Interest.lean#L23) · [rateAntitone](RoppoLean/Rules/Interest.lean#L31) · [excessPartition](RoppoLean/Rules/Interest.lean#L42) · [capDrops](RoppoLean/Rules/Interest.lean#L49) |
| [第2条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-002.md) | 単独貸付けでの天引利息の元本充当額 | [creditPositive](RoppoLean/Rules/Interest.lean#L57) · [creditBound](RoppoLean/Rules/Interest.lean#L63) |
| [第3条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-003.md) | みなし利息の原則と契約締結・弁済費用の例外 | [deemedPositive](RoppoLean/Rules/Interest.lean#L107) |
| [第4条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-004.md) | 賠償額の予定に対する原則の利率上限 | [damagesRates](RoppoLean/Rules/Interest.lean#L72) · [commercialBounds](RoppoLean/Rules/Interest.lean#L80) |
| [第5条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-005.md) | 営業的な追加・同時貸付けの元本合算と利息上限 | [aggregateNeverRaises](RoppoLean/Rules/Interest.lean#L91) · [simultaneousSum](RoppoLean/Rules/Interest.lean#L97) |
| [第6条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-006.md) | 営業的貸付けでの事務費用と機械利用料の除外要件 | [serviceDifference](RoppoLean/Rules/Interest.lean#L205) · [feeCriterion](RoppoLean/Rules/Interest.lean#L121) |
| [第7条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-007.md) | 営業的貸付けの賠償額の予定に対する上限の特則 | [commercialBounds](RoppoLean/Rules/Interest.lean#L80) |
| [第8条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-008.md) | 保証料上限・根保証の特則・費用区分と事前通知の条件 | [feeRoomIff](RoppoLean/Rules/Interest.lean#L138) · [fixedDuality](RoppoLean/Rules/Interest.lean#L147) · [variableConservation](RoppoLean/Rules/Interest.lean#L161) · [individualCondition](RoppoLean/Rules/Interest.lean#L240) · [feeCriterion](RoppoLean/Rules/Interest.lean#L121) · [serviceDifference](RoppoLean/Rules/Interest.lean#L205) · [noticeThresholds](RoppoLean/Rules/Interest.lean#L176) |
| [第9条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1954/100/art-009.md) | 保証料契約後の利息上限と変動利率の配分 | [fixedDuality](RoppoLean/Rules/Interest.lean#L147) · [variableConservation](RoppoLean/Rules/Interest.lean#L161) |

## [民事訴訟法](https://laws.e-gov.go.jp/law/408AC0000000109)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第95条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-095.md) | 休日等に当たる期間末日の繰下げと暦の確認範囲 | [excluded_year_end](RoppoLean/Rules/CivilProcedure.lean#L116) · [roll_iff](RoppoLean/Rules/CivilProcedure.lean#L128) · [roll_none_iff](RoppoLean/Rules/CivilProcedure.lean#L165) · [roll_stable](RoppoLean/Rules/CivilProcedure.lean#L188) |
| [第285条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-285.md) | 通常の控訴の送達後二週間の期限と期間前の提起 | [early_filing](RoppoLean/Rules/CivilProcedure.lean#L231) · [deadline_inclusive](RoppoLean/Rules/CivilProcedure.lean#L239) |
| [第368条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-368.md) | 少額訴訟の金銭請求・訴額と民訴規則223条による回数上限 | [eligible_iff](RoppoLean/Rules/CivilProcedure.lean#L34) · [over_limit_forces_transfer](RoppoLean/Rules/CivilProcedure.lean#L89) |
| [第373条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-373.md) | 被告の申述による通常手続への移行と裁判所の移行決定事由 | [transfer_by_defendant_iff](RoppoLean/Rules/CivilProcedure.lean#L69) · [transfer_order_iff](RoppoLean/Rules/CivilProcedure.lean#L81) · [over_limit_forces_transfer](RoppoLean/Rules/CivilProcedure.lean#L89) |
| [第377条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-377.md) | 少額訴訟の終局判決に対する控訴の禁止 | [no_small_appeal](RoppoLean/Rules/CivilProcedure.lean#L247) |
| [第378条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-378.md) | 少額訴訟の終局判決への異議の期限と期間前の申立て | [early_filing](RoppoLean/Rules/CivilProcedure.lean#L231) · [deadline_inclusive](RoppoLean/Rules/CivilProcedure.lean#L239) |
| [第380条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/1996/109/art-380.md) | 異議後の所定の終局判決に対する控訴の禁止 | [no_small_appeal](RoppoLean/Rules/CivilProcedure.lean#L247) |

## [会社法](https://laws.e-gov.go.jp/law/417AC0000000086)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第297条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-297.md) | 株主による総会招集請求の議決権割合の原則 | [convocation_implies_agenda](RoppoLean/Rules/Commerce.lean#L123) |
| [第303条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-303.md) | 取締役会設置会社で議題の追加請求に必要な議決権数 | [convocation_implies_agenda](RoppoLean/Rules/Commerce.lean#L123) · [agenda_minimum](RoppoLean/Rules/Commerce.lean#L128) |
| [第308条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-308.md) | 単元株式数による議決権の計算と自己株式等の除外 | [excluded_no_votes](RoppoLean/Rules/Commerce.lean#L140) · [unit_remainder](RoppoLean/Rules/Commerce.lean#L145) |
| [第309条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-309.md) | 普通決議・特別決議の定足数と賛成議決権数の原則 | [special_implies_ordinary](RoppoLean/Rules/Commerce.lean#L163) · [special_minimum](RoppoLean/Rules/Commerce.lean#L169) · [channel_invariance](RoppoLean/Rules/Commerce.lean#L178) |
| [第311条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-311.md) | 書面行使分の出席議決権数への算入 | [channel_invariance](RoppoLean/Rules/Commerce.lean#L178) |
| [第312条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-312.md) | 電磁的方法による行使分の出席議決権数への算入 | [channel_invariance](RoppoLean/Rules/Commerce.lean#L178) |
| [第319条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-319.md) | 決議省略における議決権を行使できる株主全員の同意 | [consent_gap](RoppoLean/Rules/Commerce.lean#L202) |
| [第320条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2005/086/art-320.md) | 株主総会への報告省略における株主全員の同意 | [consent_gap](RoppoLean/Rules/Commerce.lean#L202) |

## [日本国憲法の改正手続に関する法律](https://laws.e-gov.go.jp/law/419AC1000000051)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第2条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2007/051/art-002.md) | 国民投票の期日の範囲 | [referendumWindow_iff](RoppoLean/Rules/Constitution.lean#L287) |
| [第98条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2007/051/art-098.md) | 国民投票の投票総数を賛成票と反対票の和で算定 | [referendumApproval_iff](RoppoLean/Rules/Constitution.lean#L302) |
| [第126条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2007/051/art-126.md) | 国民投票の承認に必要な賛成票数 | [referendumApproval_iff](RoppoLean/Rules/Constitution.lean#L302) · [tied_referendum_fails](RoppoLean/Rules/Constitution.lean#L317) · [amendment_counts](RoppoLean/Rules/Constitution.lean#L308) |
| [第127条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2007/051/art-127.md) | 国民投票の結果の告示後の出訴期間 | [countErrorGround_iff](RoppoLean/Rules/Constitution.lean#L334) |
| [第128条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/act/2007/051/art-128.md) | 票数確定の誤りの訂正で承認結果が変わり得る条件 | [countErrorGround_iff](RoppoLean/Rules/Constitution.lean#L334) · [margin_excludes_count_error_ground](RoppoLean/Rules/Constitution.lean#L343) |

## [利息制限法施行令](https://laws.e-gov.go.jp/law/419CO0000000330)

| 原文 | 形式化した部分 | 対応する定理 |
| --- | --- | --- |
| [第1条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2007/330/art-001.md) | 債権者側で費用除外の対象となる事務の種類 | [serviceDifference](RoppoLean/Rules/Interest.lean#L205) |
| [第2条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2007/330/art-002.md) | 債権者側の機械利用料の取引額別上限 | [feeCriterion](RoppoLean/Rules/Interest.lean#L121) · [feeBoundary](RoppoLean/Rules/Interest.lean#L127) |
| [第3条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2007/330/art-003.md) | 監督対象の列挙区分数と根保証の特則の適用条件 | [supervisedCount](RoppoLean/Rules/Interest.lean#L228) · [individualCondition](RoppoLean/Rules/Interest.lean#L240) |
| [第4条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2007/330/art-004.md) | 保証人側の機械利用料の取引額別上限 | [feeCriterion](RoppoLean/Rules/Interest.lean#L121) · [feeBoundary](RoppoLean/Rules/Interest.lean#L127) |
| [第5条](https://github.com/lexifina/japan-law/blob/b4469f0c4b0a0aaf4b60d7bb9ce1b40783d3b02d/cabinet-order/2007/330/art-005.md) | 保証人側で費用除外の対象となる事務の種類 | [serviceDifference](RoppoLean/Rules/Interest.lean#L205) |
