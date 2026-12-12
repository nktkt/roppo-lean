"""Lossless document structure and conservative candidate extraction.

No generated formula settles the scope of a rule. Conditions, actors and
effects are spans of the source language, not asserted facts. A caller has
to establish the local scope (including cross-references and list context).
"""
from dataclasses import dataclass
import re

# Only split at unquoted full stops. Do not mistake a definition inside
# brackets or quotations for a new rule. Indices count Unicode code points.
OPEN = dict(zip("（「『【［〈《〔(", "）」』】］〉》〕)"))
CLOSE = set(OPEN.values())
PUNCT = re.compile(r"[（）」『』「【】［］〈〉《》〔〕()。]")
NUMBER = r"[一二三四五六七八九十百千万〇零元０-９0-9]+"
ARTICLE = re.compile(rf"^第{NUMBER}条(?:ノ{NUMBER}|の{NUMBER}|から第{NUMBER}条まで|の{NUMBER}から第{NUMBER}条の{NUMBER}まで)*(?:[ 　]+|$)")
PARA = re.compile(r"^[０-９0-9]+[ 　]+")
ITEM = re.compile(r"^( *)(?:- |\* )([^ 　]+)[ 　]+")
DELETED = re.compile(r"^(?:第[^　 ]{1,40}[ 　]+)?削[ 　]*除[。 ]*$")
SECTION = re.compile(r"^第[^ 　]{1,12}[章款節編目]　")
REFER = re.compile(r"前[各一二三四五六七八九十]*(?:条|項|号)|次[条項号]|同[条項号]|第[一二三四五六七八九十百千]+[条項号]|各号")
CONDITIONAL = re.compile(r"(?:場合において|場合にあって|場合に|場合|ときに|とき|ときにあって|ときにおいて|に該当するとき|に該当する場合|について|に際して|に当たって|にあたって|において|にあって|するに|したに)は、")
TOPIC = re.compile(r"(?:は、|も、)")
PROVISO = ("ただし、", "但し、", "但シ、")
EXCLUSION = ("この限りでない", "この限りではない", "この限りでないものとする", "この限りでないこととする")
# In order, more specific before less specific. The suffix is not removed from
# the effect field. This avoids producing a synthetic Japanese infinitive.
ENDINGS = (
    ("effort", ("努めなければならない", "努めるものとする", "努めることとする", "努める", "努めなければならぬ")),
    ("exclusion", EXCLUSION + ("適用しない", "適用されない", "を要しない", "必要はない")),
    ("ban", ("てはならない", "ではならない", "てはならぬ", "ことを禁止する", "を禁ずる", "てはならないものとする")),
    ("duty", ("なければならない", "なくてはならない", "なければならぬ", "義務を負う", "責任を負う", "義務を有する", "なければならないものとする")),
    ("right", ("権利を有する", "権利を有す", "請求権を有する", "権利を持つ")),
    ("deem", ("とみなす", "とみなされる", "ものとみなす", "ものと推定する", "と推定する", "と看做す")),
    ("apply", ("を準用する", "に準用する", "て準用する", "し準用する", "れ準用する", "を適用する", "に適用する", "の例による", "を適用するものとする")),
    ("delegation", ("令で定める", "規則で定める", "法律で定める", "条例で定める", "規程で定める", "に委任する")),
    ("definition", ("をいう", "をいふ", "を指す", "をいうものとする", "を意味する")),
    ("commencement", ("施行する", "施行される", "効力を生ずる")),
    ("repeal", ("を廃止する", "廃止する", "効力を失う", "効力を失ふ")),
    ("sanction", ("に処する", "を併科する", "罰金刑を科する", "を科する", "に処す")),
    ("permission", ("ことができる", "ことが出来る", "を許す", "てもよい")),
    ("power", ("権限を有する", "権能を有する", "をつかさどる", "を掌理する", "を所掌する")),
    ("declaration", ("ものとする", "とする", "こととする", "ところによる", "を置く", "である",
                     "となる", "を有する", "に属する", "効力を有しない", "効力を生じない",
                     "を妨げない", "できない", "消滅する", "に限る", "が任命する",
                     "に従う", "しなければならないこと", "はない", "から成る", "を行う")),
)
AUTHORITY = re.compile(r"(?:大臣|長官|知事|市町村長|内閣|裁判所|委員会|行政庁|主務官庁|金融庁|都道府県|地方公共団体)(?:又は[^、]{1,30})?$")
LIST_JOIN = re.compile(r"(?:次(?:の各号|に掲げるもの)の|次の各号に掲げる要件の)(いずれかに|いずれにも|すべてに|全てに)(?:該当する|該当した|適合する|適合した|該当すると認める)")
BLOCKS = {"article", "paragraph", "item", "text"}


def kind_for(path):
    if path.startswith("art-") and path.endswith(".md"):
        return "article"
    if path == "main.md":
        return "main"
    if path.startswith("suppl/"):
        return "supplement"
    if path.startswith(("appdx/", "main-appdx/")):
        return "appendix"
    if path == "preamble.md":
        return "preamble"
    return "other"


def split_sentences(raw, start):
    """Return contiguous spans plus a marker for uncertain quote balance."""
    closers = []
    cut = start
    result = []
    mismatch = False
    for m in PUNCT.finditer(raw, start):
        c = m[0]
        if c in OPEN:
            closers.append(OPEN[c])
        elif c in CLOSE:
            if not closers or closers[-1] != c:
                mismatch = True
            else:
                closers.pop()
        elif not closers:
            result.append((cut, m.end()))
            cut = m.end()
    if cut < len(raw):
        result.append((cut, len(raw)))
    return result, bool(mismatch or closers)


def mask_nested(text):
    """Mask internal punctuation without changing character offsets."""
    if not any(c in text for c in OPEN):
        return text
    depth = 0
    buf, last = [], 0
    for m in PUNCT.finditer(text):
        if m[0] in OPEN:
            if not depth:
                buf.append(text[last:m.start()])
                last = m.start()
            depth += 1
        elif m[0] in CLOSE and depth:
            depth -= 1
            if not depth:
                buf.append("□" * (m.end() - last))
                last = m.end()
    return "".join(buf) + text[last:]


def atom(s):
    # Reserved operators are escaped in atom strings only. L always retains
    # their original positions, even for mathematical symbols in tables.
    return s.replace("∧", "〈AND記号〉").replace("∥", "〈平行記号〉")


def conditional(text):
    """Only co-ordinate complete temporal/case predicates at the outer level."""
    visible = mask_nested(text)
    parts = []
    op = None
    pos = 0
    for match in re.finditer(r"(?:(?<=とき)|(?<=場合))、(又は|若しくは|かつ、?)", visible):
        current = "∧" if match[1].startswith("かつ") else "∥"
        if op and op != current:
            return atom(text)
        op = current
        parts.append(atom(text[pos:match.start()]))
        pos = match.end()
    if parts and visible.endswith(("とき", "場合")) and pos < len(text):
        return op.join(parts + [atom(text[pos:])])
    return atom(text)


@dataclass
class Claim:
    mode: str
    start: int
    end: int
    actor: str
    guard: str
    exception: str
    effect: str
    flags: list

    def row(self):
        return "\t".join(("R", self.mode, str(self.start), str(self.end), self.actor,
                          self.guard, self.exception, self.effect, ",".join(self.flags))) + "\n"


@dataclass
class Line:
    role: str
    parent: int
    raw: str
    claims: list


def mode_for(text, actor):
    if text.endswith("施行する") and not re.search("から施行する$|より施行する$|に施行する$", text):
        # 事業を施行する etc. is not about entry into force.
        return "opaque"
    for mode, suffix in ENDINGS:
        if text.endswith(suffix):
            if mode == "permission" and AUTHORITY.search(actor):
                return "power"
            return mode
    return "opaque"


def extract(raw, role, a, b, unbalanced):
    original = raw[a:b].strip()
    text = original.removesuffix("。")
    flags = ["item"] if role == "item" else []
    if text.startswith(PROVISO):
        flags.append("proviso")
        text = text[4:] if text.startswith("ただし、") else text[3:]
    if REFER.search(text):
        flags.append("reference")
    if "にかかわらず" in text or "にかかわらず" in raw[:a]:
        flags.append("override")
    if "を除く" in text or "を除き" in text or "のほか" in text:
        flags.append("qualification")
    if unbalanced or not text or len(text)>8192:
        flags.append("unbalanced" if unbalanced else "unresolved")
        return Claim("opaque", a, b, "", "", "", original or raw[a:b], flags)

    s = mask_nested(text)
    actor = guard = ""
    # Subject is a grammatical topic. It need not denote a legal person.
    # Handle both subject-before-condition and condition-before-subject.
    for _ in range(2):
        t = TOPIC.search(s)
        if not t or not s[t.end():]:
            break
        cond = CONDITIONAL.search(s)
        if cond and cond.end() == t.end() and not guard:
            guard = conditional(text[:t.start()])
        elif not actor and t.start() > 0 and "、" not in s[:t.start()] and not (cond and cond.end()==t.end()):
            actor = text[:t.start()]
        else:
            break
        text, s = text[t.end():], s[t.end():]
    if role == "item" and not guard and "　" in text:
        split = s.find("　")
        if split>0 and s[:split].endswith(("場合","とき")) and text[split+1:]:
            guard = conditional(text[:split])
            text = text[split+1:]
            flags.append("case")
    if "proviso" in flags and not guard and not actor:
        for end in EXCLUSION:
            if text.endswith("は、" + end):
                guard = conditional(text[:-(len(end)+2)])
                text = end
                break
    mode = mode_for(text, actor)
    if mode == "opaque" and "case" in flags:
        mode = "declaration"
    if not guard and not actor:
        flags.append("implicit")
    if mode == "opaque":
        flags.append("unresolved")
    return Claim(mode, a, b, actor, guard, "", text.strip() or original, flags)


def claims_for(line, start, role):
    spans, unbalanced = split_sentences(line, start)
    claims = [extract(line, role, a, b, unbalanced) for a, b in spans if line[a:b].strip()]
    for i, item in enumerate(claims):
        if i and "proviso" in item.flags:
            prior = claims[i-1]
            if item.effect in EXCLUSION and (item.guard or item.actor):
                prior.exception = item.guard or atom(item.actor)
                if item.guard and item.actor:
                    # Preserve both in one uninterpreted predicate when the
                    # actor of an exception is needed to interpret it.
                    prior.exception = atom(line[item.start:item.end])
                prior.flags.append("exception")
                item.flags.append("previous")
            else:
                # A proviso may create an independent duty, rather than just
                # subtract cases. No priority is inferred without review.
                prior.flags.append("review-proviso")
    return claims


def structure(kind, rel, text):
    current = 0
    item_stack = {}
    rows = []
    by_parent = {}
    for idx, raw in enumerate(text[:-1].split("\n"), 1):
        start = parent = 0
        if not raw.strip():
            role = "blank"
        elif rel in {"title.md", "toc.md"}:
            role = "meta"
        elif raw.startswith("#") or SECTION.match(raw):
            role = "heading"
            item_stack.clear()
            current = 0
        elif raw.lstrip().startswith("|"):
            role, parent = "table", current
        elif DELETED.fullmatch(raw):
            role = "deleted"
            if ARTICLE.match(raw):
                current = 0
            item_stack.clear()
        elif raw.startswith("（") and raw.endswith("）") and "。" not in raw and "　" not in raw:
            role = "caption"
        elif m := ITEM.match(raw):
            role = "item"
            depth = len(m[1])
            item_stack = {k:v for k,v in item_stack.items() if k<depth}
            parent = item_stack[max(item_stack)] if item_stack else current
            item_stack[depth] = idx
            start = m.end()
            if parent:
                by_parent.setdefault(parent, []).append(idx)
        else:
            item_stack.clear()
            if m := ARTICLE.match(raw):
                role = "article"
                start = m.end()
            elif m := PARA.match(raw):
                role = "paragraph"
                start = m.end()
            else:
                role = "paragraph" if kind in ("article","main","supplement") else "text"
            current = idx
        if not raw[start:].strip():
            start = 0
        clauses = claims_for(raw, start, role) if role in BLOCKS else []
        rows.append(Line(role, parent, raw, clauses))

    for parent, ids in by_parent.items():
        root = rows[parent-1]
        if not root.claims:
            continue
        for claim in root.claims:
            raw = root.raw[claim.start:claim.end]
            m = LIST_JOIN.search(mask_nested(raw))
            if not m:
                continue
            claim.flags.append("enumeration")
            # Expanding an inconsistent list or independent exceptions into a
            # conjunction would strengthen the condition. Retain the reference.
            if len(ids) > 50 or any(i in by_parent or len(rows[i-1].claims) != 1 for i in ids):
                continue
            items = [rows[i-1].raw[rows[i-1].claims[0].start:].removesuffix("。") for i in ids]
            if sum(map(len,items)) > 4000 or not all(items):
                continue
            phrase = raw[m.start():m.end()]
            # Only substitute when the predicate is the whole condition.
            if claim.guard not in {phrase+"とき",phrase+"場合",phrase+"ときに",phrase+"場合に"}:
                continue
            op = "∥" if m[1]=="いずれかに" else "∧"
            claim.guard = op.join(atom(x) for x in items)
            claim.flags.append("any-of" if op=="∥" else "all-of")
    return rows
