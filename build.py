"""Derive the Markdown cards, roadmap and offline reader from INDEX.json."""
import argparse
import json
import re
from graphlib import TopologicalSorter
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
catalogue = runpy.run_path(str(ROOT/"find.py"))
load = catalogue["load"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def github_inline_math(text):
    """Protect TeX punctuation from Markdown unescaping in generated cards."""
    text = re.sub(r"([，。；：！？])(?=\$[^$\s])", r"\1 ", text)
    return re.sub(r"\$([^$\x60\n]*\\[{}|][^$\x60\n]*)\$", r"$`\1`$", text)


def render(data):
    nodes = data["topics"]
    recent = {c:v for c,v in nodes.items() if v["group"]=="FO"}
    for code,v in recent.items():
        require(re.fullmatch("FO[0-9]{2,}",code) and "attachment" in v and v["date"], code)
        for path in v["files"].values():
            require(re.fullmatch(r"[\w./-]+",path) and (ROOT/path).resolve().is_relative_to(ROOT)
                    and (ROOT/path).is_file(), f"resource {code}")
    groups = {g["id"]: g for g in data["groups"]}
    require(data["schema"] == 1 and len(groups) == len(data["groups"]), "invalid schema/groups")
    require(len({c.casefold() for c in nodes}) == len(nodes), "duplicate case-insensitive id")
    used = {c:{} for c in nodes}
    for c, v in nodes.items():
        require(re.fullmatch("[A-Za-z0-9-]+",c) and v["group"] in groups, c)
        require(v["status"] and v["note"] and v["title"], c)
        for k in ("background", "requires"):
            require(c not in v[k] and v[k].keys() <= nodes.keys(), f"dangling edge {c} {k}")
        for p, why in v["requires"].items():
            used[p][c] = why
        if "attachment" in v:
            path = v["attachment"]["path"]
            require(re.fullmatch(r"[\w./-]+",path) and (ROOT/path).resolve().is_relative_to(ROOT)
                    and (ROOT/path).is_file(), f"attachment {c}")
    list(TopologicalSorter({k: v["requires"] for k,v in nodes.items()}).static_order())
    bridges = {c:[] for c in nodes}
    for b in data["bridges"]:
        for c in (b["old"], b["new"]):
            bridges[c].append(b)

    references = runpy.run_path(str(ROOT/"tools/bibliography.py"))
    ref_catalog, ideas = catalogue["annotate"](nodes)
    attached, documents = references["render"](ref_catalog,nodes)
    yield from documents.items()


    related = {c:[] for c in nodes}
    intro = ["# 灵感手记 · 当初为什么往这里找？",
             "[首页](README.md) · [下一题](NEXT.md) · [文献与先行工作](REFERENCES.md) · [结构化记录](ideas.json)",
             "按当时的探索笔记和后续讨论回顾。保留最初的图像、改变判断的证据和下次可问的问题。发起人指提出项目的研究伙伴，共同表示起意和检验由双方接续。归属描述这次探索的过程，不能用来判定数学优先权。",
             "H 编号按收录顺序长期保留。每条的最后一问都是研究备选，未查新，也未自动启动。核验范围请以对应题卡和原始证明为准。这里只记灵感关联，不增加数学前提。",
             "可从 [折纸](#h09)、[循环群](#h17)、[数组](#h18)、[八个格子](#h19) 或 [下一题的来路](#h25) 开始。"]
    entries = []
    for h,v in ideas.items():
        require(re.fullmatch(r"H[0-9]{2,}",h) and v["topics"] and set(v["topics"]) <= nodes.keys(),h)
        require(all(v[f].strip() for f in ("title","origin","idea","record","next")), h)
        intro.append(f"- [{h}　{v['title']}](#{h.lower()}) · {v['origin']}")
        refs = " · ".join(f"[{c}](topics/{c}.md)" for c in v["topics"])
        entries.extend(["## "+h, f"**{v['title']}**　·　{v['origin']}", v["idea"],
                        "**后来发现**　"+v["record"], "**如果再走一步**　"+v["next"],refs])
        for c in v["topics"]:
            related[c].append(f"[{h}　{v['title']}](../IDEAS.md#{h.lower()})")
    yield "IDEAS.md","\n\n".join(intro[:5]+["\n".join(intro[5:])]+entries)+"\n"

    def item(c, folder=""):
        return f"[{c}　{nodes[c]['title']}]({folder}{c}.md)"

    for c,v in nodes.items():
        g = groups[v["group"]]
        out = [f"# {c}　{v['title']}", "[首页](../README.md) · [总目录](../ROADMAP.md) · [证据说明](../EVIDENCE.md)",
               g["title"]+" / "+v["section"], v["note"], "**原记录状态**　"+v["status"]]
        if c in recent:
            out[1] = "[首页](../README.md) · [后续研究](../RESULTS.md) · [证据说明](../EVIDENCE.md)"
            out[-1] = "**证据**　"+v["status"]
        if v["caution"]:
            out.append("> "+v["caution"])
        a = v.get("attachment")
        out.append(f"**随附材料**　[{a['label']}](../{a['path']})" if a
                   else "**仅索引**　本版未附这项的原始证明或实验。引用时请注明证据范围。")
        if v.get("files"):
            out.append(" · ".join(f"[{label}](../{path})" for label,path in v["files"].items()))
        if c in attached:
            out += ["## [原文线索](../REFERENCES.md)", "\n".join(attached[c]),
                    "原稿引用和编辑对读都需回查原作，以下单列数学前提。"]
        if related[c]:
            out += ["## 灵感与后续问题", " · ".join(related[c])]
        for title, items in [("本题用到的数学前提",v["requires"]),("直接用到本题的研究",used[c]),
                             ("背景参考",v["background"])]:
            out += ["## "+title, "\n".join("- "+item(k)+("　"+why if why else "")
                                       for k,why in items.items()) or "快照中未登记。"]
        if later := catalogue["continuations"](nodes,c):
            out += ["## 后续对读（背景联系）",
                    "\n".join("- "+item(k)+"　"+why for k,why in later.items())]
        if bridges[c]:
            out.append("## 跨方向对读")
            for b in bridges[c]:
                other = b["old"] if c==b["new"] else b["new"]
                out += [f"### {b['title']}", b["type"]+" · "+item(other),
                        github_inline_math(b["note"]), github_inline_math(b["detail"])]
        version = "后续研究 · "+v["date"] if c in recent else f"快照 {data['snapshot']} · {data['date']}"
        out += [f"---\n\n{version} · [贡献或勘误](../CONTRIBUTING.md)"]
        yield "topics/"+c+".md", "\n\n".join(out)+"\n"

    road = ["# 从问题找研究", "[首页](README.md) · [证据范围](EVIDENCE.md) · [待研究问题](OPEN_PROBLEMS.md)",
            f"快照 {data['snapshot']}，共 {len(nodes)-len(recent)} 个主题。另见[后续研究](RESULTS.md)。状态取自原记录。随附材料在各题正文开头另列。"]
    for gid,g in groups.items():
        if gid=="FO":
            continue
        entries = [c for c,v in nodes.items() if v["group"] == gid]
        road += [f"## {gid}　{g['title']}（{len(entries)}）", "**"+g["question"]+"**　"+g["description"]]
        for part in dict.fromkeys(nodes[c]["section"] for c in entries):
            road += ["### "+part, "\n".join("- "+item(c,"topics/")+"　"+nodes[c]["status"]
                     for c in entries if nodes[c]["section"]==part)]
    road += ["## 跨方向对读", "以下连线仅作阅读提示。具体假设与关系类型见卡片。"]
    for b in data["bridges"]:
        road.append(f"- [{b['old']}](topics/{b['old']}.md) ↔ [{b['new']}](topics/{b['new']}.md)　{b['title']}")
    yield "ROADMAP.md", "\n\n".join(road)+"\n"
    latest=["# 后续研究 · 从问题到证据",
            "[首页](README.md) · [研究路线与复验](GUIDE.md) · [原 326 题](ROADMAP.md) · [数据](results.json) · [未决问题](NEXT.md)",
            f"后续研究共 {len(recent)} 个主题。原始工作簿快照 2746 独立保存。直接前提共 {sum(len(v['requires']) for v in recent.values())} 条，背景关系共 {sum(len(v['background']) for v in recent.values())} 条。书面论证和 Lean 核验分开标明。",
            " · ".join(f"[{part}](#{part})" for part in dict.fromkeys(v["section"] for v in recent.values()))]
    for part in dict.fromkeys(v["section"] for v in recent.values()):
        latest.append("## "+part)
        for code,t in recent.items():
            if t["section"]!=part:
                continue
            links={t["attachment"]["label"]:t["attachment"]["path"], **t["files"]}
            files=" · ".join(f"[{lab}]({path})" for lab,path in links.items())
            deps=" · ".join(f"[{k}](topics/{k}.md)" for k in t["requires"])
            latest.extend(["### "+item(code,"topics/"),t["note"],"**"+t["status"]+"**　"+t["caution"],files])
            if deps:
                latest.append("直接前提　"+deps)
    yield "RESULTS.md", "\n\n".join(latest)+"\n"
    payload = json.dumps(data,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c").replace("&",r"\u0026")
    template = (ROOT/"tools/reader.template.html").read_text(encoding="utf-8")
    require(template.count("@@IDEAS@@")==1, "idea placeholder")
    template = template.replace("@@IDEAS@@",json.dumps(ideas,ensure_ascii=False).replace("<",r"\u003c").replace("&",r"\u0026"))
    require(template.count("@@DATA@@")==1, "reader placeholder")

    ref_data = json.dumps(ref_catalog,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c").replace("&",r"\u0026")
    require(template.count("@@SOURCES@@")==1, "sources placeholder")
    yield "index.html", template.replace("@@DATA@@", payload).replace("@@SOURCES@@",ref_data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    sources = dict(render(load()))
    for path, text in sources.items():
        file = ROOT/path
        if args.check:
            require(file.is_file() and file.read_text(encoding="utf-8")==text, "out of date: "+path)
        else:
            file.parent.mkdir(exist_ok=True,parents=True)
            file.write_text(text,encoding="utf-8",newline="\n")
    extra = {p.name for p in (ROOT/"topics").glob("*.md") if "topics/"+p.name not in sources}
    require(not extra, f"inspect old cards {extra}")
    print("OK", len(sources), "derived files")


if __name__=="__main__":
    main()
