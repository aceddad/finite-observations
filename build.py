"""Derive the Markdown cards, roadmap and offline reader from INDEX.json."""
import argparse
import json
import re
from graphlib import TopologicalSorter
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
load = runpy.run_path(str(ROOT/"find.py"))["load"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def render(data):
    nodes = data["topics"]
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
    attached, documents = references["render"](ROOT,nodes)
    yield from documents.items()

    def item(c, folder=""):
        return f"[{c}　{nodes[c]['title']}]({folder}{c}.md)"

    for c,v in nodes.items():
        g = groups[v["group"]]
        out = [f"# {c}　{v['title']}", "[首页](../README.md) · [总目录](../ROADMAP.md) · [证据说明](../EVIDENCE.md)",
               g["title"]+" / "+v["section"], v["note"], "**原记录状态**　"+v["status"]]
        if v["caution"]:
            out.append("> "+v["caution"])
        a = v.get("attachment")
        out.append(f"**随附材料**　[{a['label']}](../{a['path']})" if a
                   else "**仅索引**　本版未附这项的原始证明或实验。引用时请注明证据范围。")
        if c in attached:
            out += ["## [原文线索](../REFERENCES.md)", "\n".join(attached[c]),
                    "原稿引用和编辑对读都需回查原作，以下单列数学前提。"]
        for title, items in [("本题用到的数学前提",v["requires"]),("直接用到本题的研究",used[c]),
                             ("背景参考",v["background"])]:
            out += ["## "+title, "\n".join("- "+item(k)+("　"+why if why else "")
                                       for k,why in items.items()) or "快照中未登记。"]
        if bridges[c]:
            out.append("## 跨方向对读")
            for b in bridges[c]:
                other = b["old"] if c==b["new"] else b["new"]
                out += [f"### {b['title']}", b["type"]+" · "+item(other), b["note"], b["detail"]]
        out += [f"---\n\n快照 {data['snapshot']} · {data['date']} · [贡献或勘误](../CONTRIBUTING.md)"]
        yield "topics/"+c+".md", "\n\n".join(out)+"\n"

    road = ["# 从问题找研究", "[首页](README.md) · [证据范围](EVIDENCE.md) · [待研究问题](OPEN_PROBLEMS.md)",
            f"快照 {data['snapshot']}，共 {len(nodes)} 个主题。状态取自原记录。随附材料在各题正文开头另列。"]
    for gid,g in groups.items():
        entries = [c for c,v in nodes.items() if v["group"] == gid]
        road += [f"## {gid}　{g['title']}（{len(entries)}）", "**"+g["question"]+"**　"+g["description"]]
        for part in dict.fromkeys(nodes[c]["section"] for c in entries):
            road += ["### "+part, "\n".join("- "+item(c,"topics/")+"　"+nodes[c]["status"]
                     for c in entries if nodes[c]["section"]==part)]
    road += ["## 跨方向对读", "以下连线仅作阅读提示。具体假设与关系类型见卡片。"]
    for b in data["bridges"]:
        road.append(f"- [{b['old']}](topics/{b['old']}.md) ↔ [{b['new']}](topics/{b['new']}.md)　{b['title']}")
    yield "ROADMAP.md", "\n\n".join(road)+"\n"
    payload = json.dumps(data,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c").replace("&",r"\u0026")
    template = (ROOT/"tools/reader.template.html").read_text(encoding="utf-8")
    require(template.count("@@DATA@@")==1, "reader placeholder")
    refs = json.loads((ROOT/"references/sources.json").read_text(encoding="utf-8"))
    ref_data = json.dumps(refs,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c").replace("&",r"\u0026")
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
