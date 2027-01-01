"""Small offline query interface to the catalogue, Python 3.11+."""
import argparse
import json
import sys
import runpy
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read_data(name):
    return json.loads((ROOT/name).read_text(encoding="utf-8"))


def load(archive_only=False):
    data = read_data("INDEX.json")
    if archive_only:
        return data
    supplement = read_data("results.json")
    group = supplement["group"]
    if (supplement["schema"] != 1 or group["id"] != "FO"
            or any(k in data["topics"] or v["group"] != "FO" for k,v in supplement["topics"].items())):
        raise ValueError("invalid supplement or ID collision")
    data["groups"].append(group)
    data["topics"] = {**supplement["topics"], **data["topics"]}
    return data


def annotate(nodes):
    """Link only the combined view. No changes to the archived source files."""
    bibliography = read_data("references/sources.json")
    ideas = read_data("ideas.json")
    for code,v in nodes.items():
        for ref in v.get("sourceIds", []):
            if code not in bibliography[ref]["direct"]:
                bibliography[ref]["direct"].append(code)
        for h in v.get("ideas", []):
            if code not in ideas[h]["topics"]:
                ideas[h]["topics"].append(code)
    return bibliography,ideas


def matches(nodes, query):
    q = query.casefold().strip()
    for code in nodes:
        if code.casefold() == q:
            return [code]
    found = []
    for k, v in nodes.items():
        corpus = " ".join([k, v["title"], v["section"], v["note"], v["status"],
                           *v["keywords"]]).casefold()
        if all(w in corpus for w in q.split()):
            found.append(k)
    return found


def reverse(nodes, code):
    return {c: v["requires"][code] for c, v in nodes.items() if code in v["requires"]}


def continuations(nodes, code):
    """Backlinks labelled as context only, excluded from prerequisite paths."""
    return {key:t["background"][code] for key,t in nodes.items()
            if t["group"]=="FO" and code in t["background"]}


def shortest(nodes, start, end):
    queue = deque([[start]])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == end:
            return path
        for n in nodes[path[-1]]["requires"]:
            if n not in seen:
                seen.add(n)
                queue.append(path + [n])
    return []


def sources(query, limit, as_json):
    nodes = load()["topics"]
    catalog, _ = annotate(nodes)
    locator = runpy.run_path(str(ROOT/"tools/bibliography.py"))["locator"]
    query = query.casefold().strip()
    ids = {k.casefold() for k in nodes}
    source_ids = {k.casefold() for k in catalog}
    rows = []
    for key, page in catalog.items():
        tags = page["direct"] + page["related"]
        for ref in page["links"]:
            if query in ids:
                if query not in (t.casefold() for t in tags):
                    continue
            elif query in source_ids:
                if key.casefold()!=query:
                    continue
            elif not all(w in " ".join([page["title"], *ref.values()]).casefold() for w in query.split()):
                continue
            rows.append(dict(source=key, path=locator(key), title=page["title"],
                             direct=page["direct"], related=page["related"], **ref))
    if as_json:
        print(json.dumps(rows[:limit],ensure_ascii=False,indent=2))
    else:
        for r in rows[:limit]:
            print(r["source"], " · ".join(filter(None, (r["title"], r["section"], r["label"]))))
            print(r["url"])
        print(f"共 {len(rows)} 处历史定位，显示 {min(limit,len(rows))} 处。原题引用与编辑对读见来源页。")
    return 0 if rows else 1


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description="Finite Observations · 按编号、关键词或前提查找")
    p.add_argument("query", help="编号或空格分隔的关键词")
    p.add_argument("--json", action="store_true", help="返回单条或搜索命中的 JSON 数组")
    p.add_argument("--to", help="沿数学前提找最短路径，两个参数均需题号")
    p.add_argument("--limit", type=int, default=12)
    p.add_argument("--refs", action="store_true", help="按题号、L 编号、出处、标签或 URL 查历史文献线索")
    p.add_argument("--ideas", action="store_true", help="按题号、H 编号或关键词回查灵感")
    args = p.parse_args()
    if args.limit < 1:
        p.error("--limit 应大于零")
    if args.ideas:
        if args.refs or args.to:
            p.error("--ideas 单独使用")
        nodes = load()["topics"]
        _, ideas = annotate(nodes)
        q = args.query.strip().casefold()
        codes = {k.casefold() for k in nodes}
        rows = []
        for h,v in ideas.items():
            text = " ".join([h,v["origin"],v["title"],v["idea"],v["record"],v["next"],*v["topics"]]).casefold()
            if q in codes:
                if q not in {k.casefold() for k in v["topics"]}:
                    continue
            elif not all(w in text for w in q.split()):
                continue
            rows.append(dict(id=h,path="IDEAS.md#"+h.lower(),**v))
        if args.json:
            print(json.dumps(rows[:args.limit],ensure_ascii=False,indent=2))
        else:
            for r in rows[:args.limit]:
                print(r["id"], r["title"], "·", r["origin"], "·", " ".join(r["topics"]))
                print(r["idea"],r["record"],r["next"],sep="\n")
            print(f"共 {len(rows)} 条灵感。")
        return 0 if rows else 1
    if args.refs:
        if args.to:
            p.error("--refs 与 --to 分开使用")
        return sources(args.query, args.limit, args.json)
    data = load()
    nodes = data["topics"]
    names = {c.casefold(): c for c in nodes}
    key = names.get(args.query.strip().casefold())
    if args.to:
        target = names.get(args.to.strip().casefold())
        if not key or not target:
            p.error("请使用已登记的题号")
        route = shortest(nodes, key, target)
        print(json.dumps(route) if args.json else " → ".join(route) or "未登记这条前提路径")
        return 0 if route else 1
    hits = matches(nodes, args.query)
    rows = []
    for c in hits[:args.limit]:
        v = nodes[c]
        card = "topics/" + c + ".md"
        if args.json:
            rows.append(dict(code=c, card=card, snapshot=None if v["group"]=="FO" else data["snapshot"], **v, used_by=reverse(nodes, c),
                             context_for=continuations(nodes,c)))
            continue
        print(f"{c}  {v['title']}  ·  {v['status']}  ·  {card}")
        if key or len(hits) == 1:
            print(v["note"])
            if v["caution"]:
                print("注意　" + v["caution"])
            a = v.get("attachment")
            print("本版　" + (a["label"]+"  "+a["path"] if a else "仅索引，未附原证明"))
            for label, path in v.get("files",{}).items():
                print(label+"　"+path)
            print("数学前提　" + (" ".join(v["requires"]) or "未登记"))
            print("直接用于　" + (" ".join(reverse(nodes, c)) or "未登记"))
            print("背景参考　" + (" ".join(v["background"]) or "未登记"))
            if related := continuations(nodes,c):
                print("后续对读　" + " ".join(related))
    if args.json:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    elif len(hits) != 1:
        print(f"共 {len(hits)} 项，显示前 {min(args.limit,len(hits))} 项。用 --limit 调整。")
    return 0 if hits else 1


if __name__ == "__main__":
    raise SystemExit(main())
