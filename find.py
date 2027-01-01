"""Small offline query interface to the catalogue, Python 3.11+."""
import argparse
import json
import sys
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load():
    return json.loads((ROOT / "INDEX.json").read_text(encoding="utf-8"))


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


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description="Finite Observations · 按编号、关键词或前提查找")
    p.add_argument("query", help="编号或空格分隔的关键词")
    p.add_argument("--json", action="store_true", help="返回单条或搜索命中的 JSON 数组")
    p.add_argument("--to", help="沿数学前提找最短路径，两个参数均需题号")
    p.add_argument("--limit", type=int, default=12)
    args = p.parse_args()
    if args.limit < 1:
        p.error("--limit 应大于零")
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
            rows.append(dict(code=c, card=card, snapshot=data["snapshot"], **v, used_by=reverse(nodes, c)))
            continue
        print(f"{c}  {v['title']}  ·  {v['status']}  ·  {card}")
        if key or len(hits) == 1:
            print(v["note"])
            if v["caution"]:
                print("注意　" + v["caution"])
            a = v.get("attachment")
            print("本版　" + (a["label"]+"  "+a["path"] if a else "仅索引，未附原证明"))
            print("数学前提　" + (" ".join(v["requires"]) or "未登记"))
            print("直接用于　" + (" ".join(reverse(nodes, c)) or "未登记"))
            print("背景参考　" + (" ".join(v["background"]) or "未登记"))
    if args.json:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
    elif len(hits) != 1:
        print(f"共 {len(hits)} 项，显示前 {min(args.limit,len(hits))} 项。用 --limit 调整。")
    return 0 if hits else 1


if __name__ == "__main__":
    raise SystemExit(main())
