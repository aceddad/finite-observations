"""Render historical source locators separately from the mathematical DAG."""
import json
import re
from urllib.parse import urlsplit


def bundle(code):
    start = ((int(code[1:])-1)//20)*20+1
    return f"refs-{start:03d}.md"


def locator(code):
    return f"references/{bundle(code)}#{code.lower()}"


def plain(s):
    return s.replace("[","［").replace("]","］").replace("<","＜").replace(">","＞").replace("`","′").replace("\n"," ")


def render(root, nodes):
    src = json.loads((root/"references/sources.json").read_text(encoding="utf-8"))
    docs = {}
    attached = {}
    contents = ["# 历史文献线索目录", "[如何读这些链接](../REFERENCES.md) · [机器可读版](sources.json)",
                "按摘录时的笔记标题检索。编号 L 指来源笔记，题号指研究卡片。一篇原作可能有多个页码和修订版本。"]
    for key, row in src.items():
        if not re.fullmatch(r"L[0-9]{3,}",key) or int(key[1:])<1:
            raise ValueError(key)
        title = plain(row["title"])
        name = "references/"+bundle(key)
        doc = docs.setdefault(name,["# 原文定位", "[线索目录](README.md) · [引用说明](../REFERENCES.md)",
              "以下是旧稿保留的外部链接。标题沿用当时的笔记，页码和行号按原链接保留。尚未逐条复核版本或可访问性。"])
        doc.extend(["## "+key,"**"+title+"**"])
        contents.append(f"- [{key}　{title}]({bundle(key)}#{key.lower()})　{len(row['links'])} 处")
        for field, tag in [("direct","原题稿中出现"),("related","编辑选取的对读")]:
            if row[field]:
                doc.append(tag+"　"+" · ".join(f"[{c}](../topics/{c}.md)" for c in row[field]))
            for c in row[field]:
                if c not in nodes:
                    raise ValueError(c)
                attached.setdefault(c,[]).append(f"- [{key}　{title}](../{locator(key)})　{tag}")
        section = None
        for ref in row["links"]:
            u = ref["url"]
            parts = urlsplit(u)
            if parts.scheme!="https" or not parts.hostname or parts.username or parts.password or any(t in u for t in "\n\r<> "):
                raise ValueError(key)
            if section!=ref["section"]:
                section=ref["section"]
                if section:
                    doc.append("### "+plain(section))
            text=plain(ref["label"]) or parts.hostname
            hint=parts.hostname
            if hint=="github.com":
                hint="/".join(parts.path.strip("/").split("/")[:2])
            if hint=="arxiv.org":
                hint="arXiv "+parts.path.split("/")[-1]
            url=u.replace("(","%28").replace(")","%29")
            doc.append(f"- [{text}]({url})　{hint}")
    docs["references/README.md"]=contents
    return attached,{k:"\n\n".join(v)+"\n" for k,v in docs.items()}
