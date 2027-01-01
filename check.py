"""Read-only release checks. Uses Python 3.11+ standard library only."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote
import runpy

ROOT = Path(__file__).resolve().parent


def expect(ok, label):
    if not ok:
        raise ValueError(label)


def run(name, *args):
    return subprocess.check_output([sys.executable, "-IB", "-X", "utf8", name, *args],
                                   cwd=ROOT, encoding="utf-8")


def math_markup(path, text):
    """GitHub's Markdown parser can strip TeX escapes before MathJax sees them."""
    # Keep the display math in fenced blocks and protect fragile inline math
    # with GitHub's dollar + code span syntax.
    blocks = re.findall(r"(?ms)^```math\n(.+?)\n```$", text)
    for block in blocks:
        expect(r"\operatorname" not in block, (path, "use mathrm for operators on GitHub"))
    expect(not re.search(r"[，。；：！？]\$[^$\s]", text), (path, "space before inline math"))
    expect(len(blocks) == text.count("```math"), (path, "unclosed math block"))
    for fragment in re.findall(r"\$\$([\s\S]+?)\$\$|\$([^`$\n]+)\$", text):
        expect(not re.search(r"\\[{}|,\\]", "".join(fragment)), (path, "unprotected TeX escape"))
    return blocks


def links():
    docs = [f for f in ROOT.rglob("*.md") if not set(f.relative_to(ROOT).parts)&{".lake",".git"}]
    total = 0
    display = {}
    for f in docs:
        text = f.read_text(encoding="utf-8")
        display[f.relative_to(ROOT).as_posix()] = math_markup(f, text)
        for url in re.findall(r"\]\(([^)\n]+)\)", text):
            if url.startswith("https://"):
                continue
            path = f.resolve() if url.startswith("#") else (f.parent/unquote(url.split("#")[0])).resolve()
            expect(path.is_relative_to(ROOT) and path.is_file(), (f.name,url))
            total += 1
    expect(display["README.md"] and display["README.md"] == display["README.en.md"],
           "the overview formulas must be present and match")
    print(len(docs), "Markdown files,", total, "relative links,", sum(map(len,display.values())), "math blocks OK")


def hashes():
    base = ROOT/"lean/SharpTV"
    report = json.loads((base/"verification.json").read_text(encoding="utf-8"))
    checks = dict(report["sha256_utf8_lf"])
    checks["audit/Replay.lean"] = report["audit_sha256_utf8_lf"]
    actual = {f.relative_to(base).as_posix() for f in base.rglob("*.lean") if ".lake" not in f.parts}
    expect(actual == set(checks) and len(actual) == 24, "Lean file set")
    for name, digest in checks.items():
        actual = hashlib.sha256((base/name).read_text(encoding="utf-8").encode("utf-8")).hexdigest()
        expect(digest == actual, "Lean LF checksum: "+name)
    expect(report["mathlib"] in (base/"lakefile.toml").read_text(encoding="utf-8"), "Mathlib revision")
    print("SharpTV: 23 source modules + replay checksum OK (no Lean build)")


def audited_sources(name, count):
    base = ROOT/"lean"/name
    report = json.loads((base/"verification.json").read_text(encoding="utf-8"))
    digests = report["sha256_utf8_lf"]
    local = {p.relative_to(base).as_posix() for p in base.rglob("*.lean") if ".lake" not in p.parts}
    expect(local == {k for k in digests if k.endswith(".lean")}, name+" file set")
    for file, expected in digests.items():
        h = hashlib.sha256((base/file).read_text(encoding="utf-8").encode()).hexdigest()
        expect(h==expected, name+" source mismatch: "+file)
    expect(len(report["axioms"])==count and all("sorryAx" not in line for line in report["axioms"]),
           name+" audit record")
    print(name, "source and audit hashes OK (no Lean build)")


def main():
    print(run("build.py","--check").strip())
    api = runpy.run_path(str(ROOT/"find.py"))
    data = api["load"](archive_only=True)
    nodes = data["topics"]
    counts = [len(nodes),len(data["groups"]),len(data["bridges"])]
    for field in ["requires","background"]:
        edges = [(v,nodes[k]) for v in nodes.values() for k in v[field]]
        counts.extend((len(edges),sum(a["group"]!=b["group"] for a,b in edges)))
    expect(counts==[326,6,9,532,139,598,243], counts)
    expect(api["shortest"](nodes,"Y8","S9")==["Y8","Y5","S9"], "Y8 chain")
    expect("S5" in nodes["S9"]["background"] and not api["shortest"](nodes,"S9","S5"), "background leak")
    expect(len(api["reverse"](nodes,"S9"))==12, "reverse references")
    all_nodes = api["load"]()["topics"]
    new = set(all_nodes)-set(nodes)
    expect(len(new)>=24 and all(k.startswith("FO") for k in new),"supplement")
    guide=(ROOT/"GUIDE.md").read_text(encoding="utf8")
    common=len(all_nodes),sum(len(t["requires"]) for t in all_nodes.values()),sum(len(t["background"]) for t in all_nodes.values())
    expect(("%d 个题卡、%d 条数学前提、%d 条背景关系" % common) in guide, "guide totals")
    route=api["shortest"](all_nodes,"FO20","FO16")
    expect(route and " → ".join(f"[{c}](topics/{c}.md)" for c in route) in guide, "guide path")
    expect(api["shortest"](all_nodes,"FO20","FO17")==["FO20","FO19","FO17"],"inverse dependencies")
    expect(not api["shortest"](all_nodes,"FO19","FO14"),"rare example independent")
    expect(api["shortest"](all_nodes,"FO17","FO16")==["FO17","FO16"],"adaptive simulation")
    expect(not api["shortest"](all_nodes,"FO18","FO16"),"common part independent")
    expect(api["shortest"](all_nodes,"FO14","FO13")==["FO14","FO13"],"marks")
    expect(api["shortest"](all_nodes,"FO12","FO11")==["FO12","FO11"],"new dependencies")
    expect(api["shortest"](all_nodes,"FO09","FO08")==["FO09","FO08"],"skew proof")
    expect(not api["shortest"](all_nodes,"FO04","FO03"),"cross-reading is not a prerequisite")
    expect("FO10" in api["continuations"](all_nodes,"Y48"), "context backlink")
    expect(not api["shortest"](all_nodes,"FO10","Y48"), "source inspiration leakage")
    html = (ROOT/"index.html").read_text(encoding="utf-8")
    embedded = {k:json.loads(v) for k,v in re.findall(
        r'<script type="application/json" id="([^"]+)">(.*?)</script>', html, re.S)}
    expect(embedded["data"]["topics"]==all_nodes, "offline nodes")
    combined_refs, combined_ideas = api["annotate"](all_nodes)
    expect(embedded["sources"]==combined_refs and embedded["ideaData"]==combined_ideas, "offline cross-links")
    for k in all_nodes:
        expect(api["matches"](all_nodes,k.lower())==[k],k)
    for q, k in [("月牙","G8"),("三点","Y41"),("环读数","S9"),("SharpTV","P2"),("八个数","Y76")]:
        expect(k in api["matches"](nodes,q), q)
    expect(json.loads(run("find.py","Y41","--json"))[0]["code"]=="Y41","JSON query")
    refs=json.loads((ROOT/"references/sources.json").read_text(encoding="utf-8"))
    urls={l["url"] for row in refs.values() for l in row["links"]}
    expect((len(refs),len(urls))==(280,1123), "reference snapshot")
    for q, needle in [("P2","2409.10368"),("S9","openai/math"),("L111","math-preprints"),("FO10","2106.02680"),("FO15","1712.00812")]:
        result=json.loads(run("find.py","--refs",q,"--limit","256","--json"))
        expect(any(needle in x["url"] for x in result),q)
    print("Reference locators and lookups OK (offline)")
    ideas=json.loads((ROOT/"ideas.json").read_text(encoding="utf-8"))
    for q,h in [("折纸","H09"),("循环群","H17"),("Y55","H25"),("FO04","H32")]:
        records=json.loads(run("find.py","--ideas",q,"--json"))
        expect(any(r["id"]==h for r in records),q)
    headings = set(re.findall(r"^## (H\d+)$", (ROOT/"IDEAS.md").read_text(encoding="utf-8"), re.M))
    expect(headings == set(ideas), "idea headings")
    for f in [ROOT/"README.md",ROOT/"NEXT.md",ROOT/"IDEAS.md",*(ROOT/"topics").glob("*.md")]:
        for h in re.findall(r"\]\((?:[^)]*IDEAS\.md)?#(h\d+)\)",f.read_text(encoding="utf-8")):
            expect(h.upper() in ideas,(f.name,h))
    print(len(ideas), "idea records, mentions and lookups OK")
    expect(json.loads(run("find.py","FO10","--json"))[0]["snapshot"] is None,"supplement provenance")
    print(len(nodes),"archived topics +",len(new),"later topics and dependency queries OK")
    links()
    hashes()
    audited_sources("AffineSlices",10)
    audited_sources("ParityMarks",4)
    audited_sources("ObservationBounds",11)
    audited_sources("TwoQueries",32)
    expect("3/35" in run("checks/query_lottery.py","--example"),"lottery example")
    expect(api["shortest"](all_nodes,"FO24","FO21")==["FO24","FO21"],"sharp lottery witness")
    expect(not api["shortest"](all_nodes,"FO23","FO22"),"prior does not depend on stability")
    expect(api["shortest"](all_nodes,"FO22","FO21")==["FO22","FO21"],"stability")
    expect("optimal adaptive 11/12" in run("checks/two_queries.py","1/3"),"two-query CLI")
    for name in ("pair_list", "pair_profile", "dimension", "fixed_separation", "gaussian_100", "rare_caps", "beyond_gaussian",
                 "anchor_layers", "anchor_cartesian", "anchor_trace", "shell_packing", "proper_subsets", "top_r", "adaptive_queries", "causal", "inverse_table", "two_queries", "two_stability", "two_prior", "query_lottery"):
        print(run("checks/"+name+".py").strip())
    result = run("checks/eight.py")
    expect(all(x in result for x in ("9/16","85/128","813/1024","d=1,...,40")), "Y76")
    expect("verified m = 1 .. 96" in run("checks/quadratic_sweep_326.py","96"), "quadratic sweep")
    expected = json.loads((ROOT/"checks/curve.json").read_text(encoding="utf-8"))
    expect(json.loads(run("checks/curve_comparison_326.py"))==expected,"curve table")
    print("Y76 enumeration, quadratic sweep 1..96 and complete integer table OK")


if __name__=="__main__":
    main()
