"""Print a candidate INDEX.json to stdout for editorial review. No workbook writes."""
import json
import re
import sys
from pathlib import Path

KEYWORDS = {
    'G8': ['月牙', '临界概率', '等边三角形', 'lune'],
    'Y41': ['三点', '三阶', '球谐', '三次不变量', 'spherical harmonics'],
    'P2': ['最佳统一常数', '总变差', '正态分布', 'SharpTV', 'tensorization', 'total variation'],
    'Y76': ['八个数', '随机提问', '奇偶性', 'eight worlds', 'parity'],
    'S9': ['环读数', '谱恢复', '幂和', '特征值', 'power sums', 'cycle moments'],
    'R-D20c': ['两轮比较', '二次打分', '比较大小', '弯曲', 'quadratic scores'],
    'E11': ['两轮比较', '二次打分', '查询弧'],
    'X12': ['信息恢复', '样本量', '分批', 'batching'],
    'Y8': ['恢复精度', '噪声', '模量', 'modulus'],
    'Y50': ['三点', '不稳定', '条纹'],
    'Y51': ['容差', '有限精度'],
    'R-D10f': ['八个数', '模拟', '完整编号'],
    'R-D0': ['三角形', '循环', '歧义'],
}
NOTES = {
    'Y76': '目标是猜中奇偶，最低正确率要求为 2/3。随机仪器问两次时，最佳正确率是 85/128，自选提问只需一次。',
    'S9': '在指定的凸球面多边形族上，若只保留每阶一个环均值，次数至多 D 的多项式空间在 D 至少为 1 时恰需前 (D+1)² 阶。',
    'P2': '给定真实世界后各轮独立。若各轮总变差的平方和为 1，联合总变差至少为 2Φ(1)−1。允许按历史改变下一轮时要改查其他定理。',
    'G7': '历史区间。当前临界点见 G8。',
    'Y31': '阶段性判断。带宽 10 的后续结论见 Y33。',
    'Y32': '条件归约。带宽 10 的后续结论见 Y33。',
    'Y121': '旧端点公式有区间限制，不能外推到所有参数。',
    'R-D20c': '本版附的是打分受限的书面推论。原题的一般协议 Lean 证明未随附。',
    'Y41': '这里的三点指联合分布。轨道唯一性还需单独检查条件。',
    'R-A5': '有限模型的取等例未必能进入算术系统。三角形原命题有先行工作。',
}
ATTACHMENTS = {
    'Y76': ('正文与枚举', 'mathematics/Y76.md'),
    'S9': ('书面证明', 'mathematics/S9.md'),
    'P2': ('Lean 源码与原核验记录', 'lean/SharpTV/README.md'),
    'R-D20c': ('相关推论 · 仅限打分路径', 'mathematics/score-curves.md'),
    'E11': ('相关推论 · 比较任务', 'mathematics/score-curves.md'),
}
def project(raw):
    groups = []
    sections = {}
    for g in raw['groups']:
        groups.append({key:g[key] for key in ('id','title','question','description','open')})
        for b in g['bins']:
            sections.update(dict.fromkeys(b['codes'], b['name']))
    nodes = {}
    for t in raw['topics']:
        c = t['code']
        if c in nodes or not re.fullmatch('[A-Za-z0-9-]+', c):
            raise ValueError(c)
        node = {k:t[k] for k in ('group','title','note','status')}
        node.update(section=sections[c], keywords=KEYWORDS.get(c, []), caution=NOTES.get(c,''),
                    requires={}, background={})
        if c in ATTACHMENTS:
            label,path = ATTACHMENTS[c]
            node['attachment'] = dict(label=label, path=path)
        nodes[c] = node
    for link in raw['links']:
        kind = {'数学前提':'requires', '背景参考':'background'}[link['relation']]
        row = nodes[link['from']][kind]
        code = link['to']
        if code not in nodes or code in row:
            raise ValueError((code,kind))
        note = link['note'].replace('原证见 output/pin-coefficient/moments.md，','')
        for old,new in [('flow.md','位移原稿'),('limit.md','积分原稿'),('arc.md','圆弧原稿')]:
            note = note.replace(old,new)
        row[code] = note
    bridges = [{k:b[k] for k in ('old','new','title','type','note','detail')} for b in raw['bridges']]
    return dict(schema=1,snapshot=raw['snapshot'],date=raw['date'],question=raw['question'],
                groups=groups,topics=nodes,bridges=bridges)

if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python tools/import_snapshot.py INPUT.json')
    data = project(json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig')))
    sys.stdout.buffer.write((json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode())
