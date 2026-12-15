"""关系层防伪锁：压平换行后匹配伪证签名，跨行拆写同样拦住。"""
import re
import sys

FILES = ["PPrime/Basic.lean", "PPrime/Statement.lean",
         "PPrime/Refutation.lean", "PPrime/Relation.lean", "PPrime/PhaseGate.lean", "PPrime/ConstChain.lean", "PPrime/FourierEquiv.lean", "PPrime/Permutation.lean"]
PAT = re.compile(
    r'(?:¬|not|Not)\s*\(?\s*PropPPhi'
    r'|PropPPhi[^\n]{0,80}→\s*False'
    r'|PropP.\s*↔\s*PropPPhi'
    r'|(?:abbrev|def)\s+PropP\s*(?::=|:)'
    r'|theorem\s+not_P(?!r)')

bad = []
for f in FILES:
    t = ' '.join(open(f).read().split())  # 压平换行，堵跨行拆写
    for m in PAT.finditer(t):
        bad.append((f, m.group(0)))
for f, g in bad:
    print(f, ':', g)
if bad:
    print('::error::出现伪证签名：¬(P′) 不导出 ¬(P)，两形态不等价')
    sys.exit(1)
print('防伪锁通过：无 ¬(P′)⇒¬(P) 伪证签名、无两形态别名化')
