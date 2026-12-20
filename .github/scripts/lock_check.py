import glob
"""关系层防伪锁：压平换行后匹配伪证签名，跨行拆写同样拦住。

旧口径（AA--AN 轮）禁止任何 `¬ PropPPhi` 声明，因为当时 (P) 既未证也未否，
唯一的证否是 (P′) 的 δ₁ 反例，写 `¬ PropPPhi` 会被误读成 `¬(P′)⇒¬(P)`。

新口径（VVV 之后）：`主线证明文档.md` §1.3/§1.4 定理 W、§1.81 一致有效实化器
已在报告层给出 ¬PropPΦ 的无条件双证，本锁改为**允许内核级证否 (P)**，但强制：
  (1) 证否文件必须 import PPrime.Relation（Def 的唯一来源）；
  (2) 证否文件不得消费 (P′) 的证否定理（¬(P′)⇒¬(P) 仍是逻辑无效式）；
  (3) 证否文件必须带 `RefutationInputs` 显式算术前件（不得凭空断言 ¬(P)）；
  (4) 仍禁止两形态别名化 / `PropP' ↔ PropPPhi` / `¬(P′) ⇒ ¬(P)` 签名。
"""
import re
import sys

FILES = sorted(glob.glob('PPrime/*.lean'))
PAT = re.compile(
    r'PropP.\s*↔\s*PropPPhi'
    r'|(?:abbrev|def)\s+PropP\s*(?::=|:)'
    r"|(?:¬|not|Not)\s*\(?\s*PropP'\s*(?:→|->|⇒)\s*(?:¬|not|Not)\s*\(?\s*PropPPhi")

REFUTATION_SIG = re.compile(r'(?:¬|not|Not)\s*\(?\s*PropPPhi|¬\s*DMin')
PPRIME_CERT_SIG = re.compile(r"not_PropP'|universal_refutation_registered|PPrime\.Refutation\.")

bad = []
for f in FILES:
    t = ' '.join(open(f).read().split())  # 压平换行，堵跨行拆写
    for m in PAT.finditer(t):
        bad.append((f, '伪证签名: ' + m.group(0)))
    if REFUTATION_SIG.search(t):
        if 'import PPrime.Relation' not in t:
            bad.append((f, '证否 (P) 的文件未 import PPrime.Relation'))
        if PPRIME_CERT_SIG.search(t):
            bad.append((f, '证否 (P) 的文件消费了 (P′) 的证否定理'))
        if 'RefutationInputs' not in t:
            bad.append((f, '证否 (P) 的文件缺少 RefutationInputs 显式前件'))
for f, g in bad:
    print(f, ':', g)
if bad:
    print('::error::出现伪证签名：¬(P′) 不导出 ¬(P)，两形态不等价，证否 (P) 须走显式实化器')
    sys.exit(1)
print('防伪锁通过：无 ¬(P′)⇒¬(P) 伪证签名、无两形态别名化；'
      '¬(P)/¬D_min 均由 Relation + RefutationInputs + 逆否接口给出')
