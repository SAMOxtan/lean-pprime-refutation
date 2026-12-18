"""公理白名单机判：只准 propext / Classical.choice / Quot.sound。"""
import re
import sys

ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
# Lean 的 #print axioms 会把较长的公理列表折行输出（续行以空格开头）；
# 先压平续行再按句收集，避免 '[...]' 跨行导致 re.search 失配。
text = open('axioms_report.txt').read()
flat = re.sub(r'\n[ \t]+', ' ', text)
lines = [l for l in flat.splitlines()
         if 'depends on axioms' in l or 'does not depend on any axioms' in l]
expected = sum(1 for l in open('PPrime/Checks.lean') if l.strip().startswith('#print axioms'))
bad = []
for l in lines:
    if 'does not depend on any axioms' in l:
        continue  # 零公理的纯逻辑核：自动通过，但计入 expected 对账
    got = set(re.search(r'\[(.*?)\]', l).group(1).replace(' ', '').split(',')) - {''}
    if got - ALLOW:
        bad.append(l.strip())
print(f'checked={len(lines)} bad={len(bad)}')
if len(lines) < expected or bad:
    print('::error::公理白名单机判失败')
    sys.exit(1)
print('公理白名单机判通过')
