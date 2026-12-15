"""公理白名单机判：只准 propext / Classical.choice / Quot.sound。"""
import re
import sys

ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
lines = [l for l in open('axioms_report.txt') if 'depends on axioms' in l]
expected = sum(1 for l in open('PPrime/Checks.lean') if l.strip().startswith('#print axioms'))
bad = []
for l in lines:
    got = set(re.search(r'\[(.*?)\]', l).group(1).replace(' ', '').split(',')) - {''}
    if got - ALLOW:
        bad.append(l.strip())
print(f'checked={len(lines)} bad={len(bad)}')
if len(lines) < expected or bad:
    print('::error::公理白名单机判失败')
    sys.exit(1)
print('公理白名单机判通过')
