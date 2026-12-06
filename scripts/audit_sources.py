"""Match every source-level theorem to the kernel's transitive axiom inventory."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
receipt = Path(sys.argv[1]).read_text()
names = set(re.findall(r'^AUDIT (\S+) \[', receipt, re.M))
expected = set()
for path in sorted((root/'Watermelon').glob('*.lean')):
    namespaces = []
    content = path.read_text()
    # Comments contain prose, including statements about open questions.
    content = re.sub(r'/\-.*?\-/','',content,flags=re.S)
    for line in content.splitlines():
        line = line.partition('--')[0].strip()
        if re.match(r'^(axiom|opaque|unsafe)\s|\b(sorry|admit|native_decide|skipKernelTC)\b',line):
            raise SystemExit(f'Unreviewed declaration or proof escape in {path.name}: {line}')
        if line.startswith('namespace '):
            namespaces.append(line.split()[1])
        elif line.startswith('end ') and namespaces and namespaces[-1] == line.split()[1]:
            namespaces.pop()
        elif line.startswith('theorem '):
            expected.add('.'.join([*namespaces, line.split()[1]]))
if not expected or expected - names:
    raise SystemExit(f'Missing kernel receipts for {sorted(expected-names)}')
print(f'{len(expected)} named source theorems; {len(names)} audited theorem declarations including compiler-generated lemmas.')
