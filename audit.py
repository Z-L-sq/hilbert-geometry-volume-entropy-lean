"""Independently check the coverage of the theorem audit and its axiom whitelist."""
import re, pathlib, sys
from collections import Counter
here = pathlib.Path(__file__).resolve().parent
log = pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else here/'verify.log'
s = log.read_text(encoding="utf-8")
if not s.strip().endswith("Checked all modules successfully."):
    raise ValueError("Incomplete run.")
allowed={"propext","Classical.choice","Quot.sound"}
expected=[]
for f in sorted((here/'HilbertAudit').glob('*.lean')):
    src=f.read_text(encoding='utf-8')
    ns=re.search(r'(?m)^namespace (\S+)',src).group(1)
    decls=re.findall(r"(?m)^(?:@\[simp\] )?(?:private )?(?:theorem|lemma) ([\w']+)",src)
    expected += [ns+'.'+n for n in decls]
    if re.search(r'\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s',src,re.M):
        raise ValueError(f'Inspect file for unacceptable proof step: {f.name}')
recorded=[]
for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
    name = re.sub(r'^_private\..*?\.\d+\.','',name)
    used = set(v.strip() for v in values.split(','))
    if used-allowed:
        raise ValueError((name,used-allowed))
    recorded.append(name)
if Counter(expected) != Counter(recorded):
    raise ValueError((Counter(expected)-Counter(recorded),Counter(recorded)-Counter(expected)))
print(f"OK: {len(recorded)} theorem/lemma declarations match the audit and use only standard axioms.")
