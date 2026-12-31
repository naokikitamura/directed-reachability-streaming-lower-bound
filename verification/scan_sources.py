"""Simple nested-comment/string-aware lexical check; Lean and kernel replay are authoritative."""
from pathlib import Path
import re,sys
p=Path(__file__).resolve().parents[1]
def mask(s):
    out=[];i=0;depth=0;quoted=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-': depth+=1;i+=2
            elif s[i:i+2]=='-/': depth-=1;i+=2
            else:i+=1
            out.append(' ')
        elif quoted:
            if s[i]=='\\':i+=2
            elif s[i]=='"':quoted=False;i+=1
            else:i+=1
            out.append(' ')
        elif s[i:i+2]=='/-':depth=1;i+=2;out.append(' ')
        elif s[i:i+2]=='--':
            j=s.find('\n',i)
            i=j if j>=0 else len(s);out.append(' ')
        elif s[i]=='"':quoted=True;i+=1;out.append(' ')
        else:out.append(s[i]);i+=1
    if depth or quoted:raise ValueError('Unclosed comment/string in lexical scan')
    return ''.join(out)
paths=[p/'Reach285.lean',*sorted((p/'Definitions').glob('*.lean')),*sorted((p/'Reach285').glob('*.lean'))]
pattern=re.compile(r'(?<![\w\'])\b(sorry|sorryAx|admit|axiom|native_decide|trustCompiler)\b')
errs=[]
for f in paths:
    for m in pattern.finditer(mask(f.read_text(encoding='utf-8'))):errs.append((str(f.relative_to(p)),m.group(1)))
print(f'Scanned {len(paths)} frozen Lean source modules; findings {errs}')
if errs:sys.exit(1)
