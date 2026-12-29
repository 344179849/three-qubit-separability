"""Independent integer evaluation of the seven Lean packet tables."""
from pathlib import Path
import re
if not __debug__:
    raise RuntimeError("Enable assertions")
def parse(site):
    entries=re.findall(r"if i=(\d+) then (-?\d+) else ",site)
    return {int(i):int(x) for i,x in entries}
w=[1 if i==12 else 2 if i in (10,9,6,5,3) else 0 for i in range(16)]
for mask in range(1,8):
    s=Path(f"Cut{mask}.lean").read_text(encoding="utf-8")
    rows=re.findall(r'⟨([^⟩]+)⟩',s)
    M=[[0]*16 for _ in range(16)]
    for row in rows:
        f,h,g,k,n,imag=row.split(',')
        assert int(n)>0 and imag in ('true','false')
        f,h,g,k=map(parse,(f,h,g,k))
        vectors=[]
        for i in range(16):
            x,y=i&mask,i&~mask
            a,b,c,d=f.get(x,0),h.get(x,0),g.get(y,0),k.get(y,0)
            vectors.append((a*c-b*d,a*d+b*c) if imag=='true' else (a*c,a*d+b*c,b*d))
        for i,v in enumerate(vectors):
            for j,u in enumerate(vectors):
                M[i][j]+=int(n)*sum(a*b for a,b in zip(v,u))
    assert all(M[i][j]==20*(21*(i==j)-w[i]*w[j]) for i in range(16) for j in range(16))
    print(f"mask {mask:04b}, {len(rows)} packets, all 256 entries exact")
