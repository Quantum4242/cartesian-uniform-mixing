#!/usr/bin/env python3
"""Independent rational polynomial/Laurent check of all Lean density certificates."""
from fractions import Fraction as F
from math import comb
from collections import defaultdict
import re, json, pathlib, sys
src=pathlib.Path(sys.argv[1]).read_text()
pat=r'theorem (cert_\w+).*?apply certified_rational_pair \.(\w+) \.(\w+) (\d+) (\d+) (\d+) (\d+)\s*\[([^\]]*)\] \[([^\]]*)\]'
def q(s):return F(s.replace('(','').replace(')','').strip())
def mul(a,b):
    c=defaultdict(F)
    for i,x in a.items():
        for j,y in b.items():c[i+j]+=x*y
    return dict(c)
def add(a,b):
    c=defaultdict(F,a)
    for i,x in b.items():c[i]+=x
    return {i:x for i,x in c.items() if x}
def scale(a,c):return {i:x*c for i,x in a.items()}
def cos(v):return {0:F(1)} if v==0 else {v:F(1,2),-v:F(1,2)}
M={'edge':[F(1),F(0)],'triangle':[F(1),F(-1,2)],'path':[F(1),F(0),F(-1,3)]}
records=[];count=0
for name,k,l,qs,ps,hs,Ns,cs,ws in re.findall(pat,src,re.S):
    Q,P,h,N=map(int,[qs,ps,hs,Ns]);C=[q(s) for s in cs.split(',')]
    W=[(int(j),q(w)) for j,w in re.findall(r'\((\d+),\(([^()]*)\)\)',ws)]
    assert W and all(0<=j<=N and w>=0 for j,w in W)
    cheb=[{0:F(1)},{1:F(1)}]
    for i in range(2,len(C)):cheb.append(add(scale(mul({1:F(1)},cheb[-1]),2),scale(cheb[-2],-1)))
    poly={}
    for a,t in zip(C,cheb):poly=add(poly,scale(t,a))
    bern={}
    for j,w in W:
        A={r:F(comb(j,r)) for r in range(j+1)}
        B={r:F((-1)**r*comb(N-j,r)) for r in range(N-j+1)}
        bern=add(bern,scale(mul(A,B),w))
    assert poly==bern,name
    g={}
    for i,c in enumerate(C):g=add(g,scale(cos(h*i),c))
    assert g.get(0)==1,name
    n=0
    for i,x in enumerate(M[k]):
        for j,y in enumerate(M[l]):
            assert mul(mul(g,cos(i*Q)),cos(j*P)).get(0,F(0))==x*y,(name,i,j)
            n+=1
    count+=n
    records.append(dict(name=name,first=k,second=l,q=Q,p=P,stride=h,degree=N,cosine_coefficients=list(map(str,C)),bernstein_weights=[[j,str(w)] for j,w in W],joint_moments=n))
    print(name, f'{n} exact joint moments; polynomial identity, mass, positivity passed')
assert len(records)==11,len(records)
print('PASS',len(records),'certificates;',count,'exact joint moments')
pathlib.Path('bernstein_certificates.json').write_text(json.dumps(records,indent=2)+'\n')
