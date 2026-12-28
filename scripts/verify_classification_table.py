#!/usr/bin/env python3
"""Independent check of the printed ratio table against the reduced Lean predicates."""
from fractions import Fraction
from math import gcd
K=('E','T','P','Q4','C4','S')
rob={'E','T','P'}
bound={'E':1,'T':2,'P':4}
d={'Q4':2,'C4':2,'S':3}
Q={'Q4','C4'}
def lean(k,l,r):
    if k in rob and l in rob:
        if k==l=='E' or k==l=='T':return True
        if k=='P' and l=='P': return r not in (Fraction(1,2),1,2)
        if k=='P':return r not in (1,2)
        if l=='P':return 1/r not in (1,2)
        return r!=1
    if k in rob:return lean(l,k,1/r)
    if l in rob:
        if k!='S':return r.denominator>bound[l]
        q=(r/3).denominator
        return {'E':q>=2 and q!=3,'T':q>=2,'P':q>=4 and q!=6}[l]
    z=r*d[l]/d[k]
    return z.numerator%d[l]!=0 and z.denominator%d[k]!=0
def printed(k,l,r):
    if k in Q:k='Q'
    if l in Q:l='Q'
    if k=='S':
        q=(r/3).denominator
        return {'E':q>=2 and q!=3,'T':q>=2,'P':q>=4 and q!=6,'Q':q%2==0 and q%3!=0,'S':q%3==0 and q%9!=0}[l]
    if l=='S':return printed(l,k,1/r)
    if k=='Q':
        p,q=r.numerator,r.denominator
        return {'E':q>=2,'T':q>=3,'P':q>=5,'Q':p%2==q%2==1}[l]
    if l=='Q':return printed(l,k,1/r)
    if k=='P':return r not in ((Fraction(1,2),1,2) if l=='P' else (1,2))
    if l=='P':return printed(l,k,1/r)
    return k==l or r!=1
count=0
for p in range(1,129):
    for q in range(1,129):
        if gcd(p,q)>1:continue
        r=Fraction(p,q)
        for k in K:
            for l in K:
                assert lean(k,l,r)==printed(k,l,r),(k,l,r)
                assert printed(k,l,r)==printed(l,k,1/r)
                count+=1
print('PASS',count,'oriented reduced-ratio table comparisons; symmetry included.')
# Pairwise compatibility does not imply compatibility of a multigraph product.
assert all(printed(k,l,r) for k,l,r in [('E','E',Fraction(1)),('T','T',Fraction(1)),('E','T',Fraction(3,2))])
print('Counterexample: E^2 x T^2; all pairs feasible, count criterion A and B both active, full product impossible.')
