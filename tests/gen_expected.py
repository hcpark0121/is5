"""Write answers from the reference prover (tests/reference.py, a different language and method). Rows: 1|0 <tab> formula"""
import os,random
from reference import *
def out(f):
    k=f[0]
    if k in 'TF':return k
    if k=='p':return f[1]
    if k=='B':return 'box '+out(f[1])
    if k=='D':return 'dia '+out(f[1])
    return '('+out(f[1])+{'&':' & ','|':' v ','>':' -> '}[k]+out(f[2])+')'
def small(n,A):
    if n==0:return A
    L=[(k,x) for k in 'BD' for x in small(n-1,A)]
    for i in range(n):
        for x in small(i,A):
            for y in small(n-1-i,A):L+=[(k,x,y) for k in '&|>']
    return L
if __name__=='__main__':
    here=os.path.dirname(os.path.abspath(__file__));r=random.Random(20131222)
    with open(here+'/exhaustive.txt','w') as h:      # All formulas with 0–4 connectives (atom a, constant F)
        for n in range(5):
            for f in small(n,[P('a'),F]):h.write(f'{int(GIS5().prove(f))}\t{out(f)}\n')
    seen=set()
    with open(here+'/random.txt','w') as h:
        yes=no=0
        while yes<6000 or no<6000:
            f=rnd(r.randint(4,16),['a','b','c'][:r.randint(1,3)],r)
            if f in seen:continue
            seen.add(f)
            try:x=GIS5(4000).prove(f)
            except Limit:continue
            if x and yes<6000 or not x and no<6000:h.write(f'{int(x)}\t{out(f)}\n');yes+=x;no+=not x
