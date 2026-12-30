"""Shared tools for checking the paper: formulas, Kripke model evaluation, reference GIS5 prover, GB (derived rule) search.
Formulas: ('p',name) ('T',) ('F',) ('&',a,b) ('|',a,b) ('>',a,b) ('B',a) ('D',a)"""
import random, itertools, sys
sys.setrecursionlimit(20000)
T=('T',);F=('F',)
def P(n):return('p',n)
def Imp(a,b):return('>',a,b)
def And(a,b):return('&',a,b)
def Or(a,b):return('|',a,b)
def Box(a):return('B',a)
def Dia(a):return('D',a)
def show(f):
    k=f[0]
    if k=='p':return f[1]
    if k=='T':return '⊤'
    if k=='F':return '⊥'
    if k=='B':return '□'+show(f[1])
    if k=='D':return '◇'+show(f[1])
    return '('+show(f[1])+{'&':' ∧ ','|':' ∨ ','>':' ⊃ '}[k]+show(f[2])+')'
def rnd(n,atoms,r=random):
    if n<=0 or (n<=1 and r.random()<.3):
        x=r.random()
        return F if x<.12 else T if x<.15 else P(r.choice(atoms))
    k=r.choice('&|>>BBDD')
    if k in 'BD':return(k,rnd(n-1,atoms,r))
    m=r.randint(0,n-1);return(k,rnd(m,atoms,r),rnd(n-1-m,atoms,r))

# ---------- Kripke models (IS5 = intuitionistic models with increasing domains) ----------
def models(maxw=3,maxd=2,atoms=('a','b')):
    """Point (w,d): w is an intuitionistic stage, d a world at that stage. W is ordered; domains D_w and atoms are monotone."""
    posets={1:[()],2:[((0,1),)],3:[((0,1),(1,2),(0,2)),((0,1),(0,2))]}
    out=[]
    for nw in range(1,maxw+1):
        for od in posets[nw]:
            le=[[i==j or (i,j) in od for j in range(nw)] for i in range(nw)]
            for doms in itertools.product(range(1,maxd+1),repeat=nw):
                if any(le[i][j] and doms[i]>doms[j] for i in range(nw) for j in range(nw)):continue
                pts=[(w,d) for w in range(nw) for d in range(doms[w])]
                ix={p:i for i,p in enumerate(pts)}
                up=[sum(1<<ix[(v,d)] for v in range(nw) if le[w][v]) for w,d in pts]
                box=[sum(1<<ix[(v,e)] for v in range(nw) if le[w][v] for e in range(doms[v])) for w,d in pts]
                dia=[sum(1<<ix[(w,e)] for e in range(doms[w])) for w,d in pts]
                ups=[s for s in range(1<<len(pts)) if all(not(s>>i&1) or up[i]&~s==0 for i in range(len(pts)))]
                out.append((len(pts),up,box,dia,ups,pts))
    return out
def ev(f,m,val,memo):
    if f in memo:return memo[f]
    n,up,box,dia=m[:4];k=f[0];full=(1<<n)-1
    if k=='p':r=val[f[1]]
    elif k=='T':r=full
    elif k=='F':r=0
    elif k in 'BD':
        a=ev(f[1],m,val,memo)
        r=sum(1<<i for i in range(n) if (box[i]&~a==0 if k=='B' else dia[i]&a))
    else:
        a=ev(f[1],m,val,memo);b=ev(f[2],m,val,memo)
        r=a&b if k=='&' else a|b if k=='|' else sum(1<<i for i in range(n) if up[i]&a&~b==0)
    memo[f]=r;return r
def atoms_of(f):
    return {f[1]} if f[0]=='p' else set().union(*[atoms_of(x) for x in f[1:]]) if len(f)>1 else set()
def countermodel(f,ms,budget=4000,r=random):
    at=sorted(atoms_of(f))
    for m in ms:
        tot=len(m[4])**len(at)
        it=itertools.product(m[4],repeat=len(at)) if tot<=budget else (tuple(r.choice(m[4]) for _ in at) for _ in range(budget))
        for vs in it:
            v=dict(zip(at,vs));x=ev(f,m,v,{})
            if x!=(1<<m[0])-1:return m,v,x
    return None

# ---------- Reference prover: cumulative GIS5 (retain original formulas) with branch cycle checks ----------
class Limit(Exception):pass
class GIS5:
    def __init__(s,limit=60000):s.ok=set();s.bad=set();s.n=0;s.limit=limit
    def norm(s,fr,D,G):
        D=frozenset(D);G=frozenset(G)-D
        fr={frozenset(x)-D for x in fr}
        fr={x for x in fr if x and not x<=G}
        fr=frozenset(x for x in fr if not any(x<y for y in fr))
        return fr,D,G
    def prove(s,f):return s.go(*s.norm((),(),()),f,{},0)[0]
    # Return (proved?, shallowest ancestor dependency depth)
    def go(s,fr,D,G,C,path,d):
        k=(fr,D,G,C)
        if k in s.ok:return True,9**9
        if k in s.bad:return False,9**9
        if k in path:return False,path[k]
        s.n+=1
        if s.n>s.limit:raise Limit
        path[k]=d;r,lo=s.step(fr,D,G,C,path,d);del path[k]
        if r:s.ok.add(k);return True,9**9
        if lo>=d:s.bad.add(k);return False,9**9
        return False,lo
    def step(s,fr,D,G,C,path,d):
        lo=[9**9]
        def sub(fr,D,G,C):
            r,l=s.go(*s.norm(fr,D,G),C,path,d+1);lo[0]=min(lo[0],l);return r
        if C==T or C in G or C in D:return True,0
        if F in D or F in G or any(F in x for x in fr):return True,0
        ws=[('l',G)]+[('f',x) for x in fr]
        def put(w,new):  # (fr,G) after adding formulas to world w
            return (fr,G|new) if w[0]=='l' else ((fr-{w[1]})|{w[1]|new},G)
        # Invertible rules
        for w in ws+[('g',D)]:
            for A in w[1]:
                if A[0]=='&' and not({A[1],A[2]}<=(w[1]|D)):
                    if w[0]=='g':return sub(fr,D|{A[1],A[2]},G,C),lo[0]
                    f2,G2=put(w,{A[1],A[2]});return sub(f2,D,G2,C),lo[0]
                if A[0]=='B' and A[1] not in D:return sub(fr,D|{A[1]},G,C),lo[0]
                if A[0]=='D' and A[1] not in D and not any(A[1] in x for _,x in ws):
                    return sub(fr|{frozenset([A[1]])},D,G,C),lo[0]
        if C[0]=='>':return sub(fr,D,G|{C[1]},C[2]),lo[0]
        if C[0]=='B':return sub(fr|{G},D,(),C[1]),lo[0]
        if C[0]=='&':return (sub(fr,D,G,C[1]) and sub(fr,D,G,C[2])),lo[0]
        for w in ws:
            for A in w[1]|D:
                if A[0]=='|' and not(A[1] in w[1]|D or A[2] in w[1]|D):
                    for X in A[1:]:
                        f2,G2=put(w,{X})
                        if not sub(f2,D,G2,C):return False,lo[0]
                    return True,0
        # Non-invertible rules
        if C[0]=='|' and (sub(fr,D,G,C[1]) or sub(fr,D,G,C[2])):return True,0
        if C[0]=='D':
            if sub(fr,D,G,C[1]):return True,0
            for x in fr:
                if sub((fr-{x})|{G},D,x,C[1]):return True,0
        for w in ws:
            for A in w[1]|D:
                if A[0]=='>' and A[2] not in w[1]|D:
                    a=sub(fr,D,G,A[1]) if w[0]=='l' else sub((fr-{w[1]})|{G},D,w[1],A[1])
                    if a:
                        f2,G2=put(w,{A[2]})
                        if sub(f2,D,G2,C):return True,0
        return False,lo[0]
