"""Finite countermodels for formulas that the small-model finder in rust/src/model.rs cannot refute.

model.rs only builds models whose worlds persist from stage to stage. For some unprovable formulas, such as
dia box ((a -> box a) -> a) -> a, every such model is infinite. Here a model is a set of points with an order <=
and an equivalence relation E such that xEy and y<=z give some u with x<=u and uEz. z3 looks for one, and the
result is then checked by direct evaluation.

    uv run --with z3-solver python tests/countermodels.py tests/countermodels.txt
"""
import sys,re,z3
def parse(s):
    t=re.findall(r'<->|->|[()&~]|\w+',s);p=[0]
    pk=lambda:t[p[0]] if p[0]<len(t) else None
    def nx():p[0]+=1;return t[p[0]-1]
    def imp():
        l=dis()
        if pk()=='->':nx();return('>',l,imp())
        return l
    def dis():
        l=con()
        while pk()=='v':nx();l=('|',l,con())
        return l
    def con():
        l=un()
        while pk()=='&':nx();l=('&',l,un())
        return l
    def un():
        x=nx()
        if x=='~':return('>',un(),'F')
        if x in('box','dia'):return(x,un())
        if x=='(':
            r=imp();assert nx()==')';return r
        return x
    r=imp();assert pk() is None;return r
def atoms(f):return ({f}-{'T','F'}) if isinstance(f,str) else set().union(*map(atoms,f[1:]))
def ev(f,R,le,E,val,And,Or,Not,memo):
    if f in memo:return memo[f]
    e=lambda g:ev(g,R,le,E,val,And,Or,Not,memo)
    if f=='T':r=[And([]) for _ in R]
    elif f=='F':r=[Or([]) for _ in R]
    elif isinstance(f,str):r=val[f]
    elif f[0] in'&|':a,b=e(f[1]),e(f[2]);r=[(And if f[0]=='&' else Or)([a[x],b[x]]) for x in R]
    elif f[0]=='>':a,b=e(f[1]),e(f[2]);r=[And([Or([Not(le[x][y]),Not(a[y]),b[y]]) for y in R]) for x in R]
    elif f[0]=='box':a=e(f[1]);r=[And([Or([Not(le[x][y]),Not(E[y][z]),a[z]]) for y in R for z in R]) for x in R]
    else:a=e(f[1]);r=[Or([And([E[x][y],a[y]]) for y in R]) for x in R]
    memo[f]=r;return r
def laws(R,le,E,val,And,Or,Not):
    I=lambda a,b:Or([Not(a),b])
    return ([le[x][x] for x in R]+[E[x][x] for x in R]+[I(E[x][y],E[y][x]) for x in R for y in R]
     +[I(And([m[x][y],m[y][z]]),m[x][z]) for m in(le,E) for x in R for y in R for z in R]
     +[Not(And([le[x][y],le[y][x]])) for x in R for y in R if x!=y]
     +[I(And([E[x][y],le[y][z]]),Or([And([le[x][u],E[u][z]]) for u in R])) for x in R for y in R for z in R]
     +[I(And([le[x][y],v[x]]),v[y]) for v in val.values() for x in R for y in R])
def find(f,most=8):
    for n in range(1,most+1):
        R=range(n);B=lambda t:[[z3.Bool(f'{t}{i}_{j}') for j in R] for i in R]
        le,E=B('le'),B('E');val={a:[z3.Bool(f'v{a}_{i}') for i in R] for a in atoms(f)}
        A,O,N=(lambda x:z3.And(list(x))),(lambda x:z3.Or(list(x))),z3.Not
        s=z3.Solver();s.set('timeout',15000);s.add(laws(R,le,E,val,A,O,N));s.add(N(ev(f,R,le,E,val,A,O,N,{})[0]))
        if s.check()==z3.sat:
            m=s.model();g=lambda b:z3.is_true(m[b]);le,E=[[g(b) for b in r] for r in le],[[g(b) for b in r] for r in E];val={a:[g(b) for b in v] for a,v in val.items()}
            n_=lambda b:not b
            assert all(laws(R,le,E,val,all,any,n_)) and not ev(f,R,le,E,val,all,any,n_,{})[0]   # recomputed without z3
            return n
if __name__=='__main__':
    bad=0
    for l in open(sys.argv[1]):
        if l.strip():
            n=find(parse(l.strip()));bad+=n is None
            print(f'{n} points' if n else 'NOT FOUND',l.strip()[:100],flush=True)
    sys.exit(bad>0)
