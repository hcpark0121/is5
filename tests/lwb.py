"""Build lwb.txt, the benchmark used in the paper, from the S4 files of the Logics Workbench collection
(Balsiger, Heuerding, Schwendimann), which are not included here because we do not know their licence.

    python tests/lwb.py <folder containing s4_45_p.txt, s4_branch_p.txt, ...>

takes the smallest formulas of each of the nine families of S4 theorems: numbers 1-6, but 1-5 for s4_45.
lwb.txt has the classical formulas, which the OCaml tests translate; lwb_dn.txt has their double-negation
translations, one per line, for `is5 -q tests/lwb_dn.txt`.
"""
import os,re,sys
here=os.path.dirname(os.path.abspath(__file__))
def parse(s):
    t=re.findall(r'<->|->|[()&~]|\w+',s);p=[0]
    pk=lambda:t[p[0]] if p[0]<len(t) else None
    def nx():p[0]+=1;return t[p[0]-1]
    def imp():
        l=iff()
        if pk()=='->':nx();return('->',l,imp())
        return l
    def iff():
        l=dis()
        while pk()=='<->':nx();r=dis();l=('&',('->',l,r),('->',r,l))
        return l
    def dis():
        l=con()
        while pk()=='v':nx();l=('v',l,con())
        return l
    def con():
        l=un()
        while pk()=='&':nx();l=('&',l,un())
        return l
    def un():
        x=nx()
        if x=='~':return('->',un(),'F')
        if x in('box','dia'):return(x,un())
        if x=='(':
            r=imp();assert nx()==')';return r
        return {'false':'F','true':'T'}.get(x,x)
    r=imp();assert pk() is None;return r
def dn(f):
    no=lambda x:f'({x} -> F)'
    n=lambda x:no(no(x))
    if f=='F' or f=='T':return f
    if isinstance(f,str):return n(f)
    if f[0]=='box':return f'(box {dn(f[1])})'
    if f[0]=='dia':return no(f'(box {no(dn(f[1]))})')
    if f[0]=='v':return no(f'({no(dn(f[1]))} & {no(dn(f[2]))})')
    return f'({dn(f[1])} {f[0]} {dn(f[2])})'
if __name__=='__main__':
    raw=open(here+'/lwb.txt','w');tr=open(here+'/lwb_dn.txt','w')
    for k in '45 branch grz ipc md path ph s5 t4p'.split():
        name=f's4_{k}_p.txt';p=os.path.join(sys.argv[1],name)
        if os.path.isdir(p):p=os.path.join(p,name)
        raw.write(f'# {name}\n')
        fs=dict(re.findall(r'^(\d+): (.*)$',open(p).read(),re.M))
        for i in range(1,6 if k=='45' else 7):
            raw.write('1\t'+fs[str(i)].strip()+'\n');tr.write(dn(parse(fs[str(i)]))+'\n')
