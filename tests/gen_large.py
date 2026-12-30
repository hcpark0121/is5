"""Larger random formulas, used to compare the OCaml and Rust provers: gen_large.py <seed> <count>.
The comparison in the paper used seeds 1-3 with 20000 formulas each."""
import random,sys
random.seed(int(sys.argv[1]))
def g(n):
    if n==0: return random.choice(['a','b','c','F','a','b'])
    k=random.choice(['box ','dia ','&','v','->','->','->'])
    if k in('box ','dia '): return k+g(n-1)
    i=random.randrange(n); return f'({g(i)} {k} {g(n-1-i)})'
for _ in range(int(sys.argv[2])): print(g(random.randrange(6,22)))
