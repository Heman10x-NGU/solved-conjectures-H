"""Independent finite encoding using a cancellative ranking of subset sums."""
from functools import cache
from itertools import combinations, permutations, product
class IDPool:
    """Assign comparison and failure predicates deterministic positive DIMACS IDs."""
    def __init__(self):
        self.ids = {}

    def id(self, key):
        return self.ids.setdefault(key, len(self.ids) + 1)

    @property
    def top(self):
        return len(self.ids)

pool=IDPool()
@cache
def greater(i,a,b):
    a,b=a&~b,b&~a
    if a==0: return False
    if b==0: return True
    if a<b: return -greater(i,b,a)
    return pool.id((i,a,b))

def negate(x):
    return not x if type(x)==bool else -x

def clause(*xs):
    if any(x is True for x in xs): return
    vals=tuple(sorted(set(x for x in xs if x is not False)))
    if any(-x in vals for x in vals): return
    return vals

def instance():
    clauses=set()
    def add(*xs):
        c=clause(*xs)
        if c is not None: clauses.add(c)
    for i in range(3):
        for a,b,c in combinations(range(128),3):
            if a & b & c: continue  # cancel the shared chores in all three sets
            u,v,w=greater(i,a,b),greater(i,b,c),greater(i,c,a)
            add(u,v,w)
            add(negate(u),negate(v),negate(w))
    for p in permutations(range(3)):
        for tail in product(range(3),repeat=5):
            masks=[1<<p.index(i) for i in range(3)]
            failures=[]
            for t,i in enumerate(tail,3):
                own=masks[i]|(1<<t)
                for j in range(3):
                    if i==j: continue
                    drops=(7,) if t==7 else [k for k in range(t+1) if own>>k&1]
                    lits=[greater(i,own^(1<<d),masks[j]) for d in drops]
                    if any(x is False for x in lits): continue
                    key=tuple(sorted(x for x in lits if x is not True))
                    v=pool.id(('fail',key))
                    for x in key: add(-v,x)
                    failures.append(v)
                masks[i]=own
            add(*failures)
    return sorted(clauses)

if __name__=='__main__':
    from pysat.solvers import Cadical195
    cnf=instance()
    print('variables',pool.top,'clauses',len(cnf),flush=True)
    with Cadical195(bootstrap_with=cnf) as s:
        print('SAT',s.solve(),s.accum_stats(),flush=True)
