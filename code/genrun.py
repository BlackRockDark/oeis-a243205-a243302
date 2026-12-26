import sys,os
from gen import L
from multiprocessing.pool import ThreadPool
kind,n,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); groups=int(sys.argv[4]) if len(sys.argv)>4 else 0
d='../lean/Run'; os.makedirs(d,exist_ok=True)
nm=f'{"Sq" if kind=="sq" else "Tri"}{n}'
N=n*n if kind=='sq' else n*(n+1)//2
def one(J):
    l=L(kind,n,J,T+1 if J==1 else T)   # J=1 must give b>=T
    assert len(l)==N+1 and l[0]+J>=T and (J>1 or l[0]>=T)
    return J,l
res=ThreadPool(3).map(one,range(1,T))
def body(J,l):
    return f'''def L{J} : List Nat :=
  {l[1:]}
theorem len{J} : L{J}.length = ({kind}Steps {n}).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok{J} : check {n} {J} {l[0]} (({kind}Steps {n}).zip L{J}) = true := by native_decide
'''
import textwrap
parts={}
for J,l in res:
    parts.setdefault(J if groups==0 else J%groups,[]).append((J,l))
for k,v in parts.items():
    t='\n'.join('\n'.join(textwrap.wrap(x,98,subsequent_indent='    ')) if x.startswith('  [') else x for J,l in v for x in body(J,l).split('\n'))
    open(f'{d}/{nm}_{k}.lean','w').write(f'import Search\n/-! Certified runs: board {nm}, piece sizes {[J for J,_ in v]}. -/\nnamespace Integ.{nm}\n\n{t}\nend Integ.{nm}\n')
open(f'{d}/{nm}.lean','w').write(''.join(f'import Run.{nm}_{k}\n' for k in sorted(parts))+f'/-! All runs for {nm}. -/\n')
import json; json.dump({J:l[0] for J,l in res},open(f'./{nm}.json','w'))
print(nm,len(res),'runs')
