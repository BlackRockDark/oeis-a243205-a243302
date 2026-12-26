import json,sys,re
W={}
for f in ('witness.txt','witness11.txt'):
    p=open('logs/'+f).read().split('\n')
    for a,b in zip(p[::2],p[1::2]):
        k,n,J,F=re.match(r'(\w+) n=(\d+) J=(\d+) F=(\d+)',a).groups(); W[k,int(n)]=(int(J),int(F),b.split()[-1])
kind,n,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
Nm=f'{"Sq" if kind=="sq" else "Tri"}{n}'; b=json.load(open(f'./{Nm}.json'))
J,F,p=W[kind,n]; assert J+F==T and p.count('X')==F
if kind=='sq': order=[(t//n,t%n) for t in range(n*n)]
else: order=[(r,c) for r in range(n-1,-1,-1) for c in range(r+1)]
D=[order[i] for i,x in enumerate(p) if x=='X']; keep=[q for q in order if q not in D]
adj=lambda q:[(q[0]+a,q[1]+c) for a,c in ((0,1),(0,-1),(1,0),(-1,0))+(() if kind=='sq' else ((1,1),(-1,-1)))]
lab={}
for q in keep:
    if q in lab: continue
    l=len(set(lab.values()))+1; st=[q]; lab[q]=l
    while st:
        for r in adj(st.pop()):
            if r in keep and r not in lab: lab[r]=l; st.append(r)
from collections import Counter
assert max(Counter(lab.values()).values())==J
R=range(n); rows=[[lab.get((r,c),0) for c in (R if kind=='sq' else range(r+1))] for r in R]
G='square' if kind=='sq' else 'triangle'; num='sqNum' if kind=='sq' else 'triNum'; V=f'Fin {n} × Fin {n}' if kind=='sq' else f'TriPt {n}'
cases='\n'.join(f'  · exact ⟨{b[str(j)]}, by decide, {Nm}.L{j}, {Nm}.len{j}, {Nm}.ok{j}⟩' for j in range(1,T))
name=f'{G}_{n}'
import textwrap
rt='\n'.join('    '+str(r)+(',' if i<n-1 else '') for i,r in enumerate(rows))
print(f'''import Integ.Bridge
import Run.{Nm}
/-! # The board `{G} {n}` has integrity {T}. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def pic{Nm} : List (List ℕ) :=
  [
{rt}]

def lab{Nm} (p : {V}) : ℕ := (pic{Nm}.getD p.1.val []).getD p.2.val 0

theorem plan{Nm} : planOK ({G} {n}) ({num} {n} (by decide)) ({kind}Steps {n}) {n} = true := by
  decide +kernel

theorem {name}_lower : ∀ x ∈ totals ({G} {n}), {T} ≤ x := by
  refine lower_total (plan_of_ok plan{Nm}) ⟨{b['1']}, by decide, {Nm}.L1, {Nm}.len1, {Nm}.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
{cases}

theorem {name}_upper : {T} ∈ totals ({G} {n}) := by
  have a : (univ.filter fun p => lab{Nm} p = 0).card = {F} := by decide +kernel
  have b : largest ({G} {n}) (univ.filter fun p => lab{Nm} p = 0) ≤ {J} := by
    refine upper_total _ lab{Nm} {J} ?_ ?_
    · have h : ∀ u v, lab{Nm} u ≠ 0 → lab{Nm} v ≠ 0 → ({G} {n}).Adj u v →
          lab{Nm} u = lab{Nm} v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, lab{Nm} u ≠ 0 →
          (univ.filter fun v => lab{Nm} v ≠ 0 ∧ lab{Nm} v = lab{Nm} u).card ≤ {J} := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := {name}_lower _ ⟨univ.filter fun p => lab{Nm} p = 0, rfl⟩
  refine ⟨univ.filter fun p => lab{Nm} p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `{G} {n}` is {T}.** -/
theorem {name} : IsLeast (totals ({G} {n})) {T} := ⟨{name}_upper, {name}_lower⟩

end Integ''')
