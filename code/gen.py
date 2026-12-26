import subprocess,sys
def L(kind,n,J,lim):
    import os
    f=f'logs/hyb_{kind}_{n}_{J}.txt'
    ok=J>1 and os.path.exists(f) and '| L' in open(f).read()
    o=open(f).read() if ok else subprocess.run(['./suffix_search',kind,str(n),str(J),str(J),str(lim if J>1 else 9999)],capture_output=True,text=True).stdout
    v=[int(x) for x in o.split('| L')[1].split()]
    N=n*n if kind=='sq' else n*(n+1)//2
    k=min(v[0],lim-J if not (J==1) else v[0]); v=[min(x,k) for x in v]
    return [k]*(N-len(v))+v+[0]
if __name__=='__main__':
    kind,n,J,lim=sys.argv[1],*map(int,sys.argv[2:5])
    l=L(kind,n,J,lim)
    print(f'''import Search.Checker
open Integ
def main : IO Unit := do
  let t ← IO.monoMsNow
  let r := check {n} {J} {l[0]} (({kind}Steps {n}).zip {l[1:]})
  IO.println s!"{kind} {n} J={J} bound {l[0]}: {{r}}"
  let t2 ← IO.monoMsNow
  IO.println s!"{{t2-t}} ms"
#eval main''')
