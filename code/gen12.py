"""Writes lean/Run/Sq12_J.lean (J = 1..46) and lean/Final/Sq12.lean from certificates_12.txt and patterns.txt."""
import os, re, textwrap
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, '..')
n, T, N = 12, 47, 144

# certificates: row J holds b_0 ... b_144
cert = {}
for line in open(os.path.join(here, 'certificates_12.txt')):
    m = re.match(r'J=(\d+): (.*)', line)
    if m: cert[int(m[1])] = [int(x) for x in m[2].split()]
assert sorted(cert) == list(range(1, T))
for J, b in cert.items():
    assert len(b) == N + 1 and b[-1] == 0 and b[0] == (T if J == 1 else T - J)
    t = '\n'.join(textwrap.wrap(str(b[1:]), 94, initial_indent='  ', subsequent_indent='    '))
    open(f'{root}/lean/Run/Sq12_{J}.lean', 'w').write(f'''import PrunedSearch
/-! Certified run: board Sq12, piece size {J}. -/
namespace Integ.Sq12

def L{J} : List Nat :=
{t}
theorem len{J} : L{J}.length = (sqSteps 12).length := by decide +kernel
set_option trustEvalAsAxioms true in
theorem ok{J} : checkP 12 {J} {b[0]} ((sqSteps 12).zip L{J}) = true := by native_decide

end Integ.Sq12
''')

# the pattern, with its pieces numbered
pat = [l.split()[2] for l in open(f'{root}/patterns.txt') if l.startswith('Q12 ')][0]
keep = [(t // n, t % n) for t in range(N) if pat[t] == '-']; F = pat.count('X'); lab = {}
for q in keep:
    if q in lab: continue
    k = len(set(lab.values())) + 1; lab[q] = k; st = [q]
    while st:
        r, c = st.pop()
        for p in ((r, c + 1), (r, c - 1), (r + 1, c), (r - 1, c)):
            if p in keep and p not in lab: lab[p] = k; st.append(p)
J0 = max(Counter(lab.values()).values()); assert F + J0 == T
rows = ',\n'.join('    ' + str([lab.get((r, c), 0) for c in range(n)]) for r in range(n))
cases = '\n'.join(f'  · exact ⟨{cert[j][0]}, by decide, Sq12.L{j}, Sq12.len{j}, Sq12.ok{j}⟩' for j in range(1, T))
imports = '\n'.join(f'import Run.Sq12_{j}' for j in range(1, T))
open(f'{root}/lean/Final/Sq12.lean', 'w').write(f'''import Integ.Pruned
{imports}
/-! # The board `square 12` has integrity {T}. -/
namespace Integ
open Finset

/-- An optimal pattern: `0` = deleted; equal positive numbers = same piece. -/
def picSq12 : List (List ℕ) :=
  [
{rows}]

def labSq12 (p : Fin 12 × Fin 12) : ℕ := (picSq12.getD p.1.val []).getD p.2.val 0

theorem planSq12 : planOK (square 12) (sqNum 12 (by decide)) (sqSteps 12) 12 = true := by
  decide +kernel

theorem square_12_lower : ∀ x ∈ totals (square 12), {T} ≤ x := by
  refine lower_totalP (plan_of_ok planSq12) ⟨{cert[1][0]}, by decide, Sq12.L1, Sq12.len1, Sq12.ok1⟩ ?_
  intro J h1 h2
  interval_cases J
{cases}

theorem square_12_upper : {T} ∈ totals (square 12) := by
  have a : (univ.filter fun p => labSq12 p = 0).card = {F} := by decide +kernel
  have b : largest (square 12) (univ.filter fun p => labSq12 p = 0) ≤ {J0} := by
    refine upper_total _ labSq12 {J0} ?_ ?_
    · have h : ∀ u v, labSq12 u ≠ 0 → labSq12 v ≠ 0 → (square 12).Adj u v →
          labSq12 u = labSq12 v := by decide +kernel
      intro u v hu hv; exact h u v (by simpa using hu) (by simpa using hv)
    · have h : ∀ u, labSq12 u ≠ 0 →
          (univ.filter fun v => labSq12 v ≠ 0 ∧ labSq12 v = labSq12 u).card ≤ {J0} := by
        decide +kernel
      intro u hu
      have := h u (by simpa using hu)
      simpa using this
  have c := square_12_lower _ ⟨univ.filter fun p => labSq12 p = 0, rfl⟩
  refine ⟨univ.filter fun p => labSq12 p = 0, ?_⟩
  dsimp only at c ⊢
  omega

/-- **The least possible total for `square 12` is {T}.** -/
theorem square_12 : IsLeast (totals (square 12)) {T} := ⟨square_12_upper, square_12_lower⟩

end Integ
''')
