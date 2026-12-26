# Breaking up a board: new terms of OEIS A243205 and A243302

Piyush Kumar, independent. December 2026.

## Result
Remove some points from a board. Count the points removed, and add the number of points in the largest connected piece that
is left. How small can the total be? For a graph this number is known as its vertex integrity. This repository proves:

| Board | Least total |
|---|---|
| square board, 10 × 10 | **36** |
| square board, 11 × 11 | **41** |
| square board, 12 × 12 | **47** |
| triangular board of side 11 | **29** |
| triangular board of side 12 | **33** |
| triangular board of side 13 | **36** |
| triangular board of side 14 | **40** |

On a square board each point is joined to its neighbours left, right, above and below. On a triangular board each point is joined to its
nearest neighbours, at most six. So A243205(10) to A243205(12) are 36, 41, 47, and A243302(11) to A243302(14) are 29, 33, 36, 40.

**What was known.** Gordon Hamilton's OEIS entries (2014) list the square boards up to 9 × 9 and the triangles up to side 10. They give patterns
that reach 36 on the 10 × 10 board and 29 on the triangle of side 11. The square entry also
states the belief that the next terms are 36, 41, 47; it gives no proof. All three turn out to be right.
For large boards, Żak (Discrete Applied Mathematics 341 (2023), 55–59) proved that the integrity of an m × n grid is asymptotically
(2^(2/3) + 2^(−1/3)) (mn)^(2/3) in a wide range of shapes; that does not give any single value.

**What is new.** The proofs that nothing smaller is possible, patterns that reach 41 and 47, and the values for the triangles of side 12, 13 and 14.

## The proof in short
*Upper bounds.* `patterns.txt` has one pattern for each board.

*Lower bounds.* Fix the largest allowed piece size J. Sweep over the points in a fixed order, and let L(t) be the least number of removals
that is enough for the points from t on. Then L(t) is L(t+1) or L(t+1) + 1, and one search decides which. The search keeps, for the points on the
frontier of the sweep, which piece each belongs to and how large the piece is so far, and it drops a state as soon as the removals so far plus the
bound L for the points ahead exceed the budget. For a claimed total T this is done for every J from 1 to T − 1, and shows that at
least T − J removals are needed. `proof.md` has the full argument.

The 12 × 12 board needs one more rule: a state is also dropped when another one with the same removed points and the same grouping
on the frontier has no larger piece there and no more removals. On the 11 × 11 board (J = 12) this cut the largest table from 17.8 million states to 0.13 million.

## Formal statement
The statements are proved in Lean 4 with Mathlib, from these definitions (`lean/Integ/Defs.lean`):

```lean
noncomputable def largest (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ⨆ c : (G.induce {v | v ∉ S}).ConnectedComponent, c.supp.ncard

noncomputable def totals (G : SimpleGraph V) : Set ℕ :=
  Set.range fun S : Finset V => S.card + largest G S

theorem square_10   : IsLeast (totals (square 10)) 36
theorem square_11   : IsLeast (totals (square 11)) 41
theorem square_12   : IsLeast (totals (square 12)) 47
theorem triangle_11 : IsLeast (totals (triangle 11)) 29
theorem triangle_12 : IsLeast (totals (triangle 12)) 33
theorem triangle_13 : IsLeast (totals (triangle 13)) 36
theorem triangle_14 : IsLeast (totals (triangle 14)) 40
```

`square n` is proved to be the box product of two paths with n vertices. As a control, the same files prove `square_9` (29) and
`triangle_10` (25), which agree with OEIS.

**What has to be trusted.** That the search programs are right is proved in Lean and checked by its kernel, and so are the upper bounds.
The searches themselves are too long for the kernel. They are run as compiled code through `native_decide`, so each theorem also relies on
the Lean compiler and on the compiled library code that the search uses. `#print axioms` lists one extra axiom for each run, besides `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`.

## Checks independent of Lean
- `python3 verify.py` (standard library only, under a second) checks the seven patterns and compares seven small boards with brute force.
- `code/` has C++ searches with different cut-off rules: two for all boards up to 11 × 11, and `pruned_search.cpp`, which was used for 12 × 12.
  They agree wherever more than one was run, and reproduce the terms in OEIS that they were run on.
- A review with OpenAI GPT-6.3 Astra recomputed all seven values with programs of its own. For 12 × 12 it also replayed the 46 certificates.

## Search for earlier results
To the best of our knowledge these seven values have not been proved before. That rests on a search on December 26 2026, repeated that day for 12 × 12, of the two OEIS entries,
GitHub (code, issues, pull requests, repositories), arXiv (through alphaXiv), OpenAlex and the web. Of two papers on the integrity of grids, by Żak (2023) and by
Kozik and Żak (SSRN 5316209, 2025), only the abstract pages were read. Not covered: the page of the puzzle "Termite Terrorists" on MathPickle, which did not load, pending edits
in OEIS, and the search pages of Hexagon and Zenodo themselves.

## Use of AI tools
AI tools were used throughout: the choice of the problem, the programs, the Lean formalisation and the write-ups were produced with Claude (Anthropic), and an
independent review was done with OpenAI GPT-6.3 Astra. For the first six boards the reviewer did not see the Lean
files. For 12 × 12 it read the definitions, the pruned search program and the proof that it is right, but not the other Lean files or the finished build,
and it did not run Lean.

## Building
Requires the toolchain in `lean/lean-toolchain` (Lean 4.38.0-rc2) and Mathlib as pinned in `lean/lake-manifest.json`.

```
cd lean
lake exe cache get   # download Mathlib's build cache
sh build.sh          # 6 to 8 hours of processor time in all; prints the axioms at the end
```

## Files
- `proof.md`: the proof in mathematical form. `patterns.txt`, `verify.py`: the patterns and their check.
- `lean/Integ/Defs.lean`: the definitions. `lean/Search/Checker.lean`: the search program.
  `lean/PrunedSearch.lean`: the version with the extra rule, for 12 × 12. The other files in `lean/Integ`: the proofs that both are right.
- `lean/Run`: one run for each board and piece size. `lean/Final`: the theorems.
- `code/`: the C++ searches, the certificates for 12 × 12, and the scripts that wrote `lean/Run` and `lean/Final`. The proof does not rely on them.

## Licence
Apache License 2.0; see `LICENSE`.
