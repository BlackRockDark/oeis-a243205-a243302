# The integrity of small square and triangular boards (OEIS A243205, A243302)


## Statement
For a finite graph G and a set S of vertices let m(G-S) be the number of vertices in a largest connected component of G-S (0 if nothing is left), and I(G) = min over S of |S| + m(G-S). This is the (vertex) integrity of G (Barefoot, Entringer, Swart 1987).

* Q_n: the n x n square board, neighbours horizontally and vertically (the grid graph P_n x P_n).
* T_n: the triangular board of side n, rows r = 0..n-1, positions c = 0..r, where (r,c) and (r',c') are joined (undirected, both on the board) when (r',c') is (r,c+1), (r+1,c) or (r+1,c+1), or the other way round.

**Theorem.** I(Q_10) = 36, I(Q_11) = 41, I(Q_12) = 47; I(T_11) = 29, I(T_12) = 33, I(T_13) = 36, I(T_14) = 40.

OEIS A243205 (Q_n) stops at n = 9, with "a(10) <= 36 ... 36 may be the minimum" and the author's belief that the next terms are 36, 41, 47. A243302 (T_n) stops at n = 10, with "a(11) <= 29".

## Upper bounds (X = deleted, sweep order: row by row for Q_n; for T_n the longest row r = n-1 first, then up to the apex, c increasing in each row)
* Q_10: 23 deleted, largest piece 13: `--------X--XX---XX--X--X-X--------X-X------X---X----X-----X--X-X---X-XX---X-X--------X--------X-----`
* Q_11: 21 deleted, largest piece 20: `------X----------X--------XX--------X--X----X-X----X----X------XXX--X----X------X---X-------X-X---------X----------X-----`
* Q_12: 34 deleted, largest piece 13: `--X----X-----X-----X----X-X---X-X------X-X---X------X-----XX---X-X---X----X---X-X---XX-----X------X---X-X------X-X---X-X----X-----X-----X----X--`
* T_11: 16 deleted, largest piece 13: `-------X---------X---XXXXXX--------X-------X----XX-XXX-X----------`
* T_12: 20 deleted, largest piece 13: `-------X----------X----XXXXXX---------XXX-----X--X----X--XXXX-----X----X------`
* T_13: 24 deleted, largest piece 12: `-----X--X--------X--X-------X--X----XXX---XXXX--X--X-----X-X-----XX----X-X--X--X----X------`
* T_14: 27 deleted, largest piece 13: `------X---X--------X---X-----XXX----X--XX--X---X------XXXX------X--X----X---XXXX------X-----XX----X------`

## Lower bounds
Fix J >= 1 and number the vertices 0..N-1 in sweep order. For 0 <= t <= N let R_t = {t,...,N-1} and let L_J(t) be the least number of vertices of R_t that must be deleted so that every component of what is left of R_t (edges inside R_t only) has at most J vertices. L_J(N) = 0.

**Lemma 1.** L_J(t+1) <= L_J(t) <= L_J(t+1) + 1. (Restrict a solution; or delete t as well.)

**Lemma 2 (window bound).** If S is a solution for R_t and t <= u <= N, then |S in {t..u-1}| + L_J(u) <= |S|. (S restricted to R_u is a solution for R_u, since components only shrink when vertices are removed.)

**Search from t with budget B = L_J(t+1).** Process t, t+1, ..., N-1. The state after processing u-1 records, for each frontier slot (a processed vertex that still has an unprocessed neighbour), whether it is deleted, and otherwise the label of its component among processed kept vertices, with the current size of that component; and the number c of deletions so far. Transitions: delete u (cost 1), or keep u, merging the *distinct* components of its kept earlier neighbours (new size 1 + sum of their sizes, each component counted once), allowed only if the merged size is <= J. A state is dropped if c + L_J(u+1) > B (Lemma 2), and for equal frontier data only the least c is kept (Lemma 3). If no state survives, there is no solution for R_t with at most B deletions, so L_J(t) = B+1 by Lemma 1; if a state reaches the end, L_J(t) <= B, so L_J(t) = B by Lemma 1.

**Lemma 3 (the frontier data suffice).** Throughout, (i) every component of processed kept vertices that still has an unprocessed neighbour shows in some frontier slot, (ii) its recorded size counts all its vertices, also those no longer in a slot, (iii) two slots carry the same label exactly when they lie in the same component. A component that has left the frontier has no edge to an unprocessed vertex, so it never grows again, and its size was tested when its last vertex was added. Hence which continuations are allowed depends only on the frontier data; if two histories agree there and c1 <= c2, every continuation of the second is a continuation of the first at no greater cost. *Proof:* induction on the number of processed vertices; a new kept vertex joins exactly the components of its kept earlier neighbours, all of which are in slots because the new vertex was their unprocessed neighbour. (In a triangle the slot of the last vertex of the longer row is needed until the end of the next row.)

For the lower bound alone less is enough, and this is what Lean proves: the slots describe pairwise disjoint connected sets of kept vertices whose sizes are at least the recorded ones, and every true deletion set is represented, at no more than its true cost, in every table.

Going from t = N-1 down to 0 gives L_J(0) = F_J, the least number of deletions for the whole board with all pieces <= J.

**Conclusion.** Let S be any set and J = m(G-S). If J = 0 then S is everything and the total is N >= T. If J >= T there is nothing to prove. If 1 <= J < T, the search gives |S| >= F_J >= T - J.

Only F_J >= T - J is needed for each J = 1..T-1, so all L values are capped at T - J.

## The 12 x 12 board
For Q_12 the search above needs too many states. One more rule removes most of them.

**Lemma 4 (dominance).** Let s and s' be states after the same vertex, with the same kept slots and the same grouping of these slots into components, let every recorded size in s' be <= the matching size in s, and let c' <= c. Then every continuation that is allowed from s is allowed from s', at no greater final cost. *Proof.* Use the same continuation from both. By induction the two runs keep the same kept slots and the same grouping, the sizes in the second run stay <= those in the first (a new size is 1 + a sum over the same components), and c - c' does not change. So every size test and every cut-off test c + L_J(u+1) <= B that the first run passes is passed by the second.

So s can be dropped if s' is kept. The relation is transitive, so many states can be dropped at once, as long as each has a *kept* state that is at least as good.

**Certificates.** For the lower bound it is enough to have non-negative integers b_0, ..., b_N with b_N = 0 such that for each t either b_t <= b_(t+1), or b_t = b_(t+1) + 1 and the search from t with budget b_(t+1) and cut-offs b_(u+1) dies. Then b_t <= L_J(t) for all t, by induction from t = N down: in the first case b_t <= b_(t+1) <= L_J(t+1) <= L_J(t); in the second L_J(t) > b_(t+1), and both are integers. (For numbers that are not integers this fails.) So only the steps where b rises need a search. `code/certificates_12.txt` has one row for each J = 1, ..., 46, with b_0 = 47 - J, except b_0 = 47 for J = 1, which also covers J = 0 in Lean. All these searches die, so F_J >= 47 - J for every J = 1, ..., 46, and the conclusion above gives I(Q_12) >= 47.

In Lean the choice of the states to drop is made by code about which nothing is proved; for every dropped state the program then tests that the state named as its replacement is in the kept table and is at least as good (`prune`, `pruneOK` in `lean/PrunedSearch.lean`; `prune_spec` in `lean/Integ/Pruned.lean`).

## How it was checked
1. `code/row_search_square.cpp`: ordinary broken-profile programme with a different cut-off (whole rows ahead), n = 9, 10, 11; `code/row_search_triangle.cpp` the same for triangles, n <= 13.
2. `code/suffix_search.cpp`: the suffix method above, all listed sizes. It agrees with 1 wherever both ran, and both return the known OEIS terms (square n <= 9, triangle n <= 10).
   `code/pruned_search.cpp`: the search with Lemma 4, for Q_12 and all J = 1..46. On Q_11 it gives, for J = 6..36, the same list of values L_J(t) as the suffix method without Lemma 4.
3. Lean 4 + Mathlib: the checking program is proved right (Integ.lower_bound; Integ.lower_boundP for Q_12), the runs are evaluated by compiled code (native_decide), the upper bounds and the board definitions are checked by the kernel.
4. Wolfram: the seven patterns above; and brute force over all S for Q_2..Q_4 and T_2..T_5.
5. An independent review with OpenAI GPT-6.3 Astra: it wrote two programs of its own from the definitions, one with a different state (order of each piece plus its set of unprocessed neighbours), and got the same values for all 209 pairs of board and piece size of the six boards other than Q_12. For Q_12 it computed F_J exactly for all J = 1..46 with a program of its own, and replayed the 46 certificates.

Extra facts (from that review, matching our runs where both exist): the piece sizes J that reach the optimum are Q_10: 10, 11, 13-18; Q_11: 12, 15, 16, 20; Q_12: 13-16, 18-20; T_11: 8-13; T_12: 9-13, 15, 16; T_13: 11, 12; T_14: 13 only.
