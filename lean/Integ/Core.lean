import Mathlib
import Search.Checker
/-!
# Breaking a graph into small pieces: a checked frontier search

`num 0, num 1, ..., num (N-1)` lists the vertices of `G`. A vertex set `kept` is *J-small* if every
connected chunk of kept vertices has at most `J` elements. The program below certifies lower bounds for
the number of deleted vertices in the final segment `{num t, ..., num (N-1)}`.
-/
namespace Integ
open Finset

variable {V : Type*} [DecidableEq V]

/-- A nonempty finite set of kept vertices that is connected (built by joining along edges). -/
inductive Chunk (G : SimpleGraph V) (kept : V → Prop) : Finset V → Prop
  | single (v : V) (h : kept v) : Chunk G kept {v}
  | join (A B : Finset V) (a b : V) (hA : Chunk G kept A) (hB : Chunk G kept B)
      (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) : Chunk G kept (A ∪ B)

end Integ
