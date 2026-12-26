import Mathlib
/-!
# The statements

`integrity G` : delete a set `S` of vertices and add to `|S|` the number of vertices in the largest
connected piece that is left; the least possible total is the (vertex) integrity of `G`.
-/
namespace Integ
/-- Number of vertices in the largest connected component of `G - S` (`0` if nothing is left). -/
noncomputable def largest {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ⨆ c : (G.induce {v | v ∉ S}).ConnectedComponent, c.supp.ncard

/-- All totals `|S| + largest piece of G - S`, for finite sets `S`. -/
noncomputable def totals {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  Set.range fun S : Finset V => S.card + largest G S

/-- The `n × n` board: points of a square grid, joined to their horizontal and vertical
neighbours. -/
def square (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj p q := (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))
  symm := ⟨by rintro p q (⟨a, b⟩ | ⟨a, b⟩); exacts [.inl ⟨a.symm, b.symm⟩, .inr ⟨a.symm, b.symm⟩]⟩
  loopless := ⟨by rintro p (⟨-, b⟩ | ⟨-, b⟩) <;> omega⟩

/-- The board is the usual grid graph, the box product of two paths. -/
theorem square_eq (n : ℕ) :
    square n = (SimpleGraph.pathGraph n) □ (SimpleGraph.pathGraph n) := by
  ext p q
  simp only [square, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

/-- Points of a triangular board of side `n`: row `r` (the apex is `r = 0`) has `r + 1` points. -/
abbrev TriPt (n : ℕ) := (r : Fin n) × Fin (r.val + 1)

/-- One of the three directions of the triangular lattice, in (row, position) coordinates. -/
def TriNext (r c r' c' : ℕ) : Prop :=
  (r' = r ∧ c' = c + 1) ∨ (r' = r + 1 ∧ c' = c) ∨ (r' = r + 1 ∧ c' = c + 1)

instance (r c r' c' : ℕ) : Decidable (TriNext r c r' c') := by unfold TriNext; infer_instance

/-- The triangular board: every point is joined to its nearest neighbours (at most six). -/
def triangle (n : ℕ) : SimpleGraph (TriPt n) where
  Adj p q := TriNext p.1 p.2 q.1 q.2 ∨ TriNext q.1 q.2 p.1 p.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro p (h | h) <;> · unfold TriNext at h; omega⟩

instance (n : ℕ) : DecidableRel (square n).Adj := fun p q => by
  unfold square; infer_instance
instance (n : ℕ) : DecidableRel (triangle n).Adj := fun p q => by
  unfold triangle; infer_instance

end Integ
