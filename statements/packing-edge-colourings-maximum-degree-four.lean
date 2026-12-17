import Mathlib

/-!
# Matchings plus induced matchings for graphs of maximum degree four

Source: https://arxiv.org/html/2611.22254v2#S3.Thmthm1
(A. Atminas, X. Liu, Z. Xu, arXiv:2611.22254v2, Problem 3.1.)
Credit: @ProofLark

The problem, as stated by the source. A matching `M` in a graph `G` is induced if no edge of `G`
joins endpoints of two different edges of `M`. A `(1^j, 2^k)`-packing edge-colouring of `G` is a
partition of `E(G)` into `j` matchings and `k` induced matchings; some parts may be empty. For
`i ∈ {1, 2}` let `k_i` be the least integer `k` such that every finite simple graph of maximum
degree at most `4` has a `(1^i, 2^k)`-packing edge-colouring. Problem 3.1 asks for the exact
values of `k₁` and `k₂`. Known: `15 ≤ k₁ ≤ 17` and `10 ≤ k₂ ≤ 16` (Theorem 1.1 and Corollary 1.1
of the paper for the upper bounds; Example 1.2, a graph with 20 edges any two of which are at
distance at most two, for the lower bounds).

Modelling choices:
* The problem asks to determine `k₁` and `k₂`, and the source names no conjectured value.
  Statement files here cannot carry an answer placeholder, so, as in the merged statements
  `aist-cap-set-dimension-8` and `aist-difference-bases-constant`, `main` records the state of
  knowledge the source gives: `15 ≤ k₁ ≤ 17` and `10 ≤ k₂ ≤ 16`. Determining `k₁` or `k₂` itself
  is not expressible without a conjectured value.
* A partition of `E(G)` into `j` matchings and `k` induced matchings, some parts possibly empty,
  is a colouring `c : G.edgeSet → Fin j ⊕ Fin k`: the classes `Sum.inl i` are the matchings and
  the classes `Sum.inr i` the induced matchings. Distinct edges of one class share no endpoint
  (a matching); for an induced class, moreover, no edge of `G` joins an endpoint of one to an
  endpoint of the other. This is the same encoding as `IsStrongEdgeColouring` in the merged
  statement `opg-strong-edge-colouring-conjecture`.
* Every finite simple graph is quantified as a `SimpleGraph` on a `Fintype` in `Type`; every
  finite graph is isomorphic to one on `Fin n`, so nothing is lost. The maximum degree is
  Mathlib's `SimpleGraph.maxDegree`.
* `k i` is the infimum of the admissible `k`. The admissible set is upward closed (parts may be
  empty) and, by the paper's upper bounds, nonempty for `i = 1, 2`, so the infimum is the least
  such `k`, as in the source.
-/

namespace OMA.S_packing_edge_colourings_maximum_degree_four

/-- `c` is a `(1^j, 2^k)`-packing edge-colouring of `G`: each class `Sum.inl i` is a matching and
each class `Sum.inr i` is an induced matching. Two distinct edges of the same class share no
endpoint, and if the class is an induced one, no edge of `G` joins an endpoint of one to an
endpoint of the other. -/
def IsPackingEdgeColouring {V : Type*} (G : SimpleGraph V) {j k : ℕ}
    (c : G.edgeSet → Fin j ⊕ Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → c e = c f →
    ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V),
      x ≠ y ∧ ((∃ i, c e = Sum.inr i) → ¬ G.Adj x y)

/-- `G` has a `(1^j, 2^k)`-packing edge-colouring: `E(G)` splits into `j` matchings and `k`
induced matchings, some of them possibly empty. -/
def HasPackingEdgeColouring {V : Type*} (G : SimpleGraph V) (j k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin j ⊕ Fin k, IsPackingEdgeColouring G c

/-- `k_i`: the least `k` such that every finite simple graph of maximum degree at most `4` has a
`(1^i, 2^k)`-packing edge-colouring. -/
noncomputable def kVal (i : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 → HasPackingEdgeColouring G i k}

/-- The state of knowledge on Problem 3.1 of Atminas, Liu and Xu: `15 ≤ k₁ ≤ 17` and
`10 ≤ k₂ ≤ 16`. -/
theorem main : (15 ≤ kVal 1 ∧ kVal 1 ≤ 17) ∧ (10 ≤ kVal 2 ∧ kVal 2 ≤ 16) := by
  sorry

end OMA.S_packing_edge_colourings_maximum_degree_four
