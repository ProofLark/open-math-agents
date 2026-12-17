import Mathlib

/-!
# Marcus's block-permanent inequality for Hermitian positive semidefinite matrices

Source: https://yair-lavi.com/mincs-list/conjecture-9/
(Posed by M. Marcus in M. Marcus and H. Minc, Amer. Math. Monthly 72 (1965); Conjecture 9 in
H. Minc, *Permanents*, 1978; reviewed by G.-S. Cheon and I. M. Wanless, Linear Algebra Appl. 403
(2005), 314–342.)
Credit: @ProofLark

The problem, as stated by the source. For integers `m, k ≥ 1` let `A ∈ ℂ^{(mk)×(mk)}` be Hermitian
positive semidefinite, partitioned into `m²` contiguous `k × k` blocks `A_{i,j}` with
`(A_{i,j})_{r,s} = A_{(i-1)k + r, (j-1)k + s}`. Let `G ∈ ℂ^{m×m}` have entries
`G_{i,j} = per(A_{i,j})`. Since `A` is Hermitian, `per(A)` and `per(G)` are real. Does every such
`A` satisfy `per(A) ≥ per(G)`, and, when `k ≥ 2` and every diagonal block `A_{i,i}` is positive
definite, does equality hold if and only if `A` is block-diagonal (`A_{i,j} = 0` for `i ≠ j`)?
Known: `m = 2` (Lieb 1966), real matrices for fixed `m` and large `k` (Pate 1982), `m ≤ 4` and
other cases (Tubbenhauer 2026); open in general, for instance at `(m, k) = (5, 2)`.

Modelling choices:
* The question is a yes/no question asked about a conjecture; `main` states the affirmative (both
  parts), so `OMA.disproof` would refute the inequality or the equality characterization.
* `A` is a `Matrix (Fin (m * k)) (Fin (m * k)) ℂ`. Mathlib's `finProdFinEquiv` sends `(i, r)` to
  `k * i + r` (indices from `0`), so `block A i j r s = A (k * i + r) (k * j + s)` is the source's
  contiguous block `A_{i,j}` with indices shifted to start at `0`.
* `Matrix.PosSemidef` and `Matrix.PosDef` over `ℂ` are Mathlib's notions (Hermitian, with
  nonnegative, resp. positive, quadratic form). The inequality is stated with Mathlib's order on
  `ℂ` (`ComplexOrder`): `z ≤ w` means `z.im = w.im` and `z.re ≤ w.re`. Both permanents are real
  here, so this is the source's real inequality.
* Mathlib's `Matrix.permanent M` is `∑ σ, ∏ i, M (σ i) i`, the source's `∑ σ, ∏ t, M t (σ t)` for
  `Mᵀ`; a permanent is unchanged by transposition (reindex by `σ⁻¹`), so the two agree.
* The equality clause is required only for `k ≥ 2` with every diagonal block positive definite,
  exactly as in the source.
-/

namespace OMA.S_minc_marcus_block_permanent_inequality

open ComplexOrder

/-- The `(i, j)` block `A_{i,j}` of an `(mk) × (mk)` matrix partitioned into contiguous `k × k`
blocks: `(A_{i,j})_{r,s} = A_{k i + r, k j + s}` (indices from `0`). -/
def block {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) (i j : Fin m) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun r s => A (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s))

/-- The `m × m` matrix `G` of the permanents of the blocks: `G_{i,j} = per(A_{i,j})`. -/
def blockPermanents {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => (block A i j).permanent

/-- **Marcus's conjecture (Minc's Conjecture 9).** For every Hermitian positive semidefinite `A`
partitioned into `k × k` blocks, `per(A) ≥ per(G)`; and if `k ≥ 2` and every diagonal block is
positive definite, equality holds exactly when `A` is block-diagonal. -/
theorem main : ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
    ∀ A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ, A.PosSemidef →
      (blockPermanents A).permanent ≤ A.permanent ∧
      (2 ≤ k → (∀ i, (block A i i).PosDef) →
        (A.permanent = (blockPermanents A).permanent ↔ ∀ i j, i ≠ j → block A i j = 0)) := by
  sorry

end OMA.S_minc_marcus_block_permanent_inequality
