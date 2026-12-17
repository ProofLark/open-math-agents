import Mathlib

/-!
# Nonvanishing of the permanent of Hadamard matrices of order greater than two

Source: https://yair-lavi.com/mincs-list/problem-5/
(Posed by E. T. H. Wang, 1974; Problem 5 in H. Minc, *Permanents*, 1978; reviewed by G.-S. Cheon
and I. M. Wanless, Linear Algebra Appl. 403 (2005), 314–342.)
Credit: @ProofLark

The problem, as stated by the source. For `n ≥ 1`, an `n × n` matrix `H` with entries in
`{+1, -1}` is a Hadamard matrix if `H Hᵀ = n Iₙ`. Its permanent is
`per(H) = ∑_{σ ∈ Sₙ} ∏_{i=1}^n H_{i, σ(i)}`. At `n = 2` the Hadamard matrix with rows `(1, 1)` and
`(1, -1)` has permanent `0`. For every integer `n > 2`, does every `n × n` real Hadamard matrix
satisfy `per(H) ≠ 0`? Known: true for every order `n < 512` and further orders (Wanless 2005 by
computation up to 28; Lavi 2026), for Sylvester matrices (Chabaud 2018) and for Paley type-I
matrices (Lavi 2026); open in general, for instance at `n = 512`.

Modelling choices:
* The question is a yes/no question and the expected answer is yes (Wang's problem as catalogued
  by Minc); `main` states the affirmative, so `OMA.disproof` would exhibit an order `n > 2`
  Hadamard matrix with permanent `0`.
* Matrices are `Matrix (Fin n) (Fin n) ℝ`, real as in the source, with every entry `1` or `-1`
  and `H * Hᵀ = (n : ℝ) • 1`.
* Mathlib's `Matrix.permanent M` is `∑ σ, ∏ i, M (σ i) i`, which is the source's
  `∑ σ, ∏ i, M i (σ i)` for `Mᵀ`; a permanent is unchanged by transposition (reindex by `σ⁻¹`),
  so the two agree.
* Orders `n > 2` that are not multiples of `4` have no Hadamard matrix, so the statement is
  vacuous there, exactly as in the source.
-/

namespace OMA.S_minc_wang_nonvanishing_hadamard_permanent

/-- `H` is a (real) Hadamard matrix of order `n`: its entries are `1` or `-1` and
`H Hᵀ = n Iₙ`. -/
def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Wang's problem (Minc's Problem 5).** Every Hadamard matrix of order `n > 2` has nonzero
permanent. -/
theorem main : ∀ n : ℕ, 2 < n → ∀ H : Matrix (Fin n) (Fin n) ℝ, IsHadamard H →
    H.permanent ≠ 0 := by
  sorry

end OMA.S_minc_wang_nonvanishing_hadamard_permanent
