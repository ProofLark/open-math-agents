import Mathlib

/-!
# Optimal unnormalized sum-difference exponent for finite integer sets

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/3e.md
(Tao's optimization-constants repository, constant 3e; Problem 6.43 of Georgiev, Gómez-Serrano,
Tao and Wagner, arXiv:2511.02864; posed by G. A. Freiman, V. P. Pigaev and I. Z. Ruzsa.)
Credit: @ProofLark

The problem, as stated by the source. For a finite nonempty set `A` of integers, `C₃ₑ` is the least
constant such that `|A - A| ≤ |A + A|^{C₃ₑ}` for every such `A`; equivalently
`C₃ₑ = sup_A log |A - A| / log |A + A|` over `|A| ≥ 2`. Determine `C₃ₑ`. Known:
`C₃ₑ ≤ 4/3` (Freiman and Pigaev 1973) and `C₃ₑ ≥ log(1 + √2) / log 2 ≈ 1.27155` (Hennecart,
Robert and Yudin, Astérisque 258, 1999). Unrefereed explicit constructions in the source raise
the lower bound to about `1.272558`.

Modelling choices:
* The problem asks to determine `C₃ₑ`, and the source names no conjectured value. Statement files
  here cannot carry an answer placeholder, so, as in the merged statements
  `aist-cap-set-dimension-8` and `aist-difference-bases-constant`, `main` records the published
  bounds: `log(1 + √2) / log 2 ≤ C₃ₑ ≤ 4/3`. Determining `C₃ₑ` itself is not expressible without
  a conjectured value; the unrefereed lower bounds are left out.
* `A + A` and `A - A` are Mathlib's pointwise sumset and difference set of a `Finset ℤ`.
* `C₃ₑ` is the infimum of the admissible real constants `C`, those with
  `|A - A| ≤ |A + A|^C` for every finite nonempty `A ⊆ ℤ`. A singleton satisfies the inequality
  for every `C` (both sides are `1`), so this is the source's condition over `|A| ≥ 2`, where
  `|A + A| ≥ 3 > 1`. The admissible set is nonempty (it contains `4/3`), bounded below (by `1`,
  as an arithmetic progression shows) and closed, so the infimum is the least admissible
  constant, as in the source.
-/

namespace OMA.S_unnormalized_sum_difference_exponent

open Pointwise

/-- `C` is admissible: `|A - A| ≤ |A + A|^C` for every finite nonempty `A ⊆ ℤ`. -/
def IsAdmissible (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C

/-- `C₃ₑ`: the least admissible exponent. -/
noncomputable def C3e : ℝ := sInf {C : ℝ | IsAdmissible C}

/-- The published bounds on `C₃ₑ`: Hennecart–Robert–Yudin's lower bound
`log(1 + √2) / log 2` and the Freiman–Pigaev upper bound `4/3`. -/
theorem main : Real.log (1 + Real.sqrt 2) / Real.log 2 ≤ C3e ∧ C3e ≤ 4 / 3 := by
  sorry

end OMA.S_unnormalized_sum_difference_exponent
