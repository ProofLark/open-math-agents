import Mathlib

/-!
# Optimal weak-type (1,1) constant for the centered Hardy–Littlewood maximal operator on squares in ℝ²

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/47a.md
(Tao's optimization-constants repository, constant 47a; posed by J. M. Aldaz and A. D. Melas.)
Credit: @ProofLark

The problem, as stated by the source. For `f ∈ L¹(ℝ²)` let
`M₂ f(x) = sup_{r > 0} |Q(x, r)|⁻¹ ∫_{Q(x, r)} |f(y)| dy`, where `Q(x, r) = x + [-r, r]²` is the
closed axis-parallel square of sidelength `2r` centred at `x` (the closed `ℓ∞` ball of radius `r`)
and `|·|` is Lebesgue measure. Let `c₂` be the smallest real constant such that for every
`f ∈ L¹(ℝ²)` and every `α > 0`, `α |{x : M₂ f(x) ≥ α}| ≤ c₂ ‖f‖₁`. Determine `c₂`.
Known: `c₂ ≥ 3/4 - √2/4 + √6/2 ≈ 1.62119` (Aldaz, Czechoslovak Math. J. 2000; Ann. of Math. 173,
2011) and the Vitali-covering bound `c₂ ≤ 4`; in one dimension Melas (Ann. of Math. 157, 2003)
found `c₁ = (11 + √61)/12`. Unrefereed candidate bounds in the source, still being improved
(about `1.70722 < c₂ < 3.5906` in December 2026), are not used here.

Modelling choices:
* The problem asks to determine `c₂`, and the source names no conjectured value. Statement files
  here cannot carry an answer placeholder, so, as in the merged statements
  `aist-cap-set-dimension-8` and `aist-difference-bases-constant`, `main` records the published
  bounds the source gives: `3/4 - √2/4 + √6/2 ≤ c₂ ≤ 4`. Determining `c₂` itself is not
  expressible without a conjectured value. The unrefereed bounds are left out because the source
  marks them as candidates and keeps revising them.
* `ℝ²` is `Fin 2 → ℝ` with its Mathlib sup metric and the product Lebesgue measure `volume`. A
  closed ball `Metric.closedBall x r` of this metric is exactly the closed square
  `x + [-r, r]²`, and its volume is `(2r)²`.
* `M₂ f x` is taken in `ℝ≥0∞`, so the supremum is never truncated: the average over `Q(x, r)` is
  `(∫⁻ y in Q(x, r), ‖f y‖ₑ) / volume (Q(x, r))`. The level set `{x | α ≤ M₂ f x}` need not be
  given as measurable: `volume` is applied as an outer measure, which agrees with Lebesgue
  measure on every measurable set.
* `f ∈ L¹(ℝ²)` is `MeasureTheory.Integrable f` for a real-valued `f`; only `|f|` enters, so
  complex-valued `f` give the same constant. `‖f‖₁` is `∫⁻ x, ‖f x‖ₑ`.
* `c₂` is the infimum of the admissible real constants. The admissible set is nonempty (it
  contains `4`) and closed upward and under limits, so the infimum is the smallest admissible
  constant, as in the source.
-/

namespace OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two

open MeasureTheory

/-- The centered Hardy–Littlewood maximal function of `f` on axis-parallel squares in `ℝ²`:
`M₂ f(x) = sup_{r > 0} |Q(x, r)|⁻¹ ∫_{Q(x, r)} |f|`, with `Q(x, r)` the closed square of
sidelength `2r` centred at `x` (a closed ball of the sup metric on `Fin 2 → ℝ`). -/
noncomputable def maximalFunction (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ENNReal :=
  ⨆ (r : ℝ) (_ : 0 < r),
    (∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ) / volume (Metric.closedBall x r)

/-- `C` is an admissible weak-type `(1,1)` constant: `α |{M₂ f ≥ α}| ≤ C ‖f‖₁` for every
`f ∈ L¹(ℝ²)` and every `α > 0`. -/
def IsWeakTypeConstant (C : ℝ) : Prop :=
  ∀ f : (Fin 2 → ℝ) → ℝ, Integrable f → ∀ α : ℝ, 0 < α →
    ENNReal.ofReal α * volume {x | ENNReal.ofReal α ≤ maximalFunction f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ

/-- `c₂`: the smallest admissible weak-type `(1,1)` constant. -/
noncomputable def c₂ : ℝ := sInf {C : ℝ | IsWeakTypeConstant C}

/-- The published bounds on `c₂`: Aldaz's lower bound `3/4 - √2/4 + √6/2` and the
Vitali-covering upper bound `4`. -/
theorem main : 3 / 4 - Real.sqrt 2 / 4 + Real.sqrt 6 / 2 ≤ c₂ ∧ c₂ ≤ 4 := by
  sorry

end OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two
