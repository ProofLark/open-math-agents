import Mathlib

/-!
# Central second derivative of elliptic curve 234446.a1

Source: https://wstein.org/books/bsd/bsd/node8.html
(W. Stein, notes on the Birch and Swinnerton-Dyer conjecture; LMFDB curve 234446.a1, whose
reliability note records that its analytic rank is rigorously known only to be 2 or 4.)
Credit: @ProofLark

The problem, as stated by the source. Let `E/ℚ` be `y² + xy = x³ - x² - 79x + 289` (LMFDB
234446.a1). For a prime `p ∉ {2, 117223}` put `a_p = p + 1 - #Ẽ(𝔽_p)`, where `Ẽ` is the reduction of
this integral model and the count includes the point at infinity. In arithmetic normalization the
Hasse–Weil L-function on `Re(s) > 3/2` is
`L(E, s) = (1 + 2^{-s})⁻¹ (1 - 117223^{-s})⁻¹ ∏_{p ∉ {2, 117223}} (1 - a_p p^{-s} + p^{1-2s})⁻¹`.
Using the unique entire continuation afforded by modularity, prove `L''(E, 1) = 0`. (With the
known vanishing of `L(E, 1)`, the positive root number and the nonzero fourth derivative, this is
what remains of the claim that the analytic rank is `4`; numerically `|L''(E, 1)| < 5·10⁻²⁰⁸`.)

Modelling choices:
* `#Ẽ(𝔽_p)` is `1 +` the number of pairs `(x, y) ∈ 𝔽_p²` with `y² + xy = x³ - x² - 79x + 289`
  (the one point at infinity of a plane cubic in Weierstrass form), so `a_p = p - affineCount p`.
  The discriminant of the model is `2² · 117223`, so these are exactly its primes of bad
  reduction and the factors at `2` and `117223` are the ones the source prints.
* The Euler product is `∏' p : Nat.Primes, eulerFactor p s`, used only for `Re s > 3/2`, where it
  converges absolutely by the Hasse bound `|a_p| ≤ 2√p`.
* Mathlib has no L-functions of elliptic curves, so the continuation is quantified: `main` says
  that every entire function agreeing with the Euler product on `Re s > 3/2` has second
  derivative `0` at `s = 1`. By the identity theorem there is at most one such function, and by
  modularity there is one (the source's "unique entire continuation"), so this is exactly the
  claim `L''(E, 1) = 0`; it cannot hold vacuously.
-/

namespace OMA.S_bsd_234446_second_derivative

/-- The number of affine points `(x, y) ∈ 𝔽_p²` of `y² + xy = x³ - x² - 79x + 289`. -/
def affineCount (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card {q : ZMod p × ZMod p //
    q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - q.1 ^ 2 - 79 * q.1 + 289}

/-- `a_p = p + 1 - #Ẽ(𝔽_p)`, with `#Ẽ(𝔽_p) = affineCount p + 1` (the point at infinity). -/
def ap (p : ℕ) [NeZero p] : ℤ := (p : ℤ) - affineCount p

/-- The Euler factor of `L(E, s)` at the prime `p`, as printed by the source. -/
noncomputable def eulerFactor (p : Nat.Primes) (s : ℂ) : ℂ :=
  haveI : NeZero (p : ℕ) := ⟨p.prop.ne_zero⟩
  if (p : ℕ) = 2 then (1 + (2 : ℂ) ^ (-s))⁻¹
  else if (p : ℕ) = 117223 then (1 - (117223 : ℂ) ^ (-s))⁻¹
  else (1 - (ap p : ℂ) * ((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (1 - 2 * s))⁻¹

/-- The Euler product of `L(E, s)`, the Hasse–Weil L-function for `Re s > 3/2`. -/
noncomputable def eulerProduct (s : ℂ) : ℂ := ∏' p : Nat.Primes, eulerFactor p s

/-- `L''(E, 1) = 0` for the entire continuation of the L-function of 234446.a1. -/
theorem main : ∀ F : ℂ → ℂ, Differentiable ℂ F →
    (∀ s : ℂ, 3 / 2 < s.re → F s = eulerProduct s) → deriv (deriv F) 1 = 0 := by
  sorry

end OMA.S_bsd_234446_second_derivative
