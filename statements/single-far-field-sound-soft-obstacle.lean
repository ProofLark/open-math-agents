import Mathlib

/-!
# Determine a smooth sound-soft obstacle from one far-field pattern

Source: https://github.com/MColbrook/AIM/blob/main/problems/054-single-wave-obstacle.md
(AIM Open Applied Problems, problem 054; D. Colton and R. Kress, *Looking Back on Inverse
Scattering Theory*, SIAM Review 60 (2018), 779–807, §2.)
Credit: @ProofLark

The problem, as stated by the source. Fix a wavenumber `k > 0` and a direction `θ ∈ S²`. Let
`D ⊂ ℝ³` be a bounded domain with smooth boundary and connected exterior. The total field
satisfies `(Δ + k²) u = 0` in `ℝ³ ∖ D̄`, `u = 0` on `∂D`, `u = e^{i k x·θ} + uˢ`, where `uˢ` is
outgoing (the Sommerfeld radiation condition `r (∂_r uˢ - i k uˢ) → 0` as `r → ∞`, uniformly in
the direction). Let `a_D(ω; θ, k)` be the far-field amplitude, defined by
`uˢ(rω) = r⁻¹ e^{ikr} a_D(ω; θ, k) + O(r⁻²)`. Must `a_{D₁}(ω; θ, k) = a_{D₂}(ω; θ, k)` for every
observation direction `ω` imply `D₁ = D₂`? Frequency and incident direction are fixed, and no size
bound relative to the wavelength is assumed. (Uniqueness is known with infinitely many incident
directions, for polyhedral obstacles, and under a priori size bounds.)

Modelling choices:
* The source asks a yes/no question; `main` states the affirmative (uniqueness for every `k > 0`
  and every `θ ∈ S²`), so `OMA.disproof` would exhibit two distinct admissible obstacles with the
  same far-field pattern for one `k` and `θ`.
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)` and `S²` its unit sphere. A *bounded domain with smooth
  boundary* is a nonempty, bounded, open, connected set `D = {φ < 0}` for a smooth (`C^∞`)
  `φ : ℝ³ → ℝ` whose derivative does not vanish on `{φ = 0}`; then `∂D = {φ = 0}` is a smooth
  closed surface, and every bounded domain with smooth boundary has such a defining function.
  "Domain" is read in its usual sense of an open connected set. The exterior `ℝ³ ∖ D̄` is required
  to be connected, as in the source.
* The total field is a classical solution: `u : ℝ³ → ℂ` is `C²` on the exterior `Ω = ℝ³ ∖ D̄`,
  continuous on `Ω̄`, satisfies `Δ u + k² u = 0` on `Ω` (Mathlib's Laplacian `Δ`), vanishes on
  `∂D`, and its scattered part `uˢ = u - e^{i k x·θ}` satisfies the Sommerfeld condition uniformly
  in `ω ∈ S²`. Classical scattering theory gives exactly one such `u` and one far-field pattern
  for every admissible `D`, so quantifying over all of them (as `main` does) is the source's
  claim and is not vacuous.
* The far-field amplitude `A` of `uˢ` is defined by the source's expansion with a remainder
  `O(r⁻²)` uniform in `ω ∈ S²`: `‖uˢ(rω) - r⁻¹ e^{ikr} A(ω)‖ ≤ C r⁻²` for large `r`.
-/

namespace OMA.S_single_far_field_sound_soft_obstacle

open scoped ContDiff RealInnerProductSpace
open InnerProductSpace Laplacian

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A bounded domain with smooth boundary and connected exterior: `D = {φ < 0}` for a smooth
`φ` whose derivative does not vanish where `φ = 0`. -/
def IsSmoothObstacle (D : Set E3) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ IsConnected (closure D)ᶜ ∧
    ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ D = {x | φ x < 0} ∧ ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0

/-- The incident plane wave `e^{i k x·θ}`. -/
noncomputable def planeWave (k : ℝ) (θ : E3) (x : E3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪θ, x⟫_ℝ : ℂ))

/-- The Sommerfeld radiation condition, uniformly in the direction:
`r (∂_r v(rξ) - i k v(rξ)) → 0` as `r → ∞`, uniformly in `ξ ∈ S²`. -/
def Sommerfeld (k : ℝ) (v : E3 → ℂ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ ξ ∈ Metric.sphere (0 : E3) 1,
    ‖(r : ℂ) * (deriv (fun t : ℝ => v (t • ξ)) r - Complex.I * (k : ℂ) * v (r • ξ))‖ ≤ ε

/-- `u` is the total field of the sound-soft obstacle `D` for the incident plane wave of
wavenumber `k` and direction `θ`. -/
def IsTotalField (k : ℝ) (θ : E3) (D : Set E3) (u : E3 → ℂ) : Prop :=
  ContDiffOn ℝ 2 u (closure D)ᶜ ∧ ContinuousOn u (closure (closure D)ᶜ) ∧
    (∀ x ∈ (closure D)ᶜ, Δ u x + (k : ℂ) ^ 2 * u x = 0) ∧
    (∀ x ∈ frontier D, u x = 0) ∧
    Sommerfeld k (fun x => u x - planeWave k θ x)

/-- `A` is the far-field pattern of `v`: `v(rξ) = r⁻¹ e^{ikr} A(ξ) + O(r⁻²)` uniformly in
`ξ ∈ S²`. -/
def IsFarField (k : ℝ) (v : E3 → ℂ) (A : E3 → ℂ) : Prop :=
  ∃ C R : ℝ, ∀ r ≥ R, 0 < r → ∀ ξ ∈ Metric.sphere (0 : E3) 1,
    ‖v (r • ξ) - Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * A ξ‖ ≤ C / r ^ 2

/-- **Single-measurement uniqueness (Schiffer's problem) for smooth sound-soft obstacles.** For
every `k > 0` and `θ ∈ S²`, two admissible obstacles with the same far-field pattern for the
incident plane wave of wavenumber `k` and direction `θ` coincide. -/
theorem main : ∀ (k : ℝ), 0 < k → ∀ θ ∈ Metric.sphere (0 : E3) 1,
    ∀ D₁ D₂ : Set E3, IsSmoothObstacle D₁ → IsSmoothObstacle D₂ →
    ∀ u₁ u₂ A₁ A₂ : E3 → ℂ, IsTotalField k θ D₁ u₁ → IsTotalField k θ D₂ u₂ →
      IsFarField k (fun x => u₁ x - planeWave k θ x) A₁ →
      IsFarField k (fun x => u₂ x - planeWave k θ x) A₂ →
      (∀ ξ ∈ Metric.sphere (0 : E3) 1, A₁ ξ = A₂ ξ) → D₁ = D₂ := by
  sorry

end OMA.S_single_far_field_sound_soft_obstacle
