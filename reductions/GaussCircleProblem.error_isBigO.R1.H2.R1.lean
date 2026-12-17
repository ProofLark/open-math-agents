import OMAReductions.R_GaussCircleProblem_error_isBigO_R1

-- Reduction GaussCircleProblem.error_isBigO.R1.H2.R1 of step GaussCircleProblem.error_isBigO.R1.H2
-- Credit: @ProofLark

namespace OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1

open GaussCircleProblem

/-- Count both strips in the first quadrant up to the diagonal, subtract
their common square once, then restore all four quadrants and the axes. -/
def H1 : Prop := ∀ r : ℝ, 1 ≤ r →
  let m := ⌊r / Real.sqrt 2⌋₊
  (N r : ℝ) = 1 + 4 * (⌊r⌋ : ℝ) +
    8 * (∑ j ∈ Finset.Icc 1 m, (⌊Real.sqrt (r^2 - (j : ℝ)^2)⌋ : ℝ)) - 4 * (m : ℝ)^2

/-- The smooth sum stops before the vertical tangent. The half-unit
correction is the endpoint term in the trapezoidal rule. -/
def H2 : Prop := ∃ R : ℝ, ∀ r ≥ R,
  let m := ⌊r / Real.sqrt 2⌋₊
  |1 + 4 * (⌊r⌋ : ℝ) +
    8 * (∑ j ∈ Finset.Icc 1 m, (Real.sqrt (r^2 - (j : ℝ)^2) - 1/2)) -
    4 * (m : ℝ)^2 - Real.pi * r^2| ≤ 20

/-- Cancellation in a single truncated sawtooth sum. At integer heights
the summand is minus one half, accounting for the closed boundary. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 ≤ C ∧ ∀ r ≥ R,
  |∑ j ∈ Finset.Icc 1 ⌊r / Real.sqrt 2⌋₊,
    (Int.fract (Real.sqrt (r^2 - (j : ℝ)^2)) - 1/2)| ≤ C * r ^ ((1 : ℝ)/2 + ε)

theorem main : H1 → H2 → H3 → OMA.R_GaussCircleProblem_error_isBigO_R1.H2 := by
  intro count smooth cancel k
  let δ : ℝ := (1 / ((k : ℝ) + 1)) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R, hR⟩ := smooth
  obtain ⟨C, S, hC, hS⟩ := cancel δ hδ
  refine ⟨max (max 1 R) (max S ((20 + 8*C) ^ δ⁻¹)), ?_⟩
  intro r hr
  obtain ⟨hleft, hright⟩ := max_le_iff.mp hr
  obtain ⟨hr1, hrR⟩ := max_le_iff.mp hleft
  obtain ⟨hrS, hrC⟩ := max_le_iff.mp hright
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let m := ⌊r / Real.sqrt 2⌋₊
  let y (j : ℕ) := Real.sqrt (r^2 - (j : ℝ)^2)
  let I := Finset.Icc 1 m
  let D := 1 + 4 * (⌊r⌋ : ℝ) + 8 * (∑ j ∈ I, (y j - 1/2)) -
    4 * (m : ℝ)^2 - Real.pi * r^2
  let F := ∑ j ∈ I, (Int.fract (y j) - 1/2)
  have split : (∑ j ∈ I, (⌊y j⌋ : ℝ)) = (∑ j ∈ I, (y j - 1/2)) - F := by
    unfold F
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold Int.fract
    ring
  have eq : E r = D - 8*F := by
    unfold E
    have exactCount : (N r : ℝ) = 1 + 4 * (⌊r⌋ : ℝ) +
        8 * (∑ j ∈ I, (⌊y j⌋ : ℝ)) - 4 * (m : ℝ)^2 := count r hr1
    rw [exactCount, split]
    unfold D
    ring
  have hd : |D| ≤ 20 := hR r hrR
  have hf : |F| ≤ C * r ^ ((1 : ℝ)/2 + δ) := hS r hrS
  have large : 20 + 8*C ≤ r ^ δ := by
    have h := Real.rpow_le_rpow (by positivity) hrC hδ.le
    rwa [Real.rpow_inv_rpow (by positivity) hδ.ne'] at h
  have hp : 1 ≤ r ^ ((1 : ℝ)/2 + δ) := Real.one_le_rpow hr1 (by positivity)
  rw [eq]
  calc
    |D - 8*F| ≤ |D| + |8*F| := abs_sub _ _
    _ ≤ 20 + 8 * (C * r ^ ((1 : ℝ)/2 + δ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      exact add_le_add hd (mul_le_mul_of_nonneg_left hf (by norm_num))
    _ ≤ (20 + 8*C) * r ^ ((1 : ℝ)/2 + δ) := by linarith
    _ ≤ r ^ δ * r ^ ((1 : ℝ)/2 + δ) :=
      mul_le_mul_of_nonneg_right large (by positivity)
    _ = r ^ ((1 : ℝ)/2 + 1 / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hr0]
      congr 1
      unfold δ
      ring

end OMA.R_GaussCircleProblem_error_isBigO_R1_H2_R1
