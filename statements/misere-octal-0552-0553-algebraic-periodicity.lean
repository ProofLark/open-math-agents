import Mathlib

/-!
# Algebraic periodicity of misère octal games 0.552 and 0.553

Source: https://arxiv.org/abs/2608.13273
(K. Liang, arXiv:2608.13273v2, Definition 3.4 and the table on p. 27.)
Credit: @ProofLark

The problem, as stated by the source. Consider the impartial octal games `0.552` and `0.553`
under misère play (the player with no legal move wins). In `0.552` one may remove `1` token
leaving `0` or `2` heaps, remove `2` tokens leaving `0` or `2` heaps, or remove `3` tokens
leaving `1` heap; `0.553` also allows removing `3` tokens leaving `0` heaps. Write a position as
a non-increasing tuple of positive heap sizes `u = (a₁, a₂, …, aₙ)`, with `a₂ = 0` when `n ≤ 1`,
and let `o⁻(u)` be its misère outcome. For both games Liang prints the tuple
`(p₁, t₁, p₂, t₂) = (16, 6, 1, 3)`, which asserts that for every position with `a₁ ≥ 22`:
1. if `a₂ < 4`, then `o⁻(u) = o⁻(a₁ - 6, a₂, …, aₙ)`;
2. if `a₂ ≥ 4`, then `o⁻(u) = o⁻(a₁ - 3, a₂ - 3, a₃, …, aₙ)`.
For each of `0.552` and `0.553`, does this reduction preserve the misère outcome of every position
with `a₁ ≥ 22`? Exhaustive search agrees on all eligible positions through 56 tokens
(rpinho/math-certificates, games/liang-2608-13273-misere).

Modelling choices:
* An octal game `0.d₁d₂d₃…` is given by its digits `d k` for `k ≥ 1`. Removing `k ≥ 1` tokens
  from a heap of size `h ≥ k` may leave no heap (`h = k`, bit `1` of `d k`), one heap of size
  `h - k ≥ 1` (bit `2`), or two heaps `b, c ≥ 1` with `b + c = h - k` (bit `4`). This is the
  standard convention and the one used by the certificate solver `direct.cpp` in the packet
  cited above. Neither game has a nonzero digit `d₀`, so heaps are never split without removal.
* A position is a `Multiset ℕ` of heap sizes; the statement quantifies over positions whose
  heaps are all positive, and moves never create a heap of size `0`.
* The misère outcome is the inductive predicate `MisereOutcome d u b`, with `b = true` for an
  N-position (the next player wins) and `b = false` for a P-position. A position with no move is
  an N-position (the player to move cannot move and wins); otherwise it is N if some move leads
  to a P-position, and P if every move leads to an N-position. Every move removes a token, so the
  game is finite and every position has exactly one of the two outcomes; equality of outcomes is
  therefore stated as `MisereOutcome d u true ↔ MisereOutcome d v true`.
* `a₁` is the largest heap `u.sup` and `a₂` the largest heap of `u.erase a₁`, which is `0` when
  `u` has at most one heap, as the source prescribes. The order of the remaining heaps does not
  matter for a multiset.
* The source asks a yes/no question for each game; the published claim is yes for both. `main`
  states the claim for both games together, so `OMA.disproof` would refute it for at least one.
-/

namespace OMA.S_misere_octal_0552_0553_algebraic_periodicity

/-- A single heap of size `h` may be replaced by the heaps `s` in the octal game with digits `d`:
remove `k ≥ 1` tokens and leave no heap, one heap or two heaps, as bits `1`, `2`, `4` of `d k`
allow. -/
def HeapOption (d : ℕ → ℕ) (h : ℕ) (s : Multiset ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ h ∧
    ((h = k ∧ (d k).testBit 0 = true ∧ s = 0) ∨
     (k < h ∧ (d k).testBit 1 = true ∧ s = {h - k}) ∨
     (∃ b c, 1 ≤ b ∧ 1 ≤ c ∧ b + c = h - k ∧ (d k).testBit 2 = true ∧ s = {b, c}))

/-- A move from position `u` to position `v`: one heap of `u` is replaced by an option of it. -/
def Move (d : ℕ → ℕ) (u v : Multiset ℕ) : Prop :=
  ∃ h ∈ u, ∃ s, HeapOption d h s ∧ v = u.erase h + s

/-- The misère outcome: `MisereOutcome d u true` says `u` is an N-position, and
`MisereOutcome d u false` that it is a P-position, in misère play (no legal move: the player to
move wins). -/
inductive MisereOutcome (d : ℕ → ℕ) : Multiset ℕ → Bool → Prop
  | terminal (u : Multiset ℕ) : (∀ v, ¬ Move d u v) → MisereOutcome d u true
  | toP (u v : Multiset ℕ) : Move d u v → MisereOutcome d v false → MisereOutcome d u true
  | allN (u : Multiset ℕ) : (∃ v, Move d u v) →
      (∀ v, Move d u v → MisereOutcome d v true) → MisereOutcome d u false

/-- The digits of `0.552`: `d₁ = 5`, `d₂ = 5`, `d₃ = 2`. -/
def d552 : ℕ → ℕ
  | 1 => 5
  | 2 => 5
  | 3 => 2
  | _ => 0

/-- The digits of `0.553`: `d₁ = 5`, `d₂ = 5`, `d₃ = 3`. -/
def d553 : ℕ → ℕ
  | 1 => 5
  | 2 => 5
  | 3 => 3
  | _ => 0

/-- The largest heap `a₁` of a position (`0` for the empty position). -/
def firstHeap (u : Multiset ℕ) : ℕ := u.sup

/-- The second largest heap `a₂` of a position (`0` if it has at most one heap). -/
def secondHeap (u : Multiset ℕ) : ℕ := (u.erase (firstHeap u)).sup

/-- Liang's prescribed reduction for the tuple `(p₁, t₁, p₂, t₂) = (16, 6, 1, 3)`: if `a₂ < 4`,
subtract `6` from the largest heap; otherwise subtract `3` from each of the two largest heaps. -/
def reduce (u : Multiset ℕ) : Multiset ℕ :=
  if secondHeap u < 4 then
    (u.erase (firstHeap u)) + {firstHeap u - 6}
  else
    ((u.erase (firstHeap u)).erase (secondHeap u)) + {firstHeap u - 3, secondHeap u - 3}

/-- The reduction rule preserves the misère outcome of every position with `a₁ ≥ 22`. -/
def ReductionPreservesOutcome (d : ℕ → ℕ) : Prop :=
  ∀ u : Multiset ℕ, (∀ a ∈ u, 0 < a) → 22 ≤ firstHeap u →
    (MisereOutcome d u true ↔ MisereOutcome d (reduce u) true)

/-- Liang's printed tuple `(16, 6, 1, 3)` is correct for both `0.552` and `0.553`. -/
theorem main : ReductionPreservesOutcome d552 ∧ ReductionPreservesOutcome d553 := by
  sorry

end OMA.S_misere_octal_0552_0553_algebraic_periodicity
