module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact Randomized Littlestone Dimension of Discrete Intervals (`arXiv:2611.28727`)

Exact minimax expected mistake bound (equivalently, randomized Littlestone dimension in the
sense of Filmus–Hanneke–Mehalel–Moran, COLT 2023, `arXiv:2302.13849`) for the discrete-interval
concept class `Int_m` on `{1, ..., m}` for all `m ≥ 1`, under both conventions (with and without
the empty interval), matching the closed-form formula studied by Daga–Ramu (`arXiv:2611.28727`,
Nov 2026, Conjecture 31).
-/

@[expose] public section

open scoped BigOperators Classical

namespace LittlestoneIntervals

/-- Split a finite concept class `C` (modeled as a `Finset` of indicator subsets `h ⊆ X`)
into concepts evaluating to `0` (`x ∉ h`) on point `x`. -/
def splitZero {X : Type*} [DecidableEq X] (C : Finset (Finset X)) (x : X) : Finset (Finset X) :=
  C.filter (fun h => x ∉ h)

/-- Split a finite concept class `C` into concepts evaluating to `1` (`x ∈ h`) on point `x`. -/
def splitOne {X : Type*} [DecidableEq X] (C : Finset (Finset X)) (x : X) : Finset (Finset X) :=
  C.filter (fun h => x ∈ h)

/-- One-step minimax randomized mistake operator
`f(u, v) = min_{p ∈ [0, 1]} max(p + u, (1 - p) + v) = max(u, v, (1 + u + v) / 2)`. -/
def bellmanF (u v : ℚ) : ℚ :=
  max (max u v) ((1 + u + v) / 2)

lemma card_splitZero_lt {X : Type*} [DecidableEq X] {C : Finset (Finset X)} {x : X}
    (h1 : (splitOne C x).Nonempty) : (splitZero C x).card < C.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  rcases h1 with ⟨h, hh⟩
  have hmem : h ∈ C ∧ x ∈ h := Finset.mem_filter.mp hh
  have hzero : h ∈ splitZero C x := by rw [heq]; exact hmem.1
  exact (Finset.mem_filter.mp hzero).2 hmem.2

lemma card_splitOne_lt {X : Type*} [DecidableEq X] {C : Finset (Finset X)} {x : X}
    (h0 : (splitZero C x).Nonempty) : (splitOne C x).card < C.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  rcases h0 with ⟨h, hh⟩
  have hmem : h ∈ C ∧ x ∉ h := Finset.mem_filter.mp hh
  have hone : h ∈ splitOne C x := by rw [heq]; exact hmem.1
  exact hmem.2 (Finset.mem_filter.mp hone).2

/-- Exact minimax expected mistake bound (equivalently, randomized Littlestone dimension
in the sense of Filmus–Hanneke–Mehalel–Moran, COLT 2023) of an arbitrary finite concept class
`C` on a finite domain `X`, defined directly by the finite game-tree recurrence. -/
noncomputable def minimaxVal {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Finset X)) : ℚ :=
  if C.card ≤ 1 then
    0
  else
    (Finset.univ : Finset X).fold max (0 : ℚ) (fun x =>
      if _h : (splitZero C x).Nonempty ∧ (splitOne C x).Nonempty then
        bellmanF (minimaxVal (splitZero C x)) (minimaxVal (splitOne C x))
      else
        0)
termination_by C.card
decreasing_by
  · exact card_splitZero_lt _h.2
  · exact card_splitOne_lt _h.1

/-- Contiguity predicate defining discrete intervals on `Fin m`. -/
def isInterval {m : ℕ} (h : Finset (Fin m)) : Prop :=
  ∀ a b c : Fin m, a ∈ h → c ∈ h → a ≤ b → b ≤ c → b ∈ h

/-- The concept class `I_m` of all discrete intervals on `Fin m`, including the empty interval. -/
noncomputable def intervalsWithEmpty (m : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Finset (Fin m))).filter isInterval

/-- The concept class `I_m^{ne}` of all nonempty discrete intervals on `Fin m`. -/
noncomputable def intervalsNonEmpty (m : ℕ) : Finset (Finset (Fin m)) :=
  (intervalsWithEmpty m).filter Finset.Nonempty

/-- The threshold concept class `T_{m+1}` on `Fin m` consisting of the `m + 1` initial-segment
concepts `{i : Fin m | i.val < k}` for `k = 0, 1, ..., m`. -/
def thresholds (m : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.range (m + 1)).image (fun k => (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k))

/-- Exact closed-form randomized Littlestone dimension of `n` thresholds (`n ≥ 1`):
for `n = 2^p + r` with `p = ⌊log_2 n⌋` and `0 ≤ r < 2^p`, `T(n) = p/2 + r/2^{p+1}`. -/
def thresholdVal (n : ℕ) : ℚ :=
  if n ≤ 1 then
    0
  else
    let p := Nat.log 2 n
    let r := n - 2 ^ p
    (p : ℚ) / 2 + (r : ℚ) / (2 : ℚ) ^ (p + 1)

/-- Exact closed-form randomized Littlestone dimension of discrete intervals `Int_m` (`m ≥ 1`),
matching the closed-form formula in Daga–Ramu (`arXiv:2611.28727`, Nov 2026, Conjecture 31):
for `N = m + 1 = 2^p + r` (`p = ⌊log_2 N⌋`, `0 ≤ r < 2^p`),
`Φ({m}) = p + r / 2^{p+1} - 2 * ∑_{q=1}^p 2^{-⌊N/2^{q-1}⌋} * (1 - (N mod 2^{q-1}) / 2^q)`. -/
def closedForm (m : ℕ) : ℚ :=
  let N := m + 1
  let p := Nat.log 2 N
  let r := N - 2 ^ p
  (p : ℚ) + (r : ℚ) / (2 : ℚ) ^ (p + 1) -
    2 * ∑ q ∈ Finset.Icc 1 p,
      ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q)

/-- Theorem 1 (Thresholds): Exact randomized Littlestone dimension of `m + 1` thresholds. -/
theorem minimaxVal_thresholds (m : ℕ) :
    minimaxVal (thresholds m) = thresholdVal (m + 1) := by
  sorry

/-- Theorem 2 (Daga–Ramu Conjecture, with empty interval): Exact randomized Littlestone
dimension of all discrete intervals `I_m` on `{1, ..., m}` for every `m ≥ 1`. -/
theorem minimaxVal_intervalsWithEmpty (m : ℕ) (hm : 1 ≤ m) :
    minimaxVal (intervalsWithEmpty m) = closedForm m := by
  sorry

/-- Theorem 3 (Daga–Ramu Conjecture, nonempty intervals): Exact randomized Littlestone
dimension of all nonempty discrete intervals `I_m^{ne}` on `{1, ..., m}` for every `m ≥ 1`. -/
theorem minimaxVal_intervalsNonEmpty (m : ℕ) (hm : 1 ≤ m) :
    minimaxVal (intervalsNonEmpty m) = closedForm m - (1 / 2 : ℚ) ^ m := by
  sorry

/-- Theorem 4 (Calibration at `m = 5`): Verifies exact values `63/32` (with empty interval,
strictly exceeding the midpoint split `61/32`) and `31/16` (nonempty intervals). -/
theorem intervals_calibration_five :
    minimaxVal (intervalsWithEmpty 5) = 63 / 32 ∧
    minimaxVal (intervalsNonEmpty 5) = 31 / 16 := by
  sorry

/-- Theorem 5 (Powers of Two): Along `m = 2^p - 1` (`p ≥ 1`), the closed form simplifies to
`p - 2 * ∑_{j=1}^p 2^{-2^j}`, with gap converging to `2 * ∑_{j=1}^∞ 2^{-2^j} ≈ 0.632843 < 0.64`. -/
theorem closedForm_pow2_sub_one (p : ℕ) (hp : 1 ≤ p) :
    closedForm (2 ^ p - 1) = (p : ℚ) - 2 * ∑ j ∈ Finset.Icc 1 p, (1 / 2 : ℚ) ^ (2 ^ j) := by
  sorry

end LittlestoneIntervals
