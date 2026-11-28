module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions for `LittlestoneIntervals`

Verbatim copy of the definitions in `Challenge.lean`.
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

/-- Exact closed-form randomized Littlestone dimension of discrete intervals `I_m` (`m ≥ 1`),
confirming the Daga–Ramu conjecture (`arXiv:2611.28727`, Nov 2026) for all `m ≥ 1`:
for `N = m + 1 = 2^p + r` (`p = ⌊log_2 N⌋`, `0 ≤ r < 2^p`),
`Φ({m}) = p + r / 2^{p+1} - 2 * ∑_{q=1}^p 2^{-⌊N/2^{q-1}⌋} * (1 - (N mod 2^{q-1}) / 2^q)`. -/
def closedForm (m : ℕ) : ℚ :=
  let N := m + 1
  let p := Nat.log 2 N
  let r := N - 2 ^ p
  (p : ℚ) + (r : ℚ) / (2 : ℚ) ^ (p + 1) -
    2 * ∑ q ∈ Finset.Icc 1 p,
      ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q)

end LittlestoneIntervals
