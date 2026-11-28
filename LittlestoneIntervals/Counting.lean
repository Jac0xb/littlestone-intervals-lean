module

public import LittlestoneIntervals.Game
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Dyadic `pow2`-Split, Exact Counting Formula (Lemma 3), and Closed Form `Φ(S)`

Proves:
- `pow2Split a = (L*, R*)` satisfying `L* + R* = a - 1` and `T(L*+1) + T(R*+1) = 2 T(a+1) - 1`.
- Exact single-step `C_count` recursion: `C_count a K = (if K ≤ a then 1 else 0) + C_count L* K + C_count R* K`.
- Discrete layer-cake functional `phiMultiset S` and its 4-line max-block recursion
  `phiMultiset (a ::ₘ U) = T(a + 1) + (1/2) * phiMultiset (L* ::ₘ R* ::ₘ U)`.
- Exact level-`q` step formula, `phiMultiset {m} = closedForm m`, and Theorem 5 (`closedForm_pow2_sub_one`).
-/

@[expose] public section

open scoped BigOperators Classical

namespace LittlestoneIntervals

section CountingDefs

/-- Dyadic `pow2`-split `(L*(a), R*(a))` for `a ≥ 1` (`L* + R* = a - 1`), maximizing
`T(L+1) + T(R+1) = 2 T(a+1) - 1` with the largest feasible left sub-block. -/
def pow2Split (a : ℕ) : ℕ × ℕ :=
  if a ≤ 1 then
    (0, 0)
  else
    let N := a + 1
    let p := Nat.log 2 a
    if N ≤ 3 * 2 ^ (p - 1) then
      (N - 2 ^ (p - 1) - 1, 2 ^ (p - 1) - 1)
    else
      (2 ^ p - 1, N - 2 ^ p - 1)

/-- Exact closed-form block-tree tail count `C_a(K) = #{b ∈ M(a) : b ≥ K}` for `K ≥ 1`:
for `2^{q-1} ≤ K < 2^q` (so `Nat.log 2 K = q - 1`), `C_a(K) = max(0, ⌊(a - K)/2^{q-1}⌋ + 1)`. -/
def C_count (a K : ℕ) : ℕ :=
  if a < K then 0 else (a - K) / 2 ^ (Nat.log 2 K) + 1

/-- Additive block count `C_S(K) = ∑_{a ∈ S} C_a(K)`. -/
def C_sum (S : Multiset ℕ) (K : ℕ) : ℕ :=
  (S.map (fun a => C_count a K)).sum

/-- Truncated discrete layer-cake functional on `1..B`:
`Φ_B(S) = 2 * ∑_{K=1}^B 2^{-(⌊log_2 K⌋ + 1)} * (1 - 2^{-C_S(K)})`. -/
def phiBound (B : ℕ) (S : Multiset ℕ) : ℚ :=
  2 * ∑ K ∈ Finset.Icc 1 B, dyadicStep K * (1 - (1 / 2 : ℚ) ^ (C_sum S K))

/-- The exact dyadic multiset potential `Φ(S)` (independent of truncation bound `B ≥ max S`). -/
def phiMultiset (S : Multiset ℕ) : ℚ :=
  phiBound S.sum S

end CountingDefs

section Pow2SplitProps

lemma pow2Split_sum {a : ℕ} (ha : 1 ≤ a) :
    (pow2Split a).1 + (pow2Split a).2 = a - 1 := by
  let _ := ha
  unfold pow2Split
  by_cases h1 : a ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    set p := Nat.log 2 a
    have hp : 1 ≤ p := Nat.le_log_of_pow_le (by omega) (by omega)
    have hlo : 2 ^ p ≤ a := Nat.pow_log_le_self 2 (by omega)
    have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by omega)
    split_ifs <;> dsimp only <;> omega

lemma pow2Split_threshold_eq {a : ℕ} (ha : 1 ≤ a) :
    thresholdVal ((pow2Split a).1 + 1) + thresholdVal ((pow2Split a).2 + 1) =
      2 * thresholdVal (a + 1) - 1 := by
  by_cases ha1 : a = 1
  · subst ha1
    have h1 : pow2Split 1 = (0, 0) := by simp [pow2Split]
    rw [h1]
    have h2 : thresholdVal 2 = 1 / 2 := by
      rw [thresholdVal_of_two_le le_rfl]
      have : Nat.log 2 2 = 1 := by decide
      simp [this]
    simp [thresholdVal_one, h2]
  · unfold pow2Split
    simp only [show ¬ a ≤ 1 by omega, ↓reduceIte]
    set p := Nat.log 2 a
    have hp : 1 ≤ p := Nat.le_log_of_pow_le (by omega) (by omega)
    have hlo : 2 ^ p ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hhi : a < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have h2p1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by omega)
    split_ifs with hmid
    · dsimp only
      have hx : a + 1 - 2 ^ (p - 1) - 1 + 1 = a + 1 - 2 ^ (p - 1) := by omega
      have hy : 2 ^ (p - 1) - 1 + 1 = 2 ^ (p - 1) := by omega
      rw [hx, hy]
      have heq := thresholdVal_add_eq_of_dyadic (p := p) hp
        (x := a + 1 - 2 ^ (p - 1)) (y := 2 ^ (p - 1)) (by omega) (by omega) le_rfl (by omega)
      have hsum : a + 1 - 2 ^ (p - 1) + 2 ^ (p - 1) = a + 1 := by omega
      rwa [hsum] at heq
    · dsimp only
      have hx : 2 ^ p - 1 + 1 = 2 ^ p := by omega
      have hy : a + 1 - 2 ^ p - 1 + 1 = a + 1 - 2 ^ p := by omega
      rw [hx, hy]
      have heq := thresholdVal_add_eq_of_dyadic (p := p) hp
        (x := 2 ^ p) (y := a + 1 - 2 ^ p) (by omega) le_rfl (by omega) (by omega)
      have hsum : 2 ^ p + (a + 1 - 2 ^ p) = a + 1 := by omega
      rwa [hsum] at heq

/-- Helper floor identity (Eq. (12)): for `2^{q-1} ≤ K < 2^q` (`s = q - 1 = Nat.log 2 K`)
and `t ≥ s + 1`, `C_count (2^t - 1) K = 2^{t - s} - 1`. -/
private lemma C_count_pow2_sub_one {t K : ℕ} (hK : 1 ≤ K) (ht : Nat.log 2 K + 1 ≤ t) :
    C_count (2 ^ t - 1) K = 2 ^ (t - Nat.log 2 K) - 1 := by
  set s := Nat.log 2 K
  have hKlo : 2 ^ s ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hKhi : K < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega) K
  have h2t : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  unfold C_count
  simp only [show ¬ 2 ^ t - 1 < K by omega, ↓reduceIte]
  have hpow : 2 ^ t = 2 ^ (t - s) * 2 ^ s := by
    rw [← pow_add, show (t - s) + s = t by omega]
  have hpos : 0 < 2 ^ s := by positivity
  have h2ts : 2 ≤ 2 ^ (t - s) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t - s) := Nat.pow_le_pow_right (by omega) (by omega)
  -- `(2^t - 1 - K) / 2^s = 2^(t-s) - 2` because `(2^(t-s) - 2) * 2^s ≤ 2^t - 1 - K < (2^(t-s) - 1) * 2^s`!
  have hdiv : (2 ^ t - 1 - K) / 2 ^ s = 2 ^ (t - s) - 2 := by
    have hmul1 : (2 ^ (t - s) - 2) * 2 ^ s ≤ 2 ^ t - 1 - K := by
      have h1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      have h2 : (2 ^ (t - s) - 2) * 2 ^ s = 2 ^ t - 2 * 2 ^ s := by
        rw [Nat.sub_mul, ← hpow]
      omega
    have hmul2 : 2 ^ t - 1 - K < (2 ^ (t - s) - 1) * 2 ^ s := by
      have h2 : (2 ^ (t - s) - 1) * 2 ^ s = 2 ^ t - 1 * 2 ^ s := by
        rw [Nat.sub_mul, ← hpow]
      omega
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by
        have hsucc : (2 ^ (t - s) - 2).succ = 2 ^ (t - s) - 1 := by omega
        rw [hsucc]
        exact hmul2)))
      ((Nat.le_div_iff_mul_le hpos).mpr hmul1)
  have hs_def : Nat.log 2 K = s := rfl
  rw [hs_def, hdiv]
  omega

/-- **Exact Single-Step `C_count` Identity (Lemma 3(1)):**
For every `a ≥ 1` and `K ≥ 1`, `C_count a K = (if K ≤ a then 1 else 0) + C_count L*(a) K + C_count R*(a) K`. -/
lemma C_count_pow2Split {a K : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) :
    C_count a K = (if K ≤ a then 1 else 0) + C_count (pow2Split a).1 K + C_count (pow2Split a).2 K := by
  by_cases hKa : a < K
  · have hsum := pow2Split_sum ha
    have hL : (pow2Split a).1 < K := by omega
    have hR : (pow2Split a).2 < K := by omega
    simp [C_count, hKa, hL, hR, Nat.not_le.mpr hKa]
  · have hKa' : K ≤ a := Nat.le_of_not_lt hKa
    simp only [hKa', ↓reduceIte]
    by_cases ha1 : a = 1
    · subst ha1
      have hK1 : K = 1 := by omega
      subst hK1
      simp [pow2Split, C_count]
    · unfold pow2Split
      simp only [show ¬ a ≤ 1 by omega, ↓reduceIte]
      set p := Nat.log 2 a
      set s := Nat.log 2 K
      have hs_def : Nat.log 2 K = s := rfl
      have hp : 1 ≤ p := Nat.le_log_of_pow_le (by omega) (by omega)
      have halo : 2 ^ p ≤ a := Nat.pow_log_le_self 2 (by omega)
      have hahi : a < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) a
      have hKlo : 2 ^ s ≤ K := Nat.pow_log_le_self 2 (by omega)
      have hKhi : K < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega) K
      have hsp : s ≤ p := Nat.log_mono_right hKa'
      have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have h2p1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
      have hpos_s : 0 < 2 ^ s := by positivity
      split_ifs with hmid
      · -- Case 1: `2^p ≤ a < 3 * 2^(p-1)`, `L = a - 2^(p-1)`, `R = 2^(p-1) - 1`
        dsimp only
        have hL_eq : a + 1 - 2 ^ (p - 1) - 1 = a - 2 ^ (p - 1) := by omega
        rw [hL_eq]
        by_cases hsp_eq : s = p
        · -- Subcase 1a: `s = p` (`2^p ≤ K ≤ a < 3*2^(p-1)`)
          have hKlo_p : 2 ^ p ≤ K := hsp_eq ▸ hKlo
          have hLlt : a - 2 ^ (p - 1) < K := by omega
          have hRlt : 2 ^ (p - 1) - 1 < K := by omega
          unfold C_count
          simp only [hs_def, hKa, hLlt, hRlt, ↓reduceIte]
          have hdiv0 : (a - K) / 2 ^ s = 0 := Nat.div_eq_of_lt (by rw [hsp_eq]; omega)
          rw [hdiv0]
        · by_cases hsp1 : s = p - 1
          · -- Subcase 1b: `s = p - 1` (`2^(p-1) ≤ K < 2^p`)
            have hKlo_pm1 : 2 ^ (p - 1) ≤ K := hsp1 ▸ hKlo
            have hRlt : 2 ^ (p - 1) - 1 < K := by omega
            unfold C_count
            simp only [hs_def, hKa, hRlt, ↓reduceIte, add_zero]
            by_cases hLK : a - 2 ^ (p - 1) < K
            · simp only [hLK, ↓reduceIte]
              have hdiv0 : (a - K) / 2 ^ s = 0 := Nat.div_eq_of_lt (by rw [hsp1]; omega)
              rw [hdiv0]
            · simp only [hLK, ↓reduceIte]
              have hsub : a - K = (a - 2 ^ (p - 1) - K) + 2 ^ s := by rw [hsp1]; omega
              rw [hsub, Nat.add_div_right _ hpos_s]
              omega
          · -- Subcase 1c: `s + 1 ≤ p - 1`
            have hs_le : s + 1 ≤ p - 1 := by omega
            have hR_val := C_count_pow2_sub_one hK hs_le
            rw [hs_def] at hR_val
            rw [hR_val]
            have h2pm1_gt : 2 ^ (s + 1) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hs_le
            have hLge : ¬ a - 2 ^ (p - 1) < K := by omega
            unfold C_count
            simp only [hs_def, hKa, hLge, ↓reduceIte]
            have hpow : 2 ^ (p - 1) = 2 ^ (p - 1 - s) * 2 ^ s := by
              rw [← pow_add, show p - 1 - s + s = p - 1 by omega]
            have hsub : a - K = (a - 2 ^ (p - 1) - K) + 2 ^ (p - 1 - s) * 2 ^ s := by omega
            rw [hsub, Nat.add_mul_div_right _ _ hpos_s]
            have hpos_diff : 1 ≤ 2 ^ (p - 1 - s) := Nat.one_le_pow _ 2 (by omega)
            omega
      · -- Case 2: `3 * 2^(p-1) ≤ a < 2^(p+1)`, `L = 2^p - 1`, `R = a - 2^p`
        dsimp only
        have hR_eq : a + 1 - 2 ^ p - 1 = a - 2 ^ p := by omega
        rw [hR_eq]
        by_cases hsp_eq : s = p
        · -- Subcase 2a: `s = p` (`2^p ≤ K ≤ a < 2^(p+1)`)
          have hKlo_p : 2 ^ p ≤ K := hsp_eq ▸ hKlo
          have hLlt : 2 ^ p - 1 < K := by omega
          have hRlt : a - 2 ^ p < K := by omega
          unfold C_count
          simp only [hs_def, hKa, hLlt, hRlt, ↓reduceIte]
          have hdiv0 : (a - K) / 2 ^ s = 0 := Nat.div_eq_of_lt (by rw [hsp_eq]; omega)
          rw [hdiv0]
        · -- Subcase 2b: `s + 1 ≤ p`
          have hs_le : s + 1 ≤ p := by omega
          have hL_val := C_count_pow2_sub_one hK hs_le
          rw [hs_def] at hL_val
          rw [hL_val]
          by_cases hRK : a - 2 ^ p < K
          · -- Can only happen when `s = p - 1`
            have hs_eq : s = p - 1 := by
              by_contra hne
              have : 2 ^ (s + 1) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            unfold C_count
            simp only [hs_def, hKa, hRK, ↓reduceIte]
            have hpow1 : 2 ^ (p - s) = 2 := by
              rw [show p - s = 1 by omega]; norm_num
            rw [hpow1]
            have hdiv1 : (a - K) / 2 ^ s = 1 := by
              have hKhi_p : K < 2 ^ p := by rw [show p = s + 1 by omega]; exact hKhi
              have hKlo_pm1 : 2 ^ (p - 1) ≤ K := hs_eq ▸ hKlo
              have hlo1 : 1 * 2 ^ s ≤ a - K := by rw [one_mul, hs_eq]; omega
              have hhi1 : a - K < (1 : ℕ).succ * 2 ^ s := by
                rw [show (1 : ℕ).succ = 2 by rfl, hs_eq]; omega
              exact le_antisymm
                (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos_s).mpr hhi1))
                ((Nat.le_div_iff_mul_le hpos_s).mpr hlo1)
            rw [hdiv1]
          · unfold C_count
            simp only [hs_def, hKa, hRK, ↓reduceIte]
            have hpow : 2 ^ p = 2 ^ (p - s) * 2 ^ s := by
              rw [← pow_add, show p - s + s = p by omega]
            have hsub : a - K = (a - 2 ^ p - K) + 2 ^ (p - s) * 2 ^ s := by omega
            rw [hsub, Nat.add_mul_div_right _ _ hpos_s]
            have hpos_diff : 1 ≤ 2 ^ (p - s) := Nat.one_le_pow _ 2 (by omega)
            omega

end Pow2SplitProps

section PhiProps

lemma C_count_zero (K : ℕ) (hK : 1 ≤ K) : C_count 0 K = 0 := by
  unfold C_count; simp only [show 0 < K by omega, ↓reduceIte]

lemma C_sum_zero (K : ℕ) : C_sum 0 K = 0 := by simp [C_sum]

lemma C_sum_cons (a : ℕ) (U : Multiset ℕ) (K : ℕ) :
    C_sum (a ::ₘ U) K = C_count a K + C_sum U K := by
  simp [C_sum]

lemma C_sum_add (S T : Multiset ℕ) (K : ℕ) :
    C_sum (S + T) K = C_sum S K + C_sum T K := by
  simp [C_sum]

lemma C_sum_eq_zero_of_gt {S : Multiset ℕ} {K : ℕ} (hK : ∀ a ∈ S, a < K) :
    C_sum S K = 0 := by
  unfold C_sum
  have hmap : S.map (fun a => C_count a K) = S.map (fun _ => 0) := by
    apply Multiset.map_congr rfl
    intro a ha
    unfold C_count
    simp only [hK a ha, ↓reduceIte]
  rw [hmap]
  simp

lemma phiBound_eq_of_ge {S : Multiset ℕ} {B₁ B₂ : ℕ}
    (h1 : ∀ a ∈ S, a ≤ B₁) (h2 : B₁ ≤ B₂) :
    phiBound B₁ S = phiBound B₂ S := by
  unfold phiBound
  congr 1
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right h2)
  intro K hKmem hKnot
  simp only [Finset.mem_Icc] at hKmem hKnot
  have hgt : ∀ a ∈ S, a < K := fun a ha => by have := h1 a ha; omega
  rw [C_sum_eq_zero_of_gt hgt]
  simp

lemma phiMultiset_eq_phiBound {S : Multiset ℕ} {B : ℕ} (hB : ∀ a ∈ S, a ≤ B) :
    phiMultiset S = phiBound B S := by
  unfold phiMultiset
  have hle_sum : ∀ a ∈ S, a ≤ S.sum := fun a ha => Multiset.le_sum_of_mem ha
  by_cases h : B ≤ S.sum
  · exact (phiBound_eq_of_ge hB h).symm
  · exact phiBound_eq_of_ge hle_sum (by omega)

lemma phiMultiset_zero : phiMultiset 0 = 0 := by
  simp [phiMultiset, phiBound]

lemma phiMultiset_cons_zero (S : Multiset ℕ) : phiMultiset (0 ::ₘ S) = phiMultiset S := by
  rw [phiMultiset_eq_phiBound (B := S.sum) (by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | haS
    · omega
    · exact Multiset.le_sum_of_mem haS)]
  unfold phiMultiset phiBound
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  rw [C_sum_cons, C_count_zero K (Finset.mem_Icc.mp hK).1, zero_add]

lemma phiMultiset_nonneg (S : Multiset ℕ) : 0 ≤ phiMultiset S := by
  unfold phiMultiset phiBound
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro K _
  apply mul_nonneg (le_of_lt (dyadicStep_pos K))
  have hpow : (1 / 2 : ℚ) ^ C_sum S K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- **Max-Block Lower-Bound Recursion (4 lines!):**
Whenever `a ≥ 1` is at least every element of `U`, splitting `a` via `pow2Split a = (L*, R*)` gives
`Φ(a ::ₘ U) = T(a + 1) + (1/2) * Φ(L* ::ₘ R* ::ₘ U)`. -/
lemma phiMultiset_max_pow2Split {a : ℕ} {U : Multiset ℕ} (ha : 1 ≤ a) (hmax : ∀ b ∈ U, b ≤ a) :
    phiMultiset (a ::ₘ U) =
      thresholdVal (a + 1) + (1 / 2 : ℚ) * phiMultiset ((pow2Split a).1 ::ₘ (pow2Split a).2 ::ₘ U) := by
  set L := (pow2Split a).1
  set R := (pow2Split a).2
  have hLR := pow2Split_sum ha
  have hB1 : ∀ b ∈ a ::ₘ U, b ≤ a := by
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hbU
    · exact le_rfl
    · exact hmax b hbU
  have hB2 : ∀ b ∈ L ::ₘ R ::ₘ U, b ≤ a := by
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hb1
    · omega
    · rcases Multiset.mem_cons.mp hb1 with rfl | hbU
      · omega
      · exact hmax b hbU
  rw [phiMultiset_eq_phiBound hB1, phiMultiset_eq_phiBound hB2, thresholdVal_eq_sum]
  unfold phiBound
  rw [Finset.mul_sum]
  -- Pull `1/2 * (2 * ∑ ...)` = `∑ ...`
  have hrhs : ∀ K ∈ Finset.Icc 1 a,
      2 * (dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K)) =
      dyadicStep K + (1 / 2 : ℚ) * (2 * (dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K))) := by
    intro K hK
    have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hK).1
    have hKa : K ≤ a := (Finset.mem_Icc.mp hK).2
    have hC : C_sum (a ::ₘ U) K = 1 + C_sum (L ::ₘ R ::ₘ U) K := by
      simp only [C_sum_cons]
      have hsp := C_count_pow2Split ha hK1
      simp only [hKa, ↓reduceIte] at hsp
      dsimp only [L, R]
      omega
    rw [hC, pow_add, pow_one]
    ring
  calc ∑ K ∈ Finset.Icc 1 a, 2 * (dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K))
      = ∑ K ∈ Finset.Icc 1 a,
          (dyadicStep K + (1 / 2 : ℚ) * (2 * (dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K)))) :=
        Finset.sum_congr rfl hrhs
    _ = (∑ K ∈ Finset.Icc 1 a, dyadicStep K) +
        (1 / 2 : ℚ) * (2 * ∑ K ∈ Finset.Icc 1 a, dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end PhiProps

section ClosedFormAndPow2

/-- Exact level-`q` value of `C_count a (2^(q-1) + t)` for `0 ≤ t < 2^(q-1)`. -/
lemma C_count_level {a q t : ℕ} (hq : 1 ≤ q) (ht : t < 2 ^ (q - 1)) :
    let N := a + 1
    let B := 2 ^ (q - 1)
    C_count a (B + t) =
      if t < N % B then N / B else N / B - 1 := by
  intro N B
  let _ := hq
  have hBpos : 0 < B := by positivity
  have hlog : Nat.log 2 (B + t) = q - 1 := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by omega)
      have : 2 ^ (q - 1).succ = 2 * B := by rw [pow_succ']
      omega
    · exact Nat.le_log_of_pow_le (by omega) (by omega)
  set Q := N / B
  set R := N % B
  have hdivmod : N = B * Q + R := (Nat.div_add_mod N B).symm
  have hmodlt : R < B := Nat.mod_lt N hBpos
  have hB_def : 2 ^ (q - 1) = B := rfl
  unfold C_count
  rw [hlog, hB_def]
  by_cases hlt : t < R
  · simp only [hlt, ↓reduceIte]
    by_cases ha : a < B + t
    · simp only [ha, ↓reduceIte]
      have hzero : Q = 0 := by
        by_contra hne
        have h1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hne
        have h2 : B ≤ B * Q := by simpa using Nat.mul_le_mul_left B h1
        omega
      exact hzero.symm
    · simp only [ha, ↓reduceIte]
      have hposQ : 1 ≤ Q := by
        by_contra h0
        have hzero : Q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        have hNR : N = R := by rw [hdivmod, hzero, mul_zero, zero_add]
        omega
      have hsub : a - (B + t) = (R - 1 - t) + (Q - 1) * B := by
        have h1 : B * Q = (Q - 1) * B + B := by
          rw [Nat.sub_mul, one_mul, mul_comm]
          have : B ≤ Q * B := Nat.le_mul_of_pos_left B hposQ
          omega
        omega
      rw [hsub, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt (by omega), zero_add]
      exact Nat.sub_add_cancel hposQ
  · simp only [hlt, ↓reduceIte]
    by_cases ha : a < B + t
    · simp only [ha, ↓reduceIte]
      have hle1 : Q ≤ 1 := by
        by_contra h2
        have hge2 : 2 ≤ Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)
        have : B + B ≤ B * Q := by simpa [Nat.mul_two] using Nat.mul_le_mul_left B hge2
        omega
      exact (Nat.sub_eq_zero_of_le hle1).symm
    · simp only [ha, ↓reduceIte]
      have hge2 : 2 ≤ Q := by
        by_contra h1
        have hle1 : Q ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h1)
        have : B * Q ≤ B := by simpa using Nat.mul_le_mul_left B hle1
        omega
      have hsub : a - (B + t) = (B + R - 1 - t) + (Q - 2) * B := by
        have h1 : B * Q = (Q - 2) * B + 2 * B := by
          rw [Nat.sub_mul, mul_comm]
          have : 2 * B ≤ Q * B := Nat.mul_le_mul_right B hge2
          omega
        omega
      rw [hsub, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt (by omega), zero_add]
      have h1 : 1 ≤ Q - 1 := Nat.le_sub_of_add_le hge2
      rw [show (2 : ℕ) = 1 + 1 by rfl, ← Nat.sub_sub, Nat.sub_add_cancel h1]

/-- Exact level-`q` sum of `2^{-C_a(K)}` over `K ∈ [2^{q-1}, 2^q - 1]`. -/
lemma sum_level_pow_C_count {a q : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ (a + 1) / 2 ^ (q - 1)) :
    ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q),
        dyadicStep K * (1 / 2 : ℚ) ^ (C_count a K) =
      (1 / 2 : ℚ) ^ ((a + 1) / 2 ^ (q - 1)) *
        (1 - (((a + 1) % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q) := by
  set B := 2 ^ (q - 1)
  set N := a + 1
  set mq := N / B
  set sq := N % B
  have hBpos : 0 < B := by positivity
  have h2q : 2 ^ q = B + B := by
    have hq1 : q = (q - 1) + 1 := by omega
    have h2 : 2 ^ q = 2 * B := by conv_lhs => rw [hq1, pow_succ']
    omega
  have hsq : sq < B := Nat.mod_lt N hBpos
  -- Reindex `K = B + t` for `t ∈ Finset.range B`
  have hbij : ∑ K ∈ Finset.Ico B (2 ^ q), dyadicStep K * (1 / 2 : ℚ) ^ (C_count a K) =
      ∑ t ∈ Finset.range B, (1 / 2 : ℚ) ^ q * (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1) := by
    rw [h2q]
    refine Finset.sum_bij (fun K _ => K - B) ?_ ?_ ?_ ?_
    · intro K hK; simp only [Finset.mem_Ico, Finset.mem_range] at hK ⊢; omega
    · intro K₁ h₁ K₂ h₂ heq
      simp only [Finset.mem_Ico] at h₁ h₂; omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨B + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro K hK
      simp only [Finset.mem_Ico] at hK
      have hlog : Nat.log 2 K = q - 1 := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (q - 1).succ = q by omega, h2q]; omega))
        · exact Nat.le_log_of_pow_le (by omega) hK.1
      have hstep : dyadicStep K = (1 / 2 : ℚ) ^ q := by
        unfold dyadicStep; rw [hlog, show q - 1 + 1 = q by omega]
      have hKeq : K = B + (K - B) := by omega
      have hC := C_count_level (a := a) hq (t := K - B) (by omega)
      dsimp only at hC
      rw [← hKeq] at hC
      rw [hstep, hC]
  rw [hbij, ← Finset.mul_sum]
  -- Split `Finset.range B` into `t < sq` (card `sq`) and `sq ≤ t < B` (card `B - sq`)
  have hsplit : ∑ t ∈ Finset.range B, (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1) =
      (sq : ℚ) * (1 / 2 : ℚ) ^ mq + ((B - sq : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (mq - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range B) (fun t => t < sq)]
    have h1 : (Finset.range B).filter (fun t => t < sq) = Finset.range sq := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : (Finset.range B).filter (fun t => ¬ t < sq) = Finset.Ico sq B := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hs1 : ∑ t ∈ (Finset.range B).filter (fun t => t < sq),
        (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1) = (sq : ℚ) * (1 / 2 : ℚ) ^ mq := by
      calc ∑ t ∈ (Finset.range B).filter (fun t => t < sq),
              (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1)
          = ∑ _t ∈ (Finset.range B).filter (fun t => t < sq), (1 / 2 : ℚ) ^ mq :=
            Finset.sum_congr rfl (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte])
        _ = (sq : ℚ) * (1 / 2 : ℚ) ^ mq := by
            rw [Finset.sum_const, h1, Finset.card_range, nsmul_eq_mul]
    have hs2 : ∑ t ∈ (Finset.range B).filter (fun t => ¬ t < sq),
        (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1) = ((B - sq : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (mq - 1) := by
      calc ∑ t ∈ (Finset.range B).filter (fun t => ¬ t < sq),
              (1 / 2 : ℚ) ^ (if t < sq then mq else mq - 1)
          = ∑ _t ∈ (Finset.range B).filter (fun t => ¬ t < sq), (1 / 2 : ℚ) ^ (mq - 1) :=
            Finset.sum_congr rfl (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte])
        _ = ((B - sq : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (mq - 1) := by
            rw [Finset.sum_const, h2, Nat.card_Ico, nsmul_eq_mul]
    rw [hs1, hs2]
  rw [hsplit]
  have hcastB : ((B - sq : ℕ) : ℚ) = (B : ℚ) - (sq : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hsq)]
  have hpow_mq : (1 / 2 : ℚ) ^ (mq - 1) = 2 * (1 / 2 : ℚ) ^ mq := by
    have : mq = (mq - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hBcast : (B : ℚ) = (2 : ℚ) ^ (q - 1) := by push_cast [B]; rfl
  have h2q_rat : (2 : ℚ) ^ q = 2 * (2 : ℚ) ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  rw [hcastB, hpow_mq, hBcast, one_div_pow, h2q_rat]
  have hne : (2 : ℚ) ^ (q - 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma 3(3):** For every `m ≥ 1`, `phiMultiset {m} = closedForm m`. -/
lemma phiMultiset_singleton_eq_closedForm {m : ℕ} (hm : 1 ≤ m) :
    phiMultiset {m} = closedForm m := by
  set N := m + 1
  set p := Nat.log 2 N
  set r := N - 2 ^ p
  have hp : 1 ≤ p := Nat.le_log_of_pow_le (by omega) (by omega)
  have hNlo : 2 ^ p ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNhi : N < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) N
  rw [phiMultiset_eq_phiBound (B := m) (by intro a ha; simp at ha; omega)]
  unfold phiBound
  -- Rewrite `2 * ∑_{K=1}^m δ(K) (1 - 2^{-C_m(K)}) = 2 T(m+1) - 2 ∑_{K=1}^m δ(K) 2^{-C_m(K)}`
  have hsep : 2 * ∑ K ∈ Finset.Icc 1 m, dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum {m} K) =
      2 * thresholdVal (m + 1) - 2 * ∑ K ∈ Finset.Icc 1 m, dyadicStep K * (1 / 2 : ℚ) ^ C_count m K := by
    rw [thresholdVal_eq_sum]
    have hC : ∀ K, C_sum {m} K = C_count m K := fun K => by simp [C_sum]
    simp_rw [hC, mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  rw [hsep]
  -- Split `Icc 1 m = Ico 1 (2^p) ∪ Ico (2^p) N`
  have hIcc_eq : Finset.Icc 1 m = Finset.Ico 1 (2 ^ p) ∪ Finset.Ico (2 ^ p) N := by
    ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 (2 ^ p)) (Finset.Ico (2 ^ p) N) :=
    Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ p) N
  rw [hIcc_eq, Finset.sum_union hdisj]
  -- Evaluate the top piece `Ico (2^p) N`: every `K` has `Nat.log 2 K = p` and `C_count m K = 1`!
  have htop : ∑ K ∈ Finset.Ico (2 ^ p) N, dyadicStep K * (1 / 2 : ℚ) ^ C_count m K =
      (r : ℚ) / (2 : ℚ) ^ (p + 2) := by
    have hterm : ∀ K ∈ Finset.Ico (2 ^ p) N,
        dyadicStep K * (1 / 2 : ℚ) ^ C_count m K = (1 / 2 : ℚ) ^ (p + 2) := by
      intro K hK
      simp only [Finset.mem_Ico] at hK
      have hlog : Nat.log 2 K = p := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega))
        · exact Nat.le_log_of_pow_le (by omega) hK.1
      have hC1 : C_count m K = 1 := by
        unfold C_count
        simp only [show ¬ m < K by omega, ↓reduceIte]
        rw [hlog, Nat.div_eq_of_lt (by
          have : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ']; omega
          omega)]
      unfold dyadicStep
      rw [hlog, hC1, pow_one, ← pow_succ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, one_div_pow,
        mul_one_div]
  -- Partition `Ico 1 (2^p)` into levels `q ∈ Icc 1 p`: `Ico (2^(q-1)) (2^q)`
  have hlevels : ∑ K ∈ Finset.Ico 1 (2 ^ p), dyadicStep K * (1 / 2 : ℚ) ^ C_count m K =
      ∑ q ∈ Finset.Icc 1 p,
        ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q) := by
    have hpart : ∀ k : ℕ, ∑ K ∈ Finset.Ico 1 (2 ^ k), dyadicStep K * (1 / 2 : ℚ) ^ C_count m K =
        ∑ q ∈ Finset.Icc 1 k,
          ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q), dyadicStep K * (1 / 2 : ℚ) ^ C_count m K := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_Icc_succ_top (by omega), ← ihk]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [← Finset.sum_Ico_consecutive _ h1 h2]
        simp
    rw [hpart p]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_Icc] at hq
    have hmq : 1 ≤ N / 2 ^ (q - 1) := by
      have hle : 2 ^ (q - 1) ≤ N := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hNlo
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)
    exact sum_level_pow_C_count hq.1 hmq
  rw [htop, hlevels]
  rw [thresholdVal_of_two_le (by omega)]
  unfold closedForm
  dsimp only
  have hpow : (2 : ℚ) ^ (p + 2) = 2 * (2 : ℚ) ^ (p + 1) := by
    rw [show p + 2 = (p + 1) + 1 by omega, pow_succ']
  rw [hpow]
  have hne : (2 : ℚ) ^ (p + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **Theorem 5 (Powers of Two):**
For every `p ≥ 1`, `closedForm (2^p - 1) = p - 2 * ∑_{j=1}^p 2^{-2^j}`. -/
theorem closedForm_pow2_sub_one (p : ℕ) (hp : 1 ≤ p) :
    closedForm (2 ^ p - 1) = (p : ℚ) - 2 * ∑ j ∈ Finset.Icc 1 p, (1 / 2 : ℚ) ^ (2 ^ j) := by
  let _ := hp
  unfold closedForm
  dsimp only
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hN : 2 ^ p - 1 + 1 = 2 ^ p := by omega
  have hlog : Nat.log 2 (2 ^ p) = p := Nat.log_pow (b := 2) (by decide) p
  rw [hN, hlog, Nat.sub_self]
  simp only [Nat.cast_zero, zero_div, add_zero]
  congr 2
  -- Reindex `j = p + 1 - q` (a bijection on `Finset.Icc 1 p`)!
  refine Finset.sum_bij (fun q _ => p + 1 - q) ?_ ?_ ?_ ?_
  · intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
  · intro q₁ h₁ q₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨p + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro q hq
    simp only [Finset.mem_Icc] at hq
    have hpow : 2 ^ p = 2 ^ (p + 1 - q) * 2 ^ (q - 1) := by
      rw [← pow_add, show p + 1 - q + (q - 1) = p by omega]
    have hpos : 0 < 2 ^ (q - 1) := by positivity
    have hdiv : 2 ^ p / 2 ^ (q - 1) = 2 ^ (p + 1 - q) := by
      rw [hpow, Nat.mul_div_cancel _ hpos]
    have hmod : 2 ^ p % 2 ^ (q - 1) = 0 := by
      rw [hpow, Nat.mul_mod_left]
    rw [hdiv, hmod]
    simp

end ClosedFormAndPow2

end LittlestoneIntervals
