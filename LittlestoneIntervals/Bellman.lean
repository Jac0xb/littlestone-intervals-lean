module

public import LittlestoneIntervals.Counting
public import Mathlib.Tactic.Positivity

/-!
# Single-Block Tail Sum Inequality (Lemma 4), Monotonicity & Margin Bounds (Lemma 5),
and Multiset Bellman Optimality

Proves:
- Discrete Abel summation by parts (`abel_suffix_lower_bound`).
- Lemma 4: `(T(a + 1) - α) + ∑_{K=t}^a δ(K) Δ(K) ≥ 0` for all `a ≥ 1`, `L + R = a - 1`, `1 ≤ t ≤ a`.
- Lemma 5: Pointwise monotonicity `C_count a K ≥ C_count L K + C_count R K`,
  `Φ(S) ≥ Φ(S')`, and margin bound `Φ({a}) - (2 T(a+1) - 1) ≥ (1/2)^a` (`a ≥ 2`).
- Multiset Bellman upper bound for both `Φ(S)` and `Φ_ne(S) = Φ(S) - (1/2)^{S.sum}`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace LittlestoneIntervals

section AbelAndGeom

/-- **Discrete Abel Summation by Parts:**
If `u` is non-negative and non-decreasing on `0..n-1` and every suffix sum of `g` is `≥ c`,
then `∑_{i < n} u(i) g(i) ≥ u(n - 1) * c` (for `n ≥ 1`). -/
lemma abel_suffix_lower_bound :
    ∀ n : ℕ, ∀ (u g : ℕ → ℚ) (c : ℚ),
      0 ≤ u 0 →
      (∀ i, i + 1 < n → u i ≤ u (i + 1)) →
      (∀ k, k < n → c ≤ ∑ i ∈ Finset.Ico k n, g i) →
      (if n = 0 then 0 else u (n - 1) * c) ≤ ∑ i ∈ Finset.range n, u i * g i := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; simp
  | succ n ih =>
    intro u g c hu0 hmono hsuf
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases n with
    | zero =>
      rw [Finset.sum_range_one]
      have h0 := hsuf 0 (by omega)
      have hIco01 : Finset.Ico 0 1 = {0} := by decide
      rw [hIco01, Finset.sum_singleton] at h0
      exact mul_le_mul_of_nonneg_left h0 hu0
    | succ m =>
      have hsplit : ∑ i ∈ Finset.range (m + 2), u i * g i =
          u 0 * (∑ i ∈ Finset.range (m + 2), g i) +
            ∑ j ∈ Finset.range (m + 1), (u (j + 1) - u 0) * g (j + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := g)]
        have hdecomp : ∑ j ∈ Finset.range (m + 1), u (j + 1) * g (j + 1) =
            ∑ j ∈ Finset.range (m + 1), (u 0 * g (j + 1) + (u (j + 1) - u 0) * g (j + 1)) := by
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit]
      have h0 : c ≤ ∑ i ∈ Finset.range (m + 2), g i := by
        have h := hsuf 0 (by omega)
        have hIco : Finset.Ico 0 (m + 2) = Finset.range (m + 2) := by ext i; simp
        rwa [hIco] at h
      have h1 : u 0 * c ≤ u 0 * ∑ i ∈ Finset.range (m + 2), g i :=
        mul_le_mul_of_nonneg_left h0 hu0
      have hih := ih (fun j => u (j + 1) - u 0) (fun j => g (j + 1)) c
        (by have := hmono 0 (by omega); linarith)
        (fun j hj => by have := hmono (j + 1) (by omega); linarith)
        (fun k hk => by
          have hs := hsuf (k + 1) (by omega)
          have heq : ∑ j ∈ Finset.Ico k (m + 1), g (j + 1) =
              ∑ i ∈ Finset.Ico (k + 1) (m + 2), g i := by
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
            · intro a _ b _ h; omega
            · intro i hi; simp only [Finset.mem_Ico] at hi
              exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; rfl
          rw [heq]; exact hs)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih
      linarith

/-- Elementary inequality `2 * n ≤ 2 ^ n` for all `n : ℕ`. -/
lemma two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ k =>
      have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      omega

/-- Exact finite-sum tail bound: `∑_{j=2}^n 2^{-2^j} ≤ 1/12` for all `n : ℕ`. -/
lemma sum_inv_two_pow_two_pow_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 2 n, (1 / 2 : ℚ) ^ (2 ^ j) ≤ 1 / 12 := by
  suffices ∀ m : ℕ, 2 ≤ m →
      ∑ j ∈ Finset.Icc 2 m, (1 / 2 : ℚ) ^ (2 ^ j) ≤ 1 / 12 - (1 / 12 : ℚ) * (1 / 4 : ℚ) ^ (m - 1) by
    by_cases hn : 2 ≤ n
    · have h := this n hn
      have hpos : 0 ≤ (1 / 12 : ℚ) * (1 / 4 : ℚ) ^ (n - 1) := by positivity
      linarith
    · have hempty : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; norm_num
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      simp only [Finset.Icc_self, Finset.sum_singleton]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hk2
      have hexp : 2 * (k + 1) ≤ 2 ^ (k + 1) := two_mul_le_two_pow (k + 1)
      have hterm : (1 / 2 : ℚ) ^ (2 ^ (k + 1)) ≤ (1 / 4 : ℚ) ^ (k + 1) := by
        calc (1 / 2 : ℚ) ^ (2 ^ (k + 1))
            ≤ (1 / 2 : ℚ) ^ (2 * (k + 1)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
          _ = ((1 / 2 : ℚ) ^ 2) ^ (k + 1) := by rw [pow_mul]
          _ = (1 / 4 : ℚ) ^ (k + 1) := by norm_num
      have halg : (1 / 4 : ℚ) ^ (k + 1) =
          (1 / 12 : ℚ) * (1 / 4 : ℚ) ^ (k - 1) - (1 / 12 : ℚ) * (1 / 4 : ℚ) ^ k := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hk2' : k + 1 = (k - 1) + 2 := by omega
        have hpowk : (1 / 4 : ℚ) ^ k = (1 / 4 : ℚ) ^ (k - 1) * (1 / 4) := by
          conv_lhs => rw [hk1, pow_succ]
        rw [hk2', pow_add, hpowk]
        ring
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      linarith

/-- Helper: partition a sum over `Finset.Ico (2^a) (2^b)` (`a ≤ b`) into dyadic levels
`q ∈ Finset.Icc (a + 1) b`. -/
lemma sum_Ico_pow2_eq_sum_levels (f : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b) :
    ∑ K ∈ Finset.Ico (2 ^ a) (2 ^ b), f K =
      ∑ q ∈ Finset.Icc (a + 1) b, ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q), f K := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Icc_succ_top (by omega), ← ih hab']
      have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab'
      have h2 : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← Finset.sum_Ico_consecutive f h1 h2]
      simp

end AbelAndGeom

section Lemma4TailSum

/-- Single-block difference `Δ(K) = 2^{-(C_L(K) + C_R(K))} - 2 * 2^{-C_a(K)}`. -/
def deltaBlock (a L R K : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ (C_count L K + C_count R K) - 2 * (1 / 2 : ℚ) ^ (C_count a K)

lemma deltaBlock_comm (a L R K : ℕ) : deltaBlock a L R K = deltaBlock a R L K := by
  unfold deltaBlock; rw [add_comm (C_count L K)]

/-- Helper for Step 1 of Lemma 4 (both Subcase I & II). -/
private lemma suffix_sum_two_intervals_nonneg {B lo_m hi_m lo_p hi_p j₀ : ℕ}
    (hm : lo_m ≤ hi_m) (hdisj : hi_m ≤ lo_p) (hp : lo_p ≤ hi_p) (hB : hi_p ≤ B)
    (hwidth : hi_m - lo_m = hi_p - lo_p) :
    0 ≤ ∑ j ∈ Finset.Ico j₀ B,
      (if lo_p ≤ j ∧ j < hi_p then (2 : ℚ) else if lo_m ≤ j ∧ j < hi_m then -1 else 0) := by
  have hrewrite : ∀ j ∈ Finset.Ico j₀ B,
      (if lo_p ≤ j ∧ j < hi_p then (2 : ℚ) else if lo_m ≤ j ∧ j < hi_m then -1 else 0) =
      (if j ∈ Finset.Ico lo_p hi_p then (2 : ℚ) else 0) -
        (if j ∈ Finset.Ico lo_m hi_m then (1 : ℚ) else 0) := by
    intro j _
    simp only [Finset.mem_Ico]
    split_ifs <;> try ring
    all_goals omega
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hcard_le : (Finset.Ico j₀ B ∩ Finset.Ico lo_m hi_m).card ≤
      (Finset.Ico j₀ B ∩ Finset.Ico lo_p hi_p).card := by
    by_cases hj : hi_m ≤ j₀
    · have hempty : Finset.Ico j₀ B ∩ Finset.Ico lo_m hi_m = ∅ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hsub_p : Finset.Ico lo_p hi_p ⊆ Finset.Ico j₀ B ∩ Finset.Ico lo_p hi_p := by
        intro j hjm; simp only [Finset.mem_inter, Finset.mem_Ico] at hjm ⊢; omega
      calc (Finset.Ico j₀ B ∩ Finset.Ico lo_m hi_m).card
          ≤ (Finset.Ico lo_m hi_m).card := Finset.card_le_card Finset.inter_subset_right
        _ = hi_m - lo_m := Nat.card_Ico _ _
        _ = hi_p - lo_p := hwidth
        _ = (Finset.Ico lo_p hi_p).card := (Nat.card_Ico _ _).symm
        _ ≤ (Finset.Ico j₀ B ∩ Finset.Ico lo_p hi_p).card := Finset.card_le_card hsub_p
  have hq : ((Finset.Ico j₀ B ∩ Finset.Ico lo_m hi_m).card : ℚ) ≤
      ((Finset.Ico j₀ B ∩ Finset.Ico lo_p hi_p).card : ℚ) := by exact_mod_cast hcard_le
  have hnonneg : (0 : ℚ) ≤ ((Finset.Ico j₀ B ∩ Finset.Ico lo_p hi_p).card : ℚ) := by positivity
  linarith

/-- **Step 1 of Lemma 4 (Lower levels `q ≤ k`):**
Whenever `2^{q-1} ≤ L + 1` and `2^{q-1} ≤ R + 1` (`L + R + 1 = a`), every suffix sum of
`δ(K) Δ(K)` inside level `q` (`[2^{q-1}, 2^q)`) is non-negative. -/
lemma lower_level_suffix_nonneg {a L R q t : ℕ} (hLR : L + R + 1 = a) (hq : 1 ≤ q)
    (hx : 2 ^ (q - 1) ≤ L + 1) (hy : 2 ^ (q - 1) ≤ R + 1) (ht : 2 ^ (q - 1) ≤ t) :
    0 ≤ ∑ K ∈ Finset.Ico t (2 ^ q), dyadicStep K * deltaBlock a L R K := by
  set B := 2 ^ (q - 1)
  have hBpos : 0 < B := by positivity
  have h2q : 2 ^ q = B + B := by
    have hq1 : q = (q - 1) + 1 := by omega
    have h2 : 2 ^ q = 2 * B := by conv_lhs => rw [hq1, pow_succ']
    omega
  by_cases htB : 2 ^ q ≤ t
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · set j₀ := t - B
    set x := L + 1
    set y := R + 1
    set N := a + 1
    have hN : N = x + y := by omega
    set m1 := x / B
    set m2 := y / B
    set s1 := x % B
    set s2 := y % B
    have hm1 : 1 ≤ m1 := (Nat.le_div_iff_mul_le hBpos).mpr (by simpa using hx)
    have hm2 : 1 ≤ m2 := (Nat.le_div_iff_mul_le hBpos).mpr (by simpa using hy)
    have hs1 : s1 < B := Nat.mod_lt x hBpos
    have hs2 : s2 < B := Nat.mod_lt y hBpos
    set M := m1 + m2
    set smin := min s1 s2
    set smax := max s1 s2
    have hbij : ∑ K ∈ Finset.Ico t (2 ^ q), dyadicStep K * deltaBlock a L R K =
        (1 / 2 : ℚ) ^ q * (1 / 2 : ℚ) ^ M *
          ∑ j ∈ Finset.Ico j₀ B, (2 : ℚ) ^ M * deltaBlock a L R (B + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun K _ => K - B) ?_ ?_ ?_ ?_
      · intro K hK; simp only [Finset.mem_Ico] at hK ⊢; omega
      · intro K₁ h₁ K₂ h₂ heq; simp only [Finset.mem_Ico] at h₁ h₂; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨B + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro K hK
        simp only [Finset.mem_Ico] at hK
        have hlog : Nat.log 2 K = q - 1 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (q - 1).succ = q by omega]; exact hK.2))
          · exact Nat.le_log_of_pow_le (by omega) (by omega)
        have hstep : dyadicStep K = (1 / 2 : ℚ) ^ q := by
          unfold dyadicStep; rw [hlog, show q - 1 + 1 = q by omega]
        have hKeq : B + (K - B) = K := by omega
        rw [hstep, hKeq]
        have hcancel : (1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℚ) ^ q * deltaBlock a L R K
            = (1 / 2 : ℚ) ^ q * 1 * deltaBlock a L R K := by ring
          _ = (1 / 2 : ℚ) ^ q * ((1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M) * deltaBlock a L R K := by rw [hcancel]
          _ = (1 / 2 : ℚ) ^ q * (1 / 2 : ℚ) ^ M * ((2 : ℚ) ^ M * deltaBlock a L R K) := by ring
    rw [hbij]
    apply mul_nonneg (by positivity)
    have hCLR : ∀ j < B, C_count L (B + j) + C_count R (B + j) =
        if j < smin then M else if j < smax then M - 1 else M - 2 := by
      intro j hj
      have hCL := C_count_level (a := L) hq hj
      have hCR := C_count_level (a := R) hq hj
      change C_count L (B + j) = if j < s1 then m1 else m1 - 1 at hCL
      change C_count R (B + j) = if j < s2 then m2 else m2 - 1 at hCR
      rw [hCL, hCR]
      by_cases h1 : j < s1 <;> by_cases h2 : j < s2 <;>
        simp only [h1, h2, ↓reduceIte, smin, smax, lt_min_iff, lt_max_iff,
          and_true, and_false, true_and, false_and, or_true, or_false, true_or, false_or] <;> omega
    have hx_eq : x = B * m1 + s1 := (Nat.div_add_mod x B).symm
    have hy_eq : y = B * m2 + s2 := (Nat.div_add_mod y B).symm
    have hsum_s : s1 + s2 = smin + smax := by simp only [smin, smax]; omega
    have hpow_sub : ∀ c ≤ M, (2 : ℚ) ^ M * (1 / 2 : ℚ) ^ c = (2 : ℚ) ^ (M - c) := by
      intro c hc
      have hM : M = (M - c) + c := by omega
      conv_lhs => rw [hM, pow_add]
      have h1 : (2 : ℚ) ^ c * (1 / 2 : ℚ) ^ c = 1 := by rw [← mul_pow]; norm_num
      rw [mul_assoc, h1, mul_one]
    by_cases hcarry : s1 + s2 < B
    · have hNdiv : N / B = M := by
        have h1 : N = (s1 + s2) + M * B := by
          have : B * m1 + B * m2 = M * B := by rw [← mul_add, mul_comm]
          omega
        rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hcarry, zero_add]
      have hNmod : N % B = smin + smax := by
        have h1 : N = (s1 + s2) + M * B := by
          have : B * m1 + B * m2 = M * B := by rw [← mul_add, mul_comm]
          omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcarry, hsum_s]
      have hterm : ∀ j ∈ Finset.Ico j₀ B,
          (2 : ℚ) ^ M * deltaBlock a L R (B + j) =
          if smax ≤ j ∧ j < smin + smax then (2 : ℚ)
          else if 0 ≤ j ∧ j < smin then -1 else 0 := by
        intro j hj
        have hjB : j < B := (Finset.mem_Ico.mp hj).2
        unfold deltaBlock
        rw [hCLR j hjB]
        have hCa := C_count_level (a := a) hq hjB
        dsimp only at hCa
        rw [hNdiv, hNmod] at hCa
        rw [hCa, mul_sub]
        have hmul2 : (2 : ℚ) ^ M * (2 * (1 / 2 : ℚ) ^ (if j < smin + smax then M else M - 1)) =
            2 * ((2 : ℚ) ^ M * (1 / 2 : ℚ) ^ (if j < smin + smax then M else M - 1)) := by ring
        rw [hmul2]
        by_cases h1 : j < smin
        · have h3 : j < smin + smax := by omega
          have h4 : ¬ (smax ≤ j ∧ j < smin + smax) := by omega
          have h5 : 0 ≤ j ∧ j < smin := ⟨Nat.zero_le _, h1⟩
          simp only [h4, h5, ↓reduceIte]
          simp only [h1, h3, ↓reduceIte]
          rw [hpow_sub M le_rfl]; norm_num
        · by_cases h2 : j < smax
          · have h3 : j < smin + smax := by omega
            have h4 : ¬ (smax ≤ j ∧ j < smin + smax) := by omega
            have h5 : ¬ (0 ≤ j ∧ j < smin) := by omega
            simp only [h4, h5, ↓reduceIte]
            simp only [h1, h2, h3, ↓reduceIte]
            rw [hpow_sub (M - 1) (by omega), hpow_sub M le_rfl]
            have : M - (M - 1) = 1 := by omega
            rw [this]; norm_num
          · by_cases h3 : j < smin + smax
            · have h4 : smax ≤ j ∧ j < smin + smax := ⟨by omega, h3⟩
              simp only [h4, ↓reduceIte]
              simp only [h1, h2, h3, ↓reduceIte]
              rw [hpow_sub (M - 2) (by omega), hpow_sub M le_rfl]
              have : M - (M - 2) = 2 := by omega
              rw [this]; norm_num
            · have h4 : ¬ (smax ≤ j ∧ j < smin + smax) := by omega
              have h5 : ¬ (0 ≤ j ∧ j < smin) := by omega
              simp only [h4, h5, ↓reduceIte]
              simp only [h1, h2, h3, ↓reduceIte]
              rw [hpow_sub (M - 2) (by omega), hpow_sub (M - 1) (by omega)]
              have hA : M - (M - 2) = 2 := by omega
              have hB' : M - (M - 1) = 1 := by omega
              rw [hA, hB']; norm_num
      rw [Finset.sum_congr rfl hterm]
      exact suffix_sum_two_intervals_nonneg (Nat.zero_le smin) (by simp [smin, smax])
        (by omega) (by omega) (by omega)
    · push_neg at hcarry
      set sa := smin + smax - B
      have hsa_lt : sa < smin := by simp only [sa, smin, smax] at *; omega
      have hNdiv : N / B = M + 1 := by
        have h1 : N = sa + (M + 1) * B := by
          have : B * m1 + B * m2 = M * B := by rw [← mul_add, mul_comm]
          have : (M + 1) * B = M * B + B := by rw [add_mul, one_mul]
          omega
        rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hNmod : N % B = sa := by
        have h1 : N = sa + (M + 1) * B := by
          have : B * m1 + B * m2 = M * B := by rw [← mul_add, mul_comm]
          have : (M + 1) * B = M * B + B := by rw [add_mul, one_mul]
          omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hterm : ∀ j ∈ Finset.Ico j₀ B,
          (2 : ℚ) ^ M * deltaBlock a L R (B + j) =
          if smax ≤ j ∧ j < B then (2 : ℚ)
          else if sa ≤ j ∧ j < smin then -1 else 0 := by
        intro j hj
        have hjB : j < B := (Finset.mem_Ico.mp hj).2
        unfold deltaBlock
        rw [hCLR j hjB]
        have hCa := C_count_level (a := a) hq hjB
        dsimp only at hCa
        rw [hNdiv, hNmod] at hCa
        rw [hCa, mul_sub]
        by_cases h0 : j < sa
        · have h1 : j < smin := by omega
          have h4 : ¬ (smax ≤ j ∧ j < B) := by omega
          have h5 : ¬ (sa ≤ j ∧ j < smin) := by omega
          simp only [h4, h5, ↓reduceIte]
          simp only [h0, h1, ↓reduceIte]
          rw [hpow_sub M le_rfl, pow_succ]
          have hcancel : (2 : ℚ) ^ M * (2 * ((1 / 2 : ℚ) ^ M * (1 / 2))) = 1 := by
            have : (2 : ℚ) ^ M * (1 / 2 : ℚ) ^ M = 1 := by rw [← mul_pow]; norm_num
            linarith
          rw [hcancel]; norm_num
        · by_cases h1 : j < smin
          · have h4 : ¬ (smax ≤ j ∧ j < B) := by omega
            have h5 : sa ≤ j ∧ j < smin := ⟨by omega, h1⟩
            simp only [h4, h5, ↓reduceIte]
            simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]
            have hmul2 : (2 : ℚ) ^ M * (2 * (1 / 2 : ℚ) ^ M) = 2 * ((2 : ℚ) ^ M * (1 / 2 : ℚ) ^ M) := by ring
            rw [hmul2, hpow_sub M le_rfl]; norm_num
          · by_cases h2 : j < smax
            · have h4 : ¬ (smax ≤ j ∧ j < B) := by omega
              have h5 : ¬ (sa ≤ j ∧ j < smin) := by omega
              simp only [h4, h5, ↓reduceIte]
              simp only [h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              have hmul2 : (2 : ℚ) ^ M * (2 * (1 / 2 : ℚ) ^ M) = 2 * ((2 : ℚ) ^ M * (1 / 2 : ℚ) ^ M) := by ring
              rw [hmul2, hpow_sub (M - 1) (by omega), hpow_sub M le_rfl]
              have : M - (M - 1) = 1 := by omega
              rw [this]; norm_num
            · have h4 : smax ≤ j ∧ j < B := ⟨by omega, hjB⟩
              simp only [h4, ↓reduceIte]
              simp only [h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              have hmul2 : (2 : ℚ) ^ M * (2 * (1 / 2 : ℚ) ^ M) = 2 * ((2 : ℚ) ^ M * (1 / 2 : ℚ) ^ M) := by ring
              rw [hmul2, hpow_sub (M - 2) (by omega), hpow_sub M le_rfl]
              have : M - (M - 2) = 2 := by omega
              rw [this]; norm_num
      rw [Finset.sum_congr rfl hterm]
      exact suffix_sum_two_intervals_nonneg (le_of_lt hsa_lt) (by simp [smin, smax])
        (by omega) le_rfl (by omega)

/-- On any index `K` with `2^r ≤ K ≤ a` where `L + 1 < 2^r` and `R ≤ L`,
we have `C_L = C_R = 0` and `C_a = 1`, so `deltaBlock a L R K = 0`. -/
lemma top_tail_delta_zero {a L R r K : ℕ} (hLR : L + R + 1 = a) (hRL : R ≤ L)
    (hxhi : L + 1 < 2 ^ r) (hKr : 2 ^ r ≤ K) (hKa : K ≤ a) :
    deltaBlock a L R K = 0 := by
  have hCL : C_count L K = 0 := by unfold C_count; rw [if_pos (by omega)]
  have hCR : C_count R K = 0 := by unfold C_count; rw [if_pos (by omega)]
  have hlog : r ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by omega) hKr
  have h2r : 2 ^ r ≤ 2 ^ Nat.log 2 K := Nat.pow_le_pow_right (by omega) hlog
  have hCa : C_count a K = 1 := by
    unfold C_count
    rw [if_neg (by omega), Nat.div_eq_of_lt (by omega)]
  unfold deltaBlock
  rw [hCL, hCR, hCa]
  norm_num

/-- On any upper level `q` with `R + 1 < 2^{q-1} ≤ K < 2^q` and `K ≤ a`, `deltaBlock a L R K ≤ 0`. -/
lemma upper_level_delta_nonpos {a L R q K : ℕ} (hLR : L + R + 1 = a) (hq : 1 ≤ q)
    (hy : R + 1 < 2 ^ (q - 1)) (hKlo : 2 ^ (q - 1) ≤ K) (hKhi : K < 2 ^ q) (hKa : K ≤ a) :
    deltaBlock a L R K ≤ 0 := by
  set B := 2 ^ (q - 1)
  have hBpos : 0 < B := by positivity
  have h2q : 2 ^ q = B + B := by
    have hq1 : q = (q - 1) + 1 := by omega
    have h2 : 2 ^ q = 2 * B := by conv_lhs => rw [hq1, pow_succ']
    omega
  set j := K - B
  have hjB : j < B := by omega
  have hKeq : K = B + j := by omega
  have hCR : C_count R K = 0 := by unfold C_count; rw [if_pos (by omega)]
  unfold deltaBlock
  rw [hCR, add_zero]
  have hCa_le : C_count a K ≤ C_count L K + 1 := by
    set qa := (a + 1) / B
    set qL := (L + 1) / B
    set ra := (a + 1) % B
    set rL := (L + 1) % B
    have hCa := C_count_level (a := a) hq hjB
    have hCL := C_count_level (a := L) hq hjB
    change C_count a (B + j) = if j < ra then qa else qa - 1 at hCa
    change C_count L (B + j) = if j < rL then qL else qL - 1 at hCL
    rw [← hKeq] at hCa hCL
    rw [hCa, hCL]
    have hdiv_le : qa ≤ qL + 1 := by
      have h1 : L + 1 = B * qL + rL := (Nat.div_add_mod (L + 1) B).symm
      have h2 : rL < B := Nat.mod_lt _ hBpos
      have h3 : a + 1 < (qL + 2) * B := by
        have : (qL + 2) * B = B * qL + 2 * B := by ring
        omega
      have h4 : qa < qL + 2 := (Nat.div_lt_iff_lt_mul hBpos).mpr h3
      omega
    have hle_sub_add : ∀ n : ℕ, n ≤ n - 1 + 1 := fun n => by omega
    have hsub_le_add : ∀ n : ℕ, n - 1 ≤ n + 1 := fun n => by omega
    by_cases hsame : qa = qL
    · rw [hsame]
      by_cases h1 : j < ra <;> by_cases h2 : j < rL <;> simp only [h1, h2, ↓reduceIte]
      · exact Nat.le_succ _
      · exact hle_sub_add qL
      · exact hsub_le_add qL
      · exact Nat.le_succ _
    · have hsucc : qa = qL + 1 := by
        have hmono : qL ≤ qa := Nat.div_le_div_right (c := B) (show L + 1 ≤ a + 1 by omega)
        omega
      have hmod_lt : ra < rL := by
        have h1 : L + 1 = B * qL + rL := (Nat.div_add_mod (L + 1) B).symm
        have h2 : a + 1 = B * qa + ra := (Nat.div_add_mod (a + 1) B).symm
        rw [hsucc] at h2
        have : B * (qL + 1) = B * qL + B := by ring
        omega
      rw [hsucc]
      by_cases h1 : j < ra <;> by_cases h2 : j < rL <;> simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
      · exact le_rfl
      · exact absurd (lt_trans h1 hmod_lt) h2
      · exact Nat.le_succ _
      · exact hle_sub_add qL
  have hpow_le : (1 / 2 : ℚ) ^ (C_count L K + 1) ≤ (1 / 2 : ℚ) ^ (C_count a K) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hCa_le
  have h2 : (1 / 2 : ℚ) ^ (C_count L K) = 2 * (1 / 2 : ℚ) ^ (C_count L K + 1) := by
    rw [pow_succ]; ring
  linarith

/-- Helper: exact evaluation of `∑_{K ∈ [2^{q-1}, 2^q)} δ(K) * (-Δ(K))` for an intermediate
upper level `q` where `R + 1 < 2^{q-1}` and `2^q ≤ L + 1` (so `m1 = (L+1)/B ≥ 2`). -/
lemma upper_intermediate_level_bound {a L R q : ℕ} (hLR : L + R + 1 = a) (hq : 1 ≤ q)
    (hy : R + 1 < 2 ^ (q - 1)) (hx : 2 ^ q ≤ L + 1) :
    ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q), dyadicStep K * (-deltaBlock a L R K) ≤
      (1 / 2 : ℚ) ^ ((L + 1) / 2 ^ (q - 1)) * (1 - 2 * ((R + 1 : ℕ) : ℚ) / (2 : ℚ) ^ q) := by
  set B := 2 ^ (q - 1)
  set x := L + 1
  set y := R + 1
  set N := a + 1
  have hBpos : 0 < B := by positivity
  have h2q : 2 ^ q = B + B := by
    have hq1 : q = (q - 1) + 1 := by omega
    have h2 : 2 ^ q = 2 * B := by conv_lhs => rw [hq1, pow_succ']
    omega
  set m1 := x / B
  set s1 := x % B
  have hm1 : 2 ≤ m1 := by
    have : 2 * B ≤ x := by omega
    exact (Nat.le_div_iff_mul_le hBpos).mpr this
  have hs1 : s1 < B := Nat.mod_lt x hBpos
  have hx_eq : x = B * m1 + s1 := (Nat.div_add_mod x B).symm
  -- Rewrite sum via `K = B + j` (`j ∈ range B`)
  have hbij : ∑ K ∈ Finset.Ico B (2 ^ q), dyadicStep K * (-deltaBlock a L R K) =
      (1 / 2 : ℚ) ^ q * ∑ j ∈ Finset.range B, (-deltaBlock a L R (B + j)) := by
    rw [Finset.mul_sum, h2q]
    refine Finset.sum_bij (fun K _ => K - B) ?_ ?_ ?_ ?_
    · intro K hK; simp only [Finset.mem_Ico, Finset.mem_range] at hK ⊢; omega
    · intro K₁ h₁ K₂ h₂ heq; simp only [Finset.mem_Ico] at h₁ h₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨B + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro K hK
      simp only [Finset.mem_Ico] at hK
      have hlog : Nat.log 2 K = q - 1 := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (q - 1).succ = q by omega, h2q]; omega))
        · exact Nat.le_log_of_pow_le (by omega) hK.1
      have hstep : dyadicStep K = (1 / 2 : ℚ) ^ q := by
        unfold dyadicStep; rw [hlog, show q - 1 + 1 = q by omega]
      have hKeq : B + (K - B) = K := by omega
      rw [hstep, hKeq]
  rw [hbij]
  have hCR : ∀ j < B, C_count R (B + j) = 0 := fun j _ => by
    unfold C_count; rw [if_pos (by omega)]
  have hpow_m1 : (1 / 2 : ℚ) ^ (m1 - 1) = 2 * (1 / 2 : ℚ) ^ m1 := by
    have : m1 = (m1 - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hBcast : (B : ℚ) = (2 : ℚ) ^ (q - 1) := by push_cast [B]; rfl
  have h2q_rat : (2 : ℚ) ^ q = 2 * (2 : ℚ) ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have hne : (2 : ℚ) ^ (q - 1) ≠ 0 := by positivity
  by_cases hAB : s1 + y < B
  · -- Subcase A: `N / B = m1`, `N % B = s1 + y`
    have hNdiv : N / B = m1 := by
      have h1 : N = (s1 + y) + m1 * B := by
        have : m1 * B = B * m1 := mul_comm _ _
        omega
      rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hAB, zero_add]
    have hNmod : N % B = s1 + y := by
      have h1 : N = (s1 + y) + m1 * B := by
        have : m1 * B = B * m1 := mul_comm _ _
        omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hAB]
    have hterm : ∀ j ∈ Finset.range B, -deltaBlock a L R (B + j) =
        (if j < s1 then (1 / 2 : ℚ) ^ m1 else 0) +
          (if s1 + y ≤ j then 2 * (1 / 2 : ℚ) ^ m1 else 0) := by
      intro j hj
      have hjB : j < B := Finset.mem_range.mp hj
      unfold deltaBlock
      rw [hCR j hjB, add_zero]
      have hCL := C_count_level (a := L) hq hjB
      have hCa := C_count_level (a := a) hq hjB
      change C_count L (B + j) = if j < s1 then m1 else m1 - 1 at hCL
      change C_count a (B + j) = if j < N % B then N / B else N / B - 1 at hCa
      rw [hNdiv, hNmod] at hCa
      rw [hCL, hCa]
      by_cases h1 : j < s1
      · have h2 : j < s1 + y := by omega
        have h3 : ¬ (s1 + y ≤ j) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring
      · by_cases h2 : j < s1 + y
        · have h3 : ¬ (s1 + y ≤ j) := by omega
          simp only [h1, h2, h3, ↓reduceIte]; rw [hpow_m1]; ring
        · have h3 : s1 + y ≤ j := by omega
          simp only [h1, h2, h3, ↓reduceIte]; rw [hpow_m1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hc1 : ((Finset.range B).filter (fun j => j < s1)).card = s1 := by
      have : (Finset.range B).filter (fun j => j < s1) = Finset.range s1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    have hc2 : ((Finset.range B).filter (fun j => s1 + y ≤ j)).card = B - (s1 + y) := by
      have : (Finset.range B).filter (fun j => s1 + y ≤ j) = Finset.Ico (s1 + y) B := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc1, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc2, nsmul_eq_mul]
    have hcast : ((B - (s1 + y) : ℕ) : ℚ) = (B : ℚ) - (s1 : ℚ) - (y : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hAB), Nat.cast_add]; ring
    rw [hcast, hBcast, one_div_pow, h2q_rat]
    have hs1_nonneg : (0 : ℚ) ≤ (s1 : ℚ) := by positivity
    have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ m1 := by positivity
    have hden_pos : (0 : ℚ) < 2 * (2 : ℚ) ^ (q - 1) := by positivity
    have hlhs : (1 / (2 * (2 : ℚ) ^ (q - 1))) *
        ((s1 : ℚ) * (1 / 2 : ℚ) ^ m1 + ((2 : ℚ) ^ (q - 1) - (s1 : ℚ) - (y : ℚ)) * (2 * (1 / 2 : ℚ) ^ m1)) =
        (1 / 2 : ℚ) ^ m1 * (1 - ((s1 : ℚ) + 2 * (y : ℚ)) / (2 * (2 : ℚ) ^ (q - 1))) := by
      field_simp; ring
    rw [hlhs]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hpow_pos)
    have hfrac : 2 * (y : ℚ) / (2 * (2 : ℚ) ^ (q - 1)) ≤ ((s1 : ℚ) + 2 * (y : ℚ)) / (2 * (2 : ℚ) ^ (q - 1)) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
    linarith
  · -- Subcase B: `s1 + y ≥ B`, so `N / B = m1 + 1`, `N % B = s1 + y - B < s1`
    push_neg at hAB
    set sa := s1 + y - B
    have hsa : sa < s1 := by omega
    have hNdiv : N / B = m1 + 1 := by
      have h1 : N = sa + (m1 + 1) * B := by
        have : (m1 + 1) * B = B * m1 + B := by ring
        omega
      rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt (by omega), zero_add]
    have hNmod : N % B = sa := by
      have h1 : N = sa + (m1 + 1) * B := by
        have : (m1 + 1) * B = B * m1 + B := by ring
        omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hterm : ∀ j ∈ Finset.range B, -deltaBlock a L R (B + j) =
        if sa ≤ j ∧ j < s1 then (1 / 2 : ℚ) ^ m1 else 0 := by
      intro j hj
      have hjB : j < B := Finset.mem_range.mp hj
      unfold deltaBlock
      rw [hCR j hjB, add_zero]
      have hCL := C_count_level (a := L) hq hjB
      have hCa := C_count_level (a := a) hq hjB
      change C_count L (B + j) = if j < s1 then m1 else m1 - 1 at hCL
      change C_count a (B + j) = if j < N % B then N / B else N / B - 1 at hCa
      rw [hNdiv, hNmod] at hCa
      rw [hCL, hCa]
      by_cases h0 : j < sa
      · have h1 : j < s1 := by omega
        have h2 : ¬ (sa ≤ j ∧ j < s1) := by omega
        simp only [h2, ↓reduceIte]
        simp only [h0, h1, ↓reduceIte, pow_succ]; ring
      · by_cases h1 : j < s1
        · have h2 : sa ≤ j ∧ j < s1 := ⟨by omega, h1⟩
          simp only [h2, and_true, ↓reduceIte]
          simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]; ring
        · have h2 : ¬ (sa ≤ j ∧ j < s1) := by omega
          simp only [h2, ↓reduceIte]
          simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]; rw [hpow_m1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range B).filter (fun j => sa ≤ j ∧ j < s1)).card = B - y := by
      have : (Finset.range B).filter (fun j => sa ≤ j ∧ j < s1) = Finset.Ico sa s1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
    rw [hcard]
    have hcast : ((B - y : ℕ) : ℚ) = (B : ℚ) - (y : ℚ) := Nat.cast_sub (le_of_lt hy)
    rw [hcast, hBcast, one_div_pow, h2q_rat]
    have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ m1 := by positivity
    have hden_pos : (0 : ℚ) < 2 * (2 : ℚ) ^ (q - 1) := by positivity
    have hlhs : (1 / (2 * (2 : ℚ) ^ (q - 1))) * (((2 : ℚ) ^ (q - 1) - (y : ℚ)) * (1 / 2 : ℚ) ^ m1) =
        (1 / 2 : ℚ) ^ m1 * ((1 / 2 : ℚ) * (1 - 2 * (y : ℚ) / (2 * (2 : ℚ) ^ (q - 1)))) := by
      field_simp
    rw [hlhs]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hpow_pos)
    have hpos_br : (0 : ℚ) ≤ 1 - 2 * (y : ℚ) / (2 * (2 : ℚ) ^ (q - 1)) := by
      have hyq : (y : ℚ) ≤ (2 : ℚ) ^ (q - 1) := by exact_mod_cast (le_of_lt hy)
      have : 2 * (y : ℚ) / (2 * (2 : ℚ) ^ (q - 1)) ≤ 1 := by
        rw [div_le_one hden_pos]; linarith
      linarith
    linarith

/-- Exact top-level identity (Step 4 of Lemma 4):
When `2^{k-1} ≤ y < 2^k` and `2^{r-1} ≤ x < 2^r` with `d = r - k ≥ 1` (`x = L+1`, `y = R+1`,
`N = a+1 = x+y`), putting `u = y / 2^k`:
`(T(N) - (1 + T(x) + T(y)) / 2) - I_r = (d - 1) / 4 - u * (1/2 - (1/2)^d)`,
where `I_r = ∑_{K ∈ [2^{r-1}, a]} δ(K) * (-Δ(K))`. -/
lemma top_level_exact_identity {a L R k r : ℕ} (hLR : L + R + 1 = a)
    (hk : 1 ≤ k) (hd : k < r)
    (hylo : 2 ^ (k - 1) ≤ R + 1) (hyhi : R + 1 < 2 ^ k)
    (hxlo : 2 ^ (r - 1) ≤ L + 1) (hxhi : L + 1 < 2 ^ r) :
    let N := a + 1
    let alpha := (1 + thresholdVal (L + 1) + thresholdVal (R + 1)) / 2
    let Ir := ∑ K ∈ Finset.Icc (2 ^ (r - 1)) a, dyadicStep K * (-deltaBlock a L R K)
    let d := r - k
    let u := ((R + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k
    (thresholdVal N - alpha) - Ir =
      ((d - 1 : ℕ) : ℚ) / 4 - u * (1 / 2 - (1 / 2 : ℚ) ^ d) := by
  intro N alpha Ir d u
  set B := 2 ^ (r - 1)
  set x := L + 1
  set y := R + 1
  set s1 := x - B
  have hBpos : 0 < B := by positivity
  have h2r : 2 ^ r = B + B := by
    have hr1 : r = (r - 1) + 1 := by omega
    have h2 : 2 ^ r = 2 * B := by conv_lhs => rw [hr1, pow_succ']
    omega
  have h2k_le_B : 2 ^ k ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hyB : y < B := by omega
  have hs1B : s1 < B := by omega
  have h2r_rat : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hpow_kd : (2 : ℚ) ^ r = (2 : ℚ) ^ k * (2 : ℚ) ^ d := by
    rw [← pow_add, show k + d = r by omega]
  -- Exact closed forms for `T(x)` and `T(y)`
  have hTx : thresholdVal x = ((r - 1 : ℕ) : ℚ) / 2 + (s1 : ℚ) / (2 : ℚ) ^ r := by
    have hx2 : 2 ≤ x := by
      have : 2 ≤ B := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [thresholdVal_of_two_le hx2]
    have hlog : Nat.log 2 x = r - 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (r - 1).succ = r by omega]; exact hxhi)))
        (Nat.le_log_of_pow_le (by omega) hxlo)
    rw [hlog, show r - 1 + 1 = r by omega]
  have hTy : thresholdVal y = (k : ℚ) / 2 - 1 + u := by
    by_cases hk1 : k = 1
    · have hR0 : R = 0 := by subst hk1; omega
      subst hk1; subst hR0
      simp only [y, zero_add, thresholdVal_one, u]
      norm_num
    · have hy2 : 2 ≤ y := by
        have : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [thresholdVal_of_two_le hy2]
      have hlog : Nat.log 2 y = k - 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (k - 1).succ = k by omega]; exact hyhi)))
          (Nat.le_log_of_pow_le (by omega) hylo)
      rw [hlog, show k - 1 + 1 = k by omega]
      have hsub : ((y - 2 ^ (k - 1) : ℕ) : ℚ) = (y : ℚ) - (2 : ℚ) ^ (k - 1) := by
        rw [Nat.cast_sub hylo]; push_cast; rfl
      have hkcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk]; simp
      have h2k : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hsub, hkcast]
      dsimp only [u]
      rw [h2k]
      have hne : (2 : ℚ) ^ (k - 1) ≠ 0 := by positivity
      field_simp; ring
  have hr_cast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hd_cast : ((d - 1 : ℕ) : ℚ) = (r : ℚ) - (k : ℚ) - 1 := by
    have : (d : ℚ) = (r : ℚ) - (k : ℚ) := by rw [Nat.cast_sub (le_of_lt hd)]
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hne_k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hne_d : (2 : ℚ) ^ d ≠ 0 := by positivity
  have hne_r : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hCR : ∀ K, B ≤ K → C_count R K = 0 := fun K hK => by unfold C_count; rw [if_pos (by omega)]
  by_cases hAB : s1 + y < B
  · -- Subcase A: `N = B + s1 + y < 2^r`
    have hNlt : N < 2 ^ r := by omega
    have hTN : thresholdVal N = ((r - 1 : ℕ) : ℚ) / 2 + ((s1 + y : ℕ) : ℚ) / (2 : ℚ) ^ r := by
      have hN2 : 2 ≤ N := by omega
      rw [thresholdVal_of_two_le hN2]
      have hlog : Nat.log 2 N = r - 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (r - 1).succ = r by omega]; exact hNlt)))
          (Nat.le_log_of_pow_le (by omega) (by omega))
      rw [hlog, show r - 1 + 1 = r by omega, show N - B = s1 + y by omega]
    -- Compute `Ir = ∑_{K ∈ [B, a]} δ(K) * (-Δ(K)) = s1 / 2^(r+1)`
    have hIr : Ir = (s1 : ℚ) / (2 : ℚ) ^ (r + 1) := by
      dsimp only [Ir]
      have hterm : ∀ K ∈ Finset.Icc B a,
          dyadicStep K * (-deltaBlock a L R K) =
          if K < x then (1 / 2 : ℚ) ^ (r + 1) else 0 := by
        intro K hK
        simp only [Finset.mem_Icc] at hK
        have hlog : Nat.log 2 K = r - 1 :=
          le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (r - 1).succ = r by omega]; omega)))
            (Nat.le_log_of_pow_le (by omega) hK.1)
        have hstep : dyadicStep K = (1 / 2 : ℚ) ^ r := by
          unfold dyadicStep; rw [hlog, show r - 1 + 1 = r by omega]
        have hCa : C_count a K = 1 := by
          unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
        unfold deltaBlock
        rw [hCR K hK.1, add_zero, hCa, hstep]
        by_cases hKx : K < x
        · have hCL : C_count L K = 1 := by
            unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
          rw [if_pos hKx, hCL, pow_succ]; ring
        · have hCL : C_count L K = 0 := by unfold C_count; rw [if_pos (by omega)]
          rw [if_neg hKx, hCL]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc B a).filter (fun K => K < x)).card = s1 := by
        have : (Finset.Icc B a).filter (fun K => K < x) = Finset.Ico B x := by
          ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [this, Nat.card_Ico]
      rw [hcard, one_div_pow, mul_one_div]
    rw [hTN, hIr, hr_cast, hd_cast]
    dsimp only [alpha, u, y]
    rw [hTx, hTy, hr_cast]
    dsimp only [u]
    push_cast
    rw [pow_succ (2 : ℚ) r, one_div_pow, hpow_kd]
    field_simp
    ring
  · -- Subcase B: `s1 + y ≥ B`, so `2^r ≤ N < 2^(r+1)`
    push_neg at hAB
    have hNlo : 2 ^ r ≤ N := by omega
    have hNhi : N < 2 ^ (r + 1) := by
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ']; omega
      omega
    have hTN : thresholdVal N = (r : ℚ) / 2 + ((s1 + y - B : ℕ) : ℚ) / (2 : ℚ) ^ (r + 1) := by
      have hN2 : 2 ≤ N := by omega
      rw [thresholdVal_of_two_le hN2]
      have hlog : Nat.log 2 N = r :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hNhi))
          (Nat.le_log_of_pow_le (by omega) hNlo)
      rw [hlog, show N - 2 ^ r = s1 + y - B by omega]
    -- Split `Icc B a = Ico B (2^r) ∪ Icc (2^r) a`: on `Icc (2^r) a`, `deltaBlock = 0`!
    have hIr : Ir = 1 / 4 - (y : ℚ) / (2 : ℚ) ^ (r + 1) := by
      dsimp only [Ir]
      have hIcc : Finset.Icc B a = Finset.Ico B (2 ^ r) ∪ Finset.Icc (2 ^ r) a := by
        ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico B (2 ^ r)) (Finset.Icc (2 ^ r) a) := by
        rw [Finset.disjoint_left]
        intro K h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj]
      have hzero : ∑ K ∈ Finset.Icc (2 ^ r) a, dyadicStep K * (-deltaBlock a L R K) = 0 := by
        apply Finset.sum_eq_zero
        intro K hK
        simp only [Finset.mem_Icc] at hK
        have hRL : R ≤ L := by omega
        rw [top_tail_delta_zero hLR hRL hxhi hK.1 hK.2]; ring
      rw [hzero, add_zero]
      -- On `K ∈ Ico B (2^r)`, `deltaBlock = -1/2` iff `B + (s1 + y - B) ≤ K < x` (count `B - y`), else `0`!
      set sa := s1 + y - B
      have hterm : ∀ K ∈ Finset.Ico B (2 ^ r),
          dyadicStep K * (-deltaBlock a L R K) =
          if B + sa ≤ K ∧ K < x then (1 / 2 : ℚ) ^ (r + 1) else 0 := by
        intro K hK
        simp only [Finset.mem_Ico] at hK
        have hlog : Nat.log 2 K = r - 1 :=
          le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [show (r - 1).succ = r by omega]; exact hK.2)))
            (Nat.le_log_of_pow_le (by omega) hK.1)
        have hstep : dyadicStep K = (1 / 2 : ℚ) ^ r := by
          unfold dyadicStep; rw [hlog, show r - 1 + 1 = r by omega]
        unfold deltaBlock
        rw [hCR K hK.1, add_zero, hstep]
        by_cases h0 : K < B + sa
        · have hCL : C_count L K = 1 := by
            unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
          have hCa : C_count a K = 2 := by
            unfold C_count
            rw [if_neg (by omega), hlog]
            have hdiv : (a - K) / B = 1 := by
              have h1 : 1 * B ≤ a - K := by rw [one_mul]; omega
              have h2 : a - K < (1 : ℕ).succ * B := by rw [show (1 : ℕ).succ = 2 by rfl]; omega
              exact le_antisymm
                (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hBpos).mpr h2))
                ((Nat.le_div_iff_mul_le hBpos).mpr h1)
            rw [hdiv]
          have hif : ¬ (B + sa ≤ K ∧ K < x) := by omega
          rw [if_neg hif, hCL, hCa]; ring
        · by_cases h1 : K < x
          · have hCL : C_count L K = 1 := by
              unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
            have hCa : C_count a K = 1 := by
              unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
            have hif : B + sa ≤ K ∧ K < x := ⟨by omega, h1⟩
            rw [if_pos hif, hCL, hCa, pow_succ]; ring
          · have hCL : C_count L K = 0 := by unfold C_count; rw [if_pos (by omega)]
            have hCa : C_count a K = 1 := by
              unfold C_count; rw [if_neg (by omega), hlog, Nat.div_eq_of_lt (by omega)]
            have hif : ¬ (B + sa ≤ K ∧ K < x) := by omega
            rw [if_neg hif, hCL, hCa]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Ico B (2 ^ r)).filter (fun K => B + sa ≤ K ∧ K < x)).card = B - y := by
        have : (Finset.Ico B (2 ^ r)).filter (fun K => B + sa ≤ K ∧ K < x) = Finset.Ico (B + sa) x := by
          ext K; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [this, Nat.card_Ico]; omega
      rw [hcard, Nat.cast_sub (le_of_lt hyB)]
      have hBcast : (B : ℚ) = (2 : ℚ) ^ (r - 1) := by push_cast [B]; rfl
      rw [hBcast, one_div_pow, pow_succ (2 : ℚ) r, h2r_rat]
      have hne_rm1 : (2 : ℚ) ^ (r - 1) ≠ 0 := by positivity
      field_simp; ring
    have hsub_cast : ((s1 + y - B : ℕ) : ℚ) = (s1 : ℚ) + (y : ℚ) - (B : ℚ) := by
      rw [Nat.cast_sub hAB, Nat.cast_add]
    have hBcast : (B : ℚ) = (2 : ℚ) ^ (r - 1) := by push_cast [B]; rfl
    rw [hTN, hIr, hsub_cast, hBcast, hd_cast]
    dsimp only [alpha, u]
    rw [hTx, hTy, hr_cast]
    dsimp only [u]
    rw [pow_succ (2 : ℚ) r, one_div_pow]
    have h2rm1 : (2 : ℚ) ^ (r - 1) = (2 : ℚ) ^ r / 2 := by rw [h2r_rat]; ring
    rw [h2rm1, hpow_kd]
    field_simp
    ring

/-- **Affine Endpoint Inequality (Step 4 of Lemma 4):**
For every `d ≥ 1` and every `u ∈ [0, 1]`,
`∑_{j=1}^{d-1} 2^{-2^j} (1 - u / 2^{d-1-j}) ≤ (d-1)/4 - u * (1/2 - 2^{-d})`. -/
lemma affine_level_bound {d : ℕ} (hd : 1 ≤ d) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ j ∈ Finset.Icc 1 (d - 1),
        (1 / 2 : ℚ) ^ (2 ^ j) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - j)) ≤
      ((d - 1 : ℕ) : ℚ) / 4 - u * (1 / 2 - (1 / 2 : ℚ) ^ d) := by
  -- Express both sides as affine combinations `(1 - u) * f(0) + u * f(1)`!
  set A0 := ∑ j ∈ Finset.Icc 1 (d - 1), (1 / 2 : ℚ) ^ (2 ^ j)
  set A1 := ∑ j ∈ Finset.Icc 1 (d - 1),
      (1 / 2 : ℚ) ^ (2 ^ j) * (1 - (1 / 2 : ℚ) ^ (d - 1 - j))
  set B0 := ((d - 1 : ℕ) : ℚ) / 4
  set B1 := ((d - 1 : ℕ) : ℚ) / 4 - (1 / 2 - (1 / 2 : ℚ) ^ d)
  have hLHS : ∑ j ∈ Finset.Icc 1 (d - 1),
        (1 / 2 : ℚ) ^ (2 ^ j) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - j)) =
      (1 - u) * A0 + u * A1 := by
    dsimp only [A0, A1]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hRHS : ((d - 1 : ℕ) : ℚ) / 4 - u * (1 / 2 - (1 / 2 : ℚ) ^ d) =
      (1 - u) * B0 + u * B1 := by
    dsimp only [B0, B1]; ring
  rw [hLHS, hRHS]
  -- Endpoint `u = 0`: `A0 ≤ B0`
  have h0 : A0 ≤ B0 := by
    dsimp only [A0, B0]
    calc ∑ j ∈ Finset.Icc 1 (d - 1), (1 / 2 : ℚ) ^ (2 ^ j)
        ≤ ∑ _j ∈ Finset.Icc 1 (d - 1), (1 / 4 : ℚ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have h2j : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
          calc (1 / 2 : ℚ) ^ (2 ^ j)
              ≤ (1 / 2 : ℚ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2j
            _ = 1 / 4 := by norm_num
      _ = ((d - 1 : ℕ) : ℚ) / 4 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : d - 1 + 1 - 1 = d - 1 := by omega
          rw [this]; ring
  -- Endpoint `u = 1`: `A1 ≤ B1`
  have h1 : A1 ≤ B1 := by
    dsimp only [A1, B1]
    by_cases hd1 : d = 1
    · subst hd1; simp
    · by_cases hd2 : d = 2
      · subst hd2; simp [Finset.Icc_self]; norm_num
      · by_cases hd3 : d = 3
        · subst hd3
          have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
          rw [show 3 - 1 = 2 by omega, hIcc]
          simp
          norm_num
        · by_cases hd4 : d = 4
          · subst hd4
            have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
            rw [show 4 - 1 = 3 by omega, hIcc]
            simp
            norm_num
          · -- `d ≥ 5`: `A1 ≤ A0 = 1/4 + ∑_{j=2}^{d-1} 2^{-2^j} ≤ 1/4 + 1/12 = 1/3 < 1/2 ≤ B1`
            have hd5 : 5 ≤ d := by omega
            have hleA0 : ∑ j ∈ Finset.Icc 1 (d - 1),
                (1 / 2 : ℚ) ^ (2 ^ j) * (1 - (1 / 2 : ℚ) ^ (d - 1 - j)) ≤
                ∑ j ∈ Finset.Icc 1 (d - 1), (1 / 2 : ℚ) ^ (2 ^ j) := by
              apply Finset.sum_le_sum
              intro j _
              have hp : 0 ≤ (1 / 2 : ℚ) ^ (d - 1 - j) := by positivity
              have hq : 0 ≤ (1 / 2 : ℚ) ^ (2 ^ j) := by positivity
              nlinarith
            have hsplit : Finset.Icc 1 (d - 1) = insert 1 (Finset.Icc 2 (d - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (d - 1) := by simp
            have hsum_ub : ∑ j ∈ Finset.Icc 1 (d - 1), (1 / 2 : ℚ) ^ (2 ^ j) ≤ 1 / 3 := by
              rw [hsplit, Finset.sum_insert hnotmem]
              have htail := sum_inv_two_pow_two_pow_le (d - 1)
              norm_num at htail ⊢
              linarith
            have hdq : (4 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by exact_mod_cast (show 4 ≤ d - 1 by omega)
            have hpos : 0 ≤ (1 / 2 : ℚ) ^ d := by positivity
            linarith
  have hu0' : 0 ≤ 1 - u := by linarith
  nlinarith

/-- **Lemma 4 (Complete Discrete Tail Sum Inequality):**
For every `a ≥ 1`, every `L, R : ℕ` with `L + R + 1 = a`, and every `t ∈ [1, a]`:
`(T(a + 1) - (1 + T(L + 1) + T(R + 1)) / 2) + ∑_{K=t}^a δ(K) Δ(K) ≥ 0`. -/
lemma lemma4_tail_sum_nonneg {a L R t : ℕ} (ha : 1 ≤ a) (hLR : L + R + 1 = a)
    (ht1 : 1 ≤ t) (hta : t ≤ a) :
    0 ≤ (thresholdVal (a + 1) - (1 + thresholdVal (L + 1) + thresholdVal (R + 1)) / 2) +
      ∑ K ∈ Finset.Icc t a, dyadicStep K * deltaBlock a L R K := by
  -- WLOG `R ≤ L` by symmetry
  suffices ∀ L' R' : ℕ, L' + R' + 1 = a → R' ≤ L' →
      0 ≤ (thresholdVal (a + 1) - (1 + thresholdVal (L' + 1) + thresholdVal (R' + 1)) / 2) +
        ∑ K ∈ Finset.Icc t a, dyadicStep K * deltaBlock a L' R' K by
    by_cases hRL : R ≤ L
    · exact this L R hLR hRL
    · have h := this R L (by omega) (by omega)
      have hcomm : ∑ K ∈ Finset.Icc t a, dyadicStep K * deltaBlock a L R K =
          ∑ K ∈ Finset.Icc t a, dyadicStep K * deltaBlock a R L K := by
        apply Finset.sum_congr rfl; intro K _; rw [deltaBlock_comm]
      have hmid : (1 + thresholdVal (L + 1) + thresholdVal (R + 1)) / 2 =
          (1 + thresholdVal (R + 1) + thresholdVal (L + 1)) / 2 := by ring
      rw [hcomm, hmid]; exact h
  clear hLR L R
  intro L R hLR hRL
  set x := L + 1
  set y := R + 1
  set N := a + 1
  set alpha := (1 + thresholdVal x + thresholdVal y) / 2
  set k := Nat.log 2 y + 1
  set r := Nat.log 2 x + 1
  have hk : 1 ≤ k := by omega
  have hr : 1 ≤ r := by omega
  have hylo : 2 ^ (k - 1) ≤ y := by
    rw [show k - 1 = Nat.log 2 y by omega]; exact Nat.pow_log_le_self 2 (by omega)
  have hyhi : y < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) y
  have hxlo : 2 ^ (r - 1) ≤ x := by
    rw [show r - 1 = Nat.log 2 x by omega]; exact Nat.pow_log_le_self 2 (by omega)
  have hxhi : x < 2 ^ r := Nat.lt_pow_succ_log_self (by omega) x
  have hkr : k ≤ r := by
    have : Nat.log 2 y ≤ Nat.log 2 x := Nat.log_mono_right (by omega)
    omega
  -- Helper: any tail sum starting at `t < 2^k` satisfies `∑_{K ∈ Ico t (2^k)} ≥ 0`!
  have hlower_tail : ∀ t' : ℕ, 1 ≤ t' → t' ≤ 2 ^ k →
      0 ≤ ∑ K ∈ Finset.Ico t' (2 ^ k), dyadicStep K * deltaBlock a L R K := by
    intro t' ht'1 ht'hi
    by_cases heq : t' = 2 ^ k
    · rw [heq, Finset.Ico_self, Finset.sum_empty]
    · set q0 := Nat.log 2 t' + 1
      have hq0_le : q0 ≤ k := by
        have : Nat.log 2 t' < k := Nat.log_lt_of_lt_pow (by omega) (by omega)
        omega
      have hlo0 : 2 ^ (q0 - 1) ≤ t' := by
        rw [show q0 - 1 = Nat.log 2 t' by omega]; exact Nat.pow_log_le_self 2 (by omega)
      have hhi0 : t' ≤ 2 ^ q0 := le_of_lt (Nat.lt_pow_succ_log_self (by omega) t')
      have hhi1 : 2 ^ q0 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hq0_le
      rw [← Finset.sum_Ico_consecutive _ hhi0 hhi1,
          sum_Ico_pow2_eq_sum_levels _ hq0_le]
      apply add_nonneg
      · exact lower_level_suffix_nonneg hLR (by omega)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hylo |>.trans (by omega))
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hylo) hlo0
      · apply Finset.sum_nonneg
        intro q hq
        simp only [Finset.mem_Icc] at hq
        exact lower_level_suffix_nonneg hLR (by omega)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hylo |>.trans (by omega))
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hylo) le_rfl
  by_cases hd0 : r = k
  · -- **Case `d = 0` (`r = k`):** `T(N) - α = 0` and `Δ(K) = 0` for all `K ≥ 2^k`!
    rw [hd0] at hxlo hxhi
    have hT_eq : thresholdVal x + thresholdVal y = 2 * thresholdVal N - 1 := by
      have hxlo' : 2 ^ (k - 1) ≤ x := le_trans hylo (by omega)
      have h' := thresholdVal_add_eq_of_dyadic (p := k) hk hxlo' (le_of_lt hxhi) hylo (le_of_lt hyhi)
      rwa [show x + y = N by omega] at h'
    have hTa : thresholdVal N - alpha = 0 := by dsimp only [alpha]; linarith
    rw [hTa, zero_add]
    have hIcc_eq : Finset.Icc t a = Finset.Ico t (2 ^ k) ∪ (Finset.Icc t a).filter (fun K => 2 ^ k ≤ K) := by
      ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_filter]
      have h2k_le_N : 2 ^ k ≤ N := by
        have hk1 : k = (k - 1) + 1 := by omega
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
        omega
      omega
    have hdisj : Disjoint (Finset.Ico t (2 ^ k)) ((Finset.Icc t a).filter (fun K => 2 ^ k ≤ K)) := by
      rw [Finset.disjoint_left]; intro K h1 h2
      simp only [Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
    rw [hIcc_eq, Finset.sum_union hdisj]
    have htop0 : ∑ K ∈ (Finset.Icc t a).filter (fun K => 2 ^ k ≤ K), dyadicStep K * deltaBlock a L R K = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      simp only [Finset.mem_filter, Finset.mem_Icc] at hK
      rw [top_tail_delta_zero hLR hRL hxhi hK.2 hK.1.2]; ring
    rw [htop0, add_zero]
    by_cases htk : t ≤ 2 ^ k
    · exact hlower_tail t ht1 htk
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · -- **Case `d ≥ 1` (`k < r`):**
    have hd : k < r := by omega
    -- First show `∑_{K ∈ Icc t a} ≥ ∑_{K ∈ Icc (2^k) a}` for every `t ∈ [1, a]`!
    have hmin_at_2k : ∑ K ∈ Finset.Icc (2 ^ k) a, dyadicStep K * deltaBlock a L R K ≤
        ∑ K ∈ Finset.Icc t a, dyadicStep K * deltaBlock a L R K := by
      have h2k_le_a : 2 ^ k ≤ a := by
        have : 2 ^ k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_cases htk : t ≤ 2 ^ k
      · have hsplit : Finset.Icc t a = Finset.Ico t (2 ^ k) ∪ Finset.Icc (2 ^ k) a := by
          ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico t (2 ^ k)) (Finset.Icc (2 ^ k) a) := by
          rw [Finset.disjoint_left]; intro K h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        linarith [hlower_tail t ht1 htk]
      · -- `2^k < t ≤ a`: every `K ∈ Ico (2^k) t` has `deltaBlock a L R K ≤ 0`!
        have hsplit : Finset.Icc (2 ^ k) a = Finset.Ico (2 ^ k) t ∪ Finset.Icc t a := by
          ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico (2 ^ k) t) (Finset.Icc t a) := by
          rw [Finset.disjoint_left]; intro K h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hnonpos : ∑ K ∈ Finset.Ico (2 ^ k) t, dyadicStep K * deltaBlock a L R K ≤ 0 := by
          apply Finset.sum_nonpos
          intro K hK
          simp only [Finset.mem_Ico] at hK
          apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (dyadicStep_pos K))
          set q := Nat.log 2 K + 1
          have hqk : k < q := by
            have : k ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by omega) hK.1
            omega
          have hKlo : 2 ^ (q - 1) ≤ K := by
            rw [show q - 1 = Nat.log 2 K by omega]; exact Nat.pow_log_le_self 2 (by omega)
          have hKhi : K < 2 ^ q := Nat.lt_pow_succ_log_self (by omega) K
          have hyq : R + 1 < 2 ^ (q - 1) :=
            lt_of_lt_of_le hyhi (Nat.pow_le_pow_right (by omega) (by omega))
          exact upper_level_delta_nonpos hLR (by omega) hyq hKlo hKhi (by omega)
        linarith
    -- Now prove `0 ≤ (T(N) - alpha) + ∑_{K ∈ Icc (2^k) a} δ(K) Δ(K)`!
    suffices hcore :
        ∑ K ∈ Finset.Icc (2 ^ k) a, dyadicStep K * (-deltaBlock a L R K) ≤ thresholdVal N - alpha by
      have hneg : ∑ K ∈ Finset.Icc (2 ^ k) a, dyadicStep K * (-deltaBlock a L R K) =
          -(∑ K ∈ Finset.Icc (2 ^ k) a, dyadicStep K * deltaBlock a L R K) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro K _; ring
      linarith
    -- Split `Icc (2^k) a = Ico (2^k) (2^(r-1)) ∪ Icc (2^(r-1)) a`
    have h2k_le : 2 ^ k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2r1_le : 2 ^ (r - 1) ≤ a := by omega
    have hIcc_split : Finset.Icc (2 ^ k) a = Finset.Ico (2 ^ k) (2 ^ (r - 1)) ∪ Finset.Icc (2 ^ (r - 1)) a := by
      ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (2 ^ k) (2 ^ (r - 1))) (Finset.Icc (2 ^ (r - 1)) a) := by
      rw [Finset.disjoint_left]; intro K h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    rw [hIcc_split, Finset.sum_union hdisj]
    have htop_id := top_level_exact_identity hLR hk hd hylo hyhi hxlo hxhi
    dsimp only at htop_id
    -- Need `∑_{K ∈ Ico (2^k) (2^(r-1))} δ(K) (-Δ(K)) ≤ (d-1)/4 - u * (1/2 - (1/2)^d)`!
    rw [sum_Ico_pow2_eq_sum_levels _ (show k ≤ r - 1 by omega)]
    set d := r - k
    set u := (y : ℚ) / (2 : ℚ) ^ k
    have hsum_ub : ∑ q ∈ Finset.Icc (k + 1) (r - 1),
          ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q), dyadicStep K * (-deltaBlock a L R K) ≤
        ∑ j ∈ Finset.Icc 1 (d - 1),
          (1 / 2 : ℚ) ^ (2 ^ j) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - j)) := by
      -- Reindex `j = r - q` on RHS, or bound term-by-term after reindexing LHS by `j = r - q`!
      have hreindex : ∑ q ∈ Finset.Icc (k + 1) (r - 1),
            (1 / 2 : ℚ) ^ (2 ^ (r - q)) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - (r - q))) =
          ∑ j ∈ Finset.Icc 1 (d - 1),
            (1 / 2 : ℚ) ^ (2 ^ j) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - j)) := by
        refine Finset.sum_bij (fun q _ => r - q) ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
        · intro q₁ h₁ q₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨r - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro q _; rfl
      rw [← hreindex]
      apply Finset.sum_le_sum
      intro q hq
      simp only [Finset.mem_Icc] at hq
      have hyq : R + 1 < 2 ^ (q - 1) :=
        lt_of_lt_of_le hyhi (Nat.pow_le_pow_right (by omega) (by omega))
      have hxq : 2 ^ q ≤ L + 1 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hxlo
      have hIq := upper_intermediate_level_bound hLR (by omega) hyq hxq
      -- Check `2^(r - q) ≤ (L + 1) / 2^(q - 1)` and `2 * y / 2^q = u * (1/2)^(d - 1 - (r - q))`!
      have hm1_ge : 2 ^ (r - q) ≤ (L + 1) / 2 ^ (q - 1) := by
        have hmul : 2 ^ (r - q) * 2 ^ (q - 1) = 2 ^ (r - 1) := by
          rw [← pow_add, show r - q + (q - 1) = r - 1 by omega]
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hmul]; exact hxlo)
      have hpow_le : (1 / 2 : ℚ) ^ ((L + 1) / 2 ^ (q - 1)) ≤ (1 / 2 : ℚ) ^ (2 ^ (r - q)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1_ge
      have hfrac_eq : 2 * (y : ℚ) / (2 : ℚ) ^ q = u * (1 / 2 : ℚ) ^ (d - 1 - (r - q)) := by
        dsimp only [u, d]
        have hexp : q = k + (r - k - 1 - (r - q)) + 1 := by omega
        rw [one_div_pow]
        conv_lhs => rw [hexp, pow_succ, pow_add]
        have hne1 : (2 : ℚ) ^ k ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ (r - k - 1 - (r - q)) ≠ 0 := by positivity
        field_simp
      have hbr_nonneg : 0 ≤ 1 - 2 * (y : ℚ) / (2 : ℚ) ^ q := by
        have hyq' : (2 : ℚ) * (y : ℚ) ≤ (2 : ℚ) ^ q := by
          have : 2 * y ≤ 2 ^ q := by
            have : 2 ^ q = 2 * 2 ^ (q - 1) := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
            omega
          exact_mod_cast this
        have hden : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
        have : 2 * (y : ℚ) / (2 : ℚ) ^ q ≤ 1 := (div_le_one hden).mpr hyq'
        linarith
      calc ∑ K ∈ Finset.Ico (2 ^ (q - 1)) (2 ^ q), dyadicStep K * (-deltaBlock a L R K)
          ≤ (1 / 2 : ℚ) ^ ((L + 1) / 2 ^ (q - 1)) * (1 - 2 * (y : ℚ) / (2 : ℚ) ^ q) := hIq
        _ ≤ (1 / 2 : ℚ) ^ (2 ^ (r - q)) * (1 - 2 * (y : ℚ) / (2 : ℚ) ^ q) :=
            mul_le_mul_of_nonneg_right hpow_le hbr_nonneg
        _ = (1 / 2 : ℚ) ^ (2 ^ (r - q)) * (1 - u * (1 / 2 : ℚ) ^ (d - 1 - (r - q))) := by
            rw [hfrac_eq]
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_one (by positivity)]
      exact_mod_cast (le_of_lt hyhi)
    have haff := affine_level_bound (d := d) (by omega) hu0 hu1
    dsimp only [N, alpha, x, y] at htop_id ⊢
    linarith

end Lemma4TailSum

section Lemma5AndBellman

/-- **Lemma 5(1):** Pointwise monotonicity `C_count L K + C_count R K ≤ C_count a K`
whenever `L + R + 1 = a` and `K ≥ 1`. -/
lemma C_count_split_le {a L R K : ℕ} (hLR : L + R + 1 = a) (hK : 1 ≤ K) :
    C_count L K + C_count R K ≤ C_count a K := by
  unfold C_count
  set B := 2 ^ (Nat.log 2 K)
  have hBpos : 0 < B := by positivity
  have hBK : B ≤ K := Nat.pow_log_le_self 2 (by omega)
  by_cases hL : L < K
  · rw [if_pos hL, zero_add]
    by_cases hR : R < K
    · rw [if_pos hR]; exact Nat.zero_le _
    · rw [if_neg hR, if_neg (by omega)]
      have := Nat.div_le_div_right (c := B) (show R - K ≤ a - K by omega)
      omega
  · by_cases hR : R < K
    · rw [if_neg hL, if_pos hR, if_neg (by omega), add_zero]
      have := Nat.div_le_div_right (c := B) (show L - K ≤ a - K by omega)
      omega
    · rw [if_neg hL, if_neg hR, if_neg (by omega)]
      -- `(L - K)/B + (R - K)/B + 1 ≤ (a - K)/B` since `(L - K) + (R - K) + B ≤ a - K`!
      have hsum_le : (L - K) / B * B + (R - K) / B * B + B ≤ a - K := by
        have h1 : (L - K) / B * B ≤ L - K := Nat.div_mul_le_self _ _
        have h2 : (R - K) / B * B ≤ R - K := Nat.div_mul_le_self _ _
        omega
      have hmul : ((L - K) / B + (R - K) / B + 1) * B ≤ a - K := by
        calc ((L - K) / B + (R - K) / B + 1) * B
            = (L - K) / B * B + (R - K) / B * B + B := by ring
          _ ≤ a - K := hsum_le
      have hdiv := (Nat.le_div_iff_mul_le hBpos).mpr hmul
      omega

lemma C_count_antitone {a K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (h12 : K₁ ≤ K₂) :
    C_count a K₂ ≤ C_count a K₁ := by
  unfold C_count
  by_cases h2 : a < K₂
  · rw [if_pos h2]; exact Nat.zero_le _
  · rw [if_neg h2, if_neg (by omega)]
    have hlog : Nat.log 2 K₁ ≤ Nat.log 2 K₂ := Nat.log_mono_right h12
    have hpow : 2 ^ Nat.log 2 K₁ ≤ 2 ^ Nat.log 2 K₂ := Nat.pow_le_pow_right (by omega) hlog
    have hpos1 : 0 < 2 ^ Nat.log 2 K₁ := by positivity
    calc (a - K₂) / 2 ^ Nat.log 2 K₂ + 1
        ≤ (a - K₂) / 2 ^ Nat.log 2 K₁ + 1 :=
          Nat.add_le_add_right (Nat.div_le_div_left hpow hpos1) 1
      _ ≤ (a - K₁) / 2 ^ Nat.log 2 K₁ + 1 :=
          Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

lemma C_sum_antitone (U : Multiset ℕ) {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (h12 : K₁ ≤ K₂) :
    C_sum U K₂ ≤ C_sum U K₁ := by
  unfold C_sum
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a U ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (C_count_antitone h1 h12) ih

/-- **Lemma 5(1) consequence:** `Φ(L ::ₘ R ::ₘ U) ≤ Φ(a ::ₘ U)`. -/
lemma phiMultiset_split_le {a L R : ℕ} (U : Multiset ℕ) (hLR : L + R + 1 = a) :
    phiMultiset (L ::ₘ R ::ₘ U) ≤ phiMultiset (a ::ₘ U) := by
  set B := (a ::ₘ U).sum
  have hB1 : ∀ b ∈ a ::ₘ U, b ≤ B := fun b hb => Multiset.le_sum_of_mem hb
  have hB2 : ∀ b ∈ L ::ₘ R ::ₘ U, b ≤ B := by
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hb1
    · have : a ≤ B := hB1 a (Multiset.mem_cons_self a U); omega
    · rcases Multiset.mem_cons.mp hb1 with rfl | hbU
      · have : a ≤ B := hB1 a (Multiset.mem_cons_self a U); omega
      · exact hB1 b (Multiset.mem_cons_of_mem hbU)
  rw [phiMultiset_eq_phiBound hB1, phiMultiset_eq_phiBound hB2]
  unfold phiBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro K hK
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (dyadicStep_pos K))
  have hC : C_sum (L ::ₘ R ::ₘ U) K ≤ C_sum (a ::ₘ U) K := by
    simp only [C_sum_cons]
    have := C_count_split_le hLR (Finset.mem_Icc.mp hK).1
    omega
  have hpow : (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K ≤ (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hC
  linarith

lemma phiMultiset_mono_subset {a : ℕ} (U : Multiset ℕ) :
    phiMultiset {a} ≤ phiMultiset (a ::ₘ U) := by
  set B := (a ::ₘ U).sum
  have hB1 : ∀ b ∈ a ::ₘ U, b ≤ B := fun b hb => Multiset.le_sum_of_mem hb
  have hB0 : ∀ b ∈ ({a} : Multiset ℕ), b ≤ B := by
    intro b hb; simp at hb; rw [hb]; exact hB1 a (Multiset.mem_cons_self a U)
  rw [phiMultiset_eq_phiBound hB1, phiMultiset_eq_phiBound hB0]
  unfold phiBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (dyadicStep_pos K))
  have hC : C_sum {a} K ≤ C_sum (a ::ₘ U) K := by
    simp [C_sum]
  have hpow : (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K ≤ (1 / 2 : ℚ) ^ C_sum {a} K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hC
  linarith

/-- **Lemma 5(2):** Margin bound `Φ({a}) - (2 T(a + 1) - 1) ≥ (1 / 2)^a` for all `a ≥ 2`
(and `Φ({1}) = 1/2 ≥ 0 = 2 T(2) - 1`). -/
lemma phiMultiset_singleton_margin {a : ℕ} (ha : 2 ≤ a) :
    (1 / 2 : ℚ) ^ a ≤ phiMultiset {a} - (2 * thresholdVal (a + 1) - 1) := by
  by_cases ha2 : a = 2
  · subst ha2
    rw [phiMultiset_singleton_eq_closedForm (by omega), thresholdVal_of_two_le (by omega)]
    unfold closedForm
    dsimp only
    have hlog3 : Nat.log 2 3 = 1 := by decide
    simp [hlog3, Finset.Icc_self]
    norm_num
  · have ha3 : 3 ≤ a := by omega
    set N := a + 1
    set p := Nat.log 2 N
    set r := N - 2 ^ p
    have hp : 2 ≤ p := Nat.le_log_of_pow_le (by omega) (by omega)
    have hNlo : 2 ^ p ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hNhi : N < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) N
    rw [phiMultiset_singleton_eq_closedForm (by omega), thresholdVal_of_two_le (by omega)]
    unfold closedForm
    dsimp only
    -- Compute `(p + r/2^(p+1) - 2 * ∑_{q=1}^p term_q) - (p + r/2^p - 1) = 1 - r/2^(p+1) - 2 * ∑_{q=1}^p term_q`!
    set S_p := ∑ q ∈ Finset.Icc 1 p,
        ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q)
    -- Split off `q = p` from `S_p`!
    have hsplit : S_p =
        (∑ q ∈ Finset.Icc 1 (p - 1),
          ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q)) +
        ((1 / 2 : ℚ) ^ (N / 2 ^ (p - 1))) * (1 - ((N % 2 ^ (p - 1) : ℕ) : ℚ) / (2 : ℚ) ^ p) := by
      dsimp only [S_p]
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : p - 1 + 1 = p := by omega
      rw [this]
    -- Bound lower levels `q ∈ 1..(p-1)` by `∑_{j=2}^p 2^{-2^j} ≤ 1/12`!
    have hlow : ∑ q ∈ Finset.Icc 1 (p - 1),
        ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q) ≤ 1 / 12 := by
      have hreindex : ∑ q ∈ Finset.Icc 1 (p - 1), (1 / 2 : ℚ) ^ (2 ^ (p + 1 - q)) =
          ∑ j ∈ Finset.Icc 2 p, (1 / 2 : ℚ) ^ (2 ^ j) := by
        refine Finset.sum_bij (fun q _ => p + 1 - q) ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Icc] at hq ⊢; omega
        · intro q₁ h₁ q₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨p + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro q _; rfl
      calc ∑ q ∈ Finset.Icc 1 (p - 1),
            ((1 / 2 : ℚ) ^ (N / 2 ^ (q - 1))) * (1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q)
          ≤ ∑ q ∈ Finset.Icc 1 (p - 1), (1 / 2 : ℚ) ^ (2 ^ (p + 1 - q)) := by
            apply Finset.sum_le_sum
            intro q hq
            simp only [Finset.mem_Icc] at hq
            have hmq : 2 ^ (p + 1 - q) ≤ N / 2 ^ (q - 1) := by
              have hmul : 2 ^ (p + 1 - q) * 2 ^ (q - 1) = 2 ^ p := by
                rw [← pow_add, show p + 1 - q + (q - 1) = p by omega]
              exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [hmul]; exact hNlo)
            have h1 : (1 / 2 : ℚ) ^ (N / 2 ^ (q - 1)) ≤ (1 / 2 : ℚ) ^ (2 ^ (p + 1 - q)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hmq
            have h2 : 1 - ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q ≤ 1 := by
              have : (0 : ℚ) ≤ ((N % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q := by positivity
              linarith
            have h3 : 0 ≤ (1 / 2 : ℚ) ^ (N / 2 ^ (q - 1)) := by positivity
            nlinarith
        _ = ∑ j ∈ Finset.Icc 2 p, (1 / 2 : ℚ) ^ (2 ^ j) := hreindex
        _ ≤ 1 / 12 := sum_inv_two_pow_two_pow_le p
    -- Bound top two levels combined: `r / 2^(p+2) + term_p ≤ 5/16`!
    have htop_comb : (r : ℚ) / (2 : ℚ) ^ (p + 2) +
        ((1 / 2 : ℚ) ^ (N / 2 ^ (p - 1))) * (1 - ((N % 2 ^ (p - 1) : ℕ) : ℚ) / (2 : ℚ) ^ p) ≤ 5 / 16 := by
      set B := 2 ^ (p - 1)
      have hBpos : 0 < B := by positivity
      have h2p : 2 ^ p = 2 * B := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have h2p1 : 2 ^ (p + 1) = 4 * B := by rw [pow_succ', h2p]; ring
      have hr_lt : r < 2 * B := by omega
      have h2p2_rat : (2 : ℚ) ^ (p + 2) = 4 * (2 : ℚ) ^ p := by
        rw [show p + 2 = p + 1 + 1 by omega, pow_succ, pow_succ]; ring
      have hne : (2 : ℚ) ^ p ≠ 0 := by positivity
      by_cases hrhalf : r < B
      · have hdiv : N / B = 2 := by
          have h1 : N = r + 2 * B := by omega
          rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hrhalf, zero_add]
        have hmod : N % B = r := by
          have h1 : N = r + 2 * B := by omega
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrhalf]
        rw [hdiv, hmod, h2p2_rat]
        have heq : (r : ℚ) / (4 * (2 : ℚ) ^ p) + (1 / 2 : ℚ) ^ 2 * (1 - (r : ℚ) / (2 : ℚ) ^ p) = 1 / 4 := by
          field_simp; ring
        linarith
      · push_neg at hrhalf
        have hdiv : N / B = 3 := by
          have h1 : N = (r - B) + 3 * B := by omega
          rw [h1, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : N % B = r - B := by
          have h1 : N = (r - B) + 3 * B := by omega
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hmod, h2p2_rat, Nat.cast_sub hrhalf]
        have hBcast : (B : ℚ) = (2 : ℚ) ^ p / 2 := by
          have : (2 : ℚ) ^ p = 2 * (B : ℚ) := by exact_mod_cast h2p
          linarith
        rw [hBcast]
        have hrq : (r : ℚ) ≤ (2 : ℚ) ^ p := by exact_mod_cast (le_of_lt (show r < 2 ^ p by omega))
        have heq : (r : ℚ) / (4 * (2 : ℚ) ^ p) +
            (1 / 2 : ℚ) ^ 3 * (1 - ((r : ℚ) - (2 : ℚ) ^ p / 2) / (2 : ℚ) ^ p) =
            3 / 16 + (r : ℚ) / (8 * (2 : ℚ) ^ p) := by
          field_simp; ring
        rw [heq]
        have hfrac : (r : ℚ) / (8 * (2 : ℚ) ^ p) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
    have hpow_a : (1 / 2 : ℚ) ^ a ≤ 1 / 8 := by
      calc (1 / 2 : ℚ) ^ a ≤ (1 / 2 : ℚ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
        _ = 1 / 8 := by norm_num
    have hpow_p : (2 : ℚ) ^ (p + 2) = 2 * (2 : ℚ) ^ (p + 1) := by
      rw [show p + 2 = (p + 1) + 1 by omega, pow_succ']
    have hpow_p1 : (2 : ℚ) ^ (p + 1) = 2 * (2 : ℚ) ^ p := by rw [pow_succ']
    have hdiff : ((p : ℚ) + (r : ℚ) / (2 : ℚ) ^ (p + 1) - 2 * S_p) -
        (2 * ((p : ℚ) / 2 + (r : ℚ) / (2 : ℚ) ^ (p + 1)) - 1) =
        1 - 2 * ((r : ℚ) / (2 : ℚ) ^ (p + 2) + S_p) := by
      rw [hpow_p]
      have hne : (2 : ℚ) ^ (p + 1) ≠ 0 := by positivity
      field_simp; ring
    have htarget : ((p : ℚ) + (r : ℚ) / (2 : ℚ) ^ (p + 1) - 2 * S_p) -
        (2 * ((p : ℚ) / 2 + (r : ℚ) / (2 : ℚ) ^ (p + 1)) - 1) ≥ 5 / 24 := by
      rw [hdiff, hsplit]
      linarith
    linarith

/-- **Core Bellman Averaging Inequality (for arbitrary background multiset `U`):**
`(1 + T(L + 1) + T(R + 1) + Φ(L ::ₘ R ::ₘ U)) / 2 ≤ Φ(a ::ₘ U)`. -/
lemma phiMultiset_avg_le {a L R : ℕ} (U : Multiset ℕ) (ha : 1 ≤ a) (hLR : L + R + 1 = a) :
    (1 + (thresholdVal (L + 1) + thresholdVal (R + 1)) + phiMultiset (L ::ₘ R ::ₘ U)) / 2 ≤
      phiMultiset (a ::ₘ U) := by
  set B := (a ::ₘ U).sum
  have haB : a ≤ B := Multiset.le_sum_of_mem (Multiset.mem_cons_self a U)
  have hB1 : ∀ b ∈ a ::ₘ U, b ≤ B := fun b hb => Multiset.le_sum_of_mem hb
  have hB2 : ∀ b ∈ L ::ₘ R ::ₘ U, b ≤ B := by
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hb1
    · omega
    · rcases Multiset.mem_cons.mp hb1 with rfl | hbU
      · omega
      · exact hB1 b (Multiset.mem_cons_of_mem hbU)
  rw [phiMultiset_eq_phiBound hB1, phiMultiset_eq_phiBound hB2]
  set alpha := (1 + thresholdVal (L + 1) + thresholdVal (R + 1)) / 2
  suffices hgoal : 0 ≤ phiBound B (a ::ₘ U) - (alpha + (1 / 2 : ℚ) * phiBound B (L ::ₘ R ::ₘ U)) by
    dsimp only [alpha] at hgoal; linarith
  -- Expand `phiBound B (a ::ₘ U) - (1/2) * phiBound B (L ::ₘ R ::ₘ U)` as a sum over `Icc 1 B`
  have hexpand : phiBound B (a ::ₘ U) - (1 / 2 : ℚ) * phiBound B (L ::ₘ R ::ₘ U) =
      ∑ K ∈ Finset.Icc 1 B,
        dyadicStep K *
          (2 * (1 - (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K) - (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K)) := by
    unfold phiBound
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro K _; ring
  rw [show phiBound B (a ::ₘ U) - (alpha + (1 / 2 : ℚ) * phiBound B (L ::ₘ R ::ₘ U)) =
      (phiBound B (a ::ₘ U) - (1 / 2 : ℚ) * phiBound B (L ::ₘ R ::ₘ U)) - alpha by ring, hexpand]
  -- Split `Icc 1 B = Icc 1 a ∪ Ioc a B`
  have hsplit : Finset.Icc 1 B = Finset.Icc 1 a ∪ Finset.Ioc a B := by
    ext K; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a B) := by
    rw [Finset.disjoint_left]; intro K h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Upper tail `K ∈ Ioc a B`: every term is `≥ 0`
  have htail_nonneg : 0 ≤ ∑ K ∈ Finset.Ioc a B,
      dyadicStep K * (2 * (1 - (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K) - (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K)) := by
    apply Finset.sum_nonneg
    intro K hK
    have hKa : a < K := (Finset.mem_Ioc.mp hK).1
    have hCa : C_count a K = 0 := by unfold C_count; rw [if_pos hKa]
    have hCL : C_count L K = 0 := by unfold C_count; rw [if_pos (by omega)]
    have hCR : C_count R K = 0 := by unfold C_count; rw [if_pos (by omega)]
    simp only [C_sum_cons, hCa, hCL, hCR, zero_add]
    apply mul_nonneg (le_of_lt (dyadicStep_pos K))
    have hpow : (1 / 2 : ℚ) ^ C_sum U K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- Main part `K ∈ Icc 1 a`: rewrite using `T(a + 1) + ∑ w(K) * δ(K) * Δ(K)`!
  have hmain : ∑ K ∈ Finset.Icc 1 a,
      dyadicStep K * (2 * (1 - (1 / 2 : ℚ) ^ C_sum (a ::ₘ U) K) - (1 - (1 / 2 : ℚ) ^ C_sum (L ::ₘ R ::ₘ U) K)) =
      thresholdVal (a + 1) +
        ∑ K ∈ Finset.Icc 1 a, ((1 / 2 : ℚ) ^ C_sum U K) * (dyadicStep K * deltaBlock a L R K) := by
    rw [thresholdVal_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro K _
    simp only [C_sum_cons, deltaBlock, pow_add]
    ring
  rw [hmain]
  -- Apply discrete Abel summation by parts on `range a` (`i ↦ K = i + 1`)!
  let u : ℕ → ℚ := fun i => (1 / 2 : ℚ) ^ C_sum U (i + 1)
  let g : ℕ → ℚ := fun i => dyadicStep (i + 1) * deltaBlock a L R (i + 1)
  have hreindex : ∑ K ∈ Finset.Icc 1 a, ((1 / 2 : ℚ) ^ C_sum U K) * (dyadicStep K * deltaBlock a L R K) =
      ∑ i ∈ Finset.range a, u i * g i := by
    refine Finset.sum_bij (fun K _ => K - 1) ?_ ?_ ?_ ?_
    · intro K hK; simp only [Finset.mem_Icc, Finset.mem_range] at hK ⊢; omega
    · intro K₁ h₁ K₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro K hK
      simp only [Finset.mem_Icc] at hK
      dsimp only [u, g]; rw [show K - 1 + 1 = K by omega]
  rw [hreindex]
  have hu0 : 0 ≤ u 0 := by dsimp only [u]; positivity
  have humono : ∀ i, i + 1 < a → u i ≤ u (i + 1) := by
    intro i _
    dsimp only [u]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (C_sum_antitone U (by omega) (by omega))
  have hsuf : ∀ k, k < a → -(thresholdVal (a + 1) - alpha) ≤ ∑ i ∈ Finset.Ico k a, g i := by
    intro k hk
    have hshift : ∑ i ∈ Finset.Ico k a, g i =
        ∑ K ∈ Finset.Icc (k + 1) a, dyadicStep K * deltaBlock a L R K := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro K hK; simp only [Finset.mem_Icc] at hK
        exact ⟨K - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; rfl
    rw [hshift]
    have hL4 := lemma4_tail_sum_nonneg ha hLR (t := k + 1) (by omega) (by omega)
    dsimp only [alpha]
    linarith
  have habel := abel_suffix_lower_bound a u g (-(thresholdVal (a + 1) - alpha)) hu0 humono hsuf
  rw [if_neg (by omega)] at habel
  have hT_ge_alpha : 0 ≤ thresholdVal (a + 1) - alpha := by
    have hsub := thresholdVal_add_le (x := L + 1) (y := R + 1) (by omega) (by omega)
    rw [show (L + 1) + (R + 1) = a + 1 by omega] at hsub
    dsimp only [alpha]; linarith
  have hua_le1 : u (a - 1) ≤ 1 := by
    dsimp only [u]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hmul_ge : -(thresholdVal (a + 1) - alpha) ≤ u (a - 1) * (-(thresholdVal (a + 1) - alpha)) := by
    nlinarith
  linarith

/-- **Full Multiset Bellman Upper Bound (with empty interval):**
For every split `L + R + 1 = a` inside `S = a ::ₘ U`,
`bellmanF (Φ(L ::ₘ R ::ₘ U)) (T(L + 1) + T(R + 1)) ≤ Φ(a ::ₘ U)`. -/
lemma phiMultiset_bellman_upper {a L R : ℕ} (U : Multiset ℕ) (ha : 1 ≤ a) (hLR : L + R + 1 = a) :
    bellmanF (phiMultiset (L ::ₘ R ::ₘ U)) (thresholdVal (L + 1) + thresholdVal (R + 1)) ≤
      phiMultiset (a ::ₘ U) := by
  rw [bellmanF_le_iff]
  refine ⟨phiMultiset_split_le U hLR, ?_, ?_⟩
  · -- Condition (iii): `T(L+1) + T(R+1) ≤ Φ(a ::ₘ U)`
    have hV1 : thresholdVal (L + 1) + thresholdVal (R + 1) ≤ 2 * thresholdVal (a + 1) - 1 := by
      have h := thresholdVal_add_le (x := L + 1) (y := R + 1) (by omega) (by omega)
      rwa [show (L + 1) + (R + 1) = a + 1 by omega] at h
    have hmono := phiMultiset_mono_subset (a := a) U
    by_cases ha1 : a = 1
    · subst ha1
      have hL0 : L = 0 := by omega
      have hR0 : R = 0 := by omega
      subst hL0; subst hR0
      simp only [zero_add, thresholdVal_one, add_zero]
      exact phiMultiset_nonneg _
    · have hmg := phiMultiset_singleton_margin (a := a) (by omega)
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ a := by positivity
      linarith
  · -- Condition (i): `(1 + Φ(S') + V1) / 2 ≤ Φ(S)`
    have havg := phiMultiset_avg_le U ha hLR
    linarith

/-- **Full Multiset Bellman Upper Bound (nonempty intervals, `Φ_ne(S) = Φ(S) - (1/2)^{S.sum}`):**
Whenever `(a ::ₘ U).sum ≥ 2` and `L + R + 1 = a`,
`bellmanF (Φ_ne(L ::ₘ R ::ₘ U)) (T(L + 1) + T(R + 1)) ≤ Φ_ne(a ::ₘ U)`. -/
lemma phiMultiset_ne_bellman_upper {a L R : ℕ} (U : Multiset ℕ) (ha : 1 ≤ a)
    (hLR : L + R + 1 = a) (hsum : 2 ≤ (a ::ₘ U).sum) :
    bellmanF (phiMultiset (L ::ₘ R ::ₘ U) - (1 / 2 : ℚ) ^ (L ::ₘ R ::ₘ U).sum)
        (thresholdVal (L + 1) + thresholdVal (R + 1)) ≤
      phiMultiset (a ::ₘ U) - (1 / 2 : ℚ) ^ (a ::ₘ U).sum := by
  have hsum_drop : (a ::ₘ U).sum = (L ::ₘ R ::ₘ U).sum + 1 := by
    simp only [Multiset.sum_cons]; omega
  rw [bellmanF_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Condition (ii'): `Φ(S') - 2^{-(σ-1)} ≤ Φ(S) - 2^{-σ}`
    have hmono := phiMultiset_split_le U hLR
    rw [hsum_drop, pow_succ]
    have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (L ::ₘ R ::ₘ U).sum := by positivity
    linarith
  · -- Condition (iii'): `T(L+1) + T(R+1) ≤ Φ(S) - 2^{-σ}`
    have hV1 : thresholdVal (L + 1) + thresholdVal (R + 1) ≤ 2 * thresholdVal (a + 1) - 1 := by
      have h := thresholdVal_add_le (x := L + 1) (y := R + 1) (by omega) (by omega)
      rwa [show (L + 1) + (R + 1) = a + 1 by omega] at h
    by_cases ha1 : a = 1
    · subst ha1
      have hL0 : L = 0 := by omega
      have hR0 : R = 0 := by omega
      subst hL0; subst hR0
      simp only [zero_add, thresholdVal_one, add_zero]
      -- `U` has sum ≥ 1, so there is `b ∈ U` with `b ≥ 1`, hence `C_sum (1 ::ₘ U) 1 ≥ 2`!
      have hUpos : 1 ≤ U.sum := by simp only [Multiset.sum_cons] at hsum; omega
      have hex : ∃ b ∈ U, 1 ≤ b := by
        by_contra hall
        push_neg at hall
        have hzero : U.sum = 0 := Multiset.sum_eq_zero (fun b hb => by have := hall b hb; omega)
        omega
      rcases hex with ⟨b, hbU, hb1⟩
      have hC1 : 2 ≤ C_sum (1 ::ₘ U) 1 := by
        have hcons : 1 ::ₘ U = 1 ::ₘ b ::ₘ (U.erase b) := by
          rw [Multiset.cons_erase hbU]
        rw [hcons, C_sum_cons, C_sum_cons]
        have h1 : C_count 1 1 = 1 := by simp [C_count]
        have hb : 1 ≤ C_count b 1 := by
          unfold C_count
          simp only [show ¬ b < 1 by omega, ↓reduceIte]
          exact Nat.le_add_left 1 _
        omega
      have hphi_ge : 3 / 4 ≤ phiMultiset (1 ::ₘ U) := by
        unfold phiMultiset phiBound
        have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (1 ::ₘ U).sum := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hle : dyadicStep 1 * (1 - (1 / 2 : ℚ) ^ C_sum (1 ::ₘ U) 1) ≤
            ∑ K ∈ Finset.Icc 1 (1 ::ₘ U).sum, dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (1 ::ₘ U) K) :=
          Finset.single_le_sum (fun K _ => mul_nonneg (le_of_lt (dyadicStep_pos K))
            (by have : (1 / 2 : ℚ) ^ C_sum (1 ::ₘ U) K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)) h1mem
        have hstep1 : dyadicStep 1 = 1 / 2 := by unfold dyadicStep; simp
        have hpow2 : (1 / 2 : ℚ) ^ C_sum (1 ::ₘ U) 1 ≤ 1 / 4 := by
          calc (1 / 2 : ℚ) ^ C_sum (1 ::ₘ U) 1 ≤ (1 / 2 : ℚ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hC1
            _ = 1 / 4 := by norm_num
        rw [hstep1] at hle
        linarith
      have hpow_sum : (1 / 2 : ℚ) ^ (1 ::ₘ U).sum ≤ 1 / 4 := by
        calc (1 / 2 : ℚ) ^ (1 ::ₘ U).sum ≤ (1 / 2 : ℚ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum
          _ = 1 / 4 := by norm_num
      linarith
    · have hmg := phiMultiset_singleton_margin (a := a) (by omega)
      have hmono := phiMultiset_mono_subset (a := a) U
      have hpow_le : (1 / 2 : ℚ) ^ (a ::ₘ U).sum ≤ (1 / 2 : ℚ) ^ a :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Multiset.le_sum_of_mem (Multiset.mem_cons_self a U))
      linarith
  · -- Condition (i'): exact cancellation of `(1/2)^σ`!
    have havg := phiMultiset_avg_le U ha hLR
    rw [hsum_drop, pow_succ]
    linarith

end Lemma5AndBellman

end LittlestoneIntervals
