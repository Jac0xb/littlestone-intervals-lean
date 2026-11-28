module

public import LittlestoneIntervals.Bellman
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Block-Interval Reduction and Complete Proofs of Theorems 2, 3, and 4

Proves:
- Exact reduction of pre-positive interval states to the block-length list/multiset game
  (`blockIntervals L` and `blockIntervalsNE L`).
- Strong induction on `L.sum` establishing:
  `minimaxVal (blockIntervals L) = phiMultiset (L : Multiset ℕ)` and
  `minimaxVal (blockIntervalsNE L) = phiMultiset (L : Multiset ℕ) - (1 / 2) ^ L.sum` (`L.sum ≥ 1`).
- Exported Theorems 2, 3, and 4:
  `minimaxVal_intervalsWithEmpty`, `minimaxVal_intervalsNonEmpty`, and `intervals_calibration_five`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace LittlestoneIntervals

section BlockIntervals

private lemma list_sum_eq_fin_sum : ∀ L : List ℕ, L.sum = ∑ k : Fin L.length, L.get k
  | [] => by simp
  | a :: t => by
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [list_sum_eq_fin_sum t]
    rfl

private lemma list_cons_eraseIdx_perm : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
    List.Perm (L[i] :: L.eraseIdx i) L
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: t, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap _ _ _).trans ((list_cons_eraseIdx_perm t i (by simpa using hi)).cons a)

/-- Domain of a pre-positive interval state with remaining unlabelled contiguous blocks of lengths
listed in `L`: a point is a pair `⟨i, x⟩` where `i : Fin L.length` selects the block and
`x : Fin (L.get i)` selects the position inside block `i`. -/
abbrev BlockPt (L : List ℕ) := Σ i : Fin L.length, Fin (L.get i)

/-- Contiguous interval inside a single block of `L` (or the empty set). -/
def isBlockInterval (L : List ℕ) (h : Finset (BlockPt L)) : Prop :=
  h = ∅ ∨
    ∃ i : Fin L.length,
      (∀ p ∈ h, p.1 = i) ∧
      ∀ a b c : Fin (L.get i),
        (⟨i, a⟩ : BlockPt L) ∈ h → (⟨i, c⟩ : BlockPt L) ∈ h → a ≤ b → b ≤ c →
          (⟨i, b⟩ : BlockPt L) ∈ h

/-- Concept class of all intervals contained inside single blocks of `L`, including `∅`. -/
noncomputable def blockIntervals (L : List ℕ) : Finset (Finset (BlockPt L)) :=
  (Finset.univ : Finset (Finset (BlockPt L))).filter (isBlockInterval L)

/-- Concept class of all nonempty intervals contained inside single blocks of `L`. -/
noncomputable def blockIntervalsNE (L : List ℕ) : Finset (Finset (BlockPt L)) :=
  (blockIntervals L).filter Finset.Nonempty

private lemma mem_blockIntervals_iff {L : List ℕ} {h : Finset (BlockPt L)} :
    h ∈ blockIntervals L ↔ isBlockInterval L h := by
  simp [blockIntervals]

private lemma mem_blockIntervalsNE_iff {L : List ℕ} {h : Finset (BlockPt L)} :
    h ∈ blockIntervalsNE L ↔ isBlockInterval L h ∧ h.Nonempty := by
  simp [blockIntervalsNE, blockIntervals]

private lemma empty_mem_blockIntervals (L : List ℕ) : (∅ : Finset (BlockPt L)) ∈ blockIntervals L :=
  mem_blockIntervals_iff.mpr (Or.inl rfl)

private lemma singleton_mem_blockIntervals (L : List ℕ) (p : BlockPt L) :
    ({p} : Finset (BlockPt L)) ∈ blockIntervals L := by
  rcases p with ⟨i, x⟩
  rw [mem_blockIntervals_iff]
  right
  refine ⟨i, fun q hq => by simp at hq; rw [hq], fun a b c ha hc hab hbc => ?_⟩
  simp only [Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, true_and] at ha hc ⊢
  have : a = b := le_antisymm hab (by rw [hc, ← ha] at hbc; exact hbc)
  rw [← this, ha]

private lemma card_blockIntervals_le_one_of_sum_zero {L : List ℕ} (h0 : L.sum = 0) :
    (blockIntervals L).card ≤ 1 := by
  have hsub : blockIntervals L ⊆ {∅} := by
    intro h hh
    rw [Finset.mem_singleton]
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨⟨i, x⟩, _⟩
    have hi : L.get i ≤ L.sum := List.le_sum_of_mem (List.get_mem L i)
    have hx := x.isLt
    omega
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma card_blockIntervalsNE_le_one_of_sum_one {L : List ℕ} (h1 : L.sum = 1) :
    (blockIntervalsNE L).card ≤ 1 := by
  have hpt_eq : ∀ p q : BlockPt L, p = q := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    have hsum_get : L.sum = ∑ k : Fin L.length, L.get k := list_sum_eq_fin_sum L
    by_cases hij : i = j
    · subst hij
      have hle : L.get i ≤ L.sum := List.le_sum_of_mem (List.get_mem L i)
      have hx := x.isLt
      have hy := y.isLt
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · exfalso
      have hi1 : 1 ≤ L.get i := by have := x.isLt; omega
      have hj1 : 1 ≤ L.get j := by have := y.isLt; omega
      have h2 : L.get i + L.get j ≤ ∑ k : Fin L.length, L.get k := by
        have hsub : ({i, j} : Finset (Fin L.length)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin L.length => L.get k) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hij] at hsum_pair
        exact hsum_pair
      omega
  have hcard : ∀ h₁ ∈ blockIntervalsNE L, ∀ h₂ ∈ blockIntervalsNE L, h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂
    rcases (mem_blockIntervalsNE_iff.mp hh₁).2 with ⟨p₁, hp₁⟩
    rcases (mem_blockIntervalsNE_iff.mp hh₂).2 with ⟨p₂, hp₂⟩
    have heq : p₁ = p₂ := hpt_eq p₁ p₂
    subst heq
    ext q
    have hq1 : q = p₁ := hpt_eq q p₁
    simp [hq1, hp₁, hp₂]
  exact Finset.card_le_one.mpr hcard

private lemma split_nonempty_blockIntervals (L : List ℕ) (p : BlockPt L) :
    (splitZero (blockIntervals L) p).Nonempty ∧ (splitOne (blockIntervals L) p).Nonempty := by
  refine ⟨⟨∅, Finset.mem_filter.mpr ⟨empty_mem_blockIntervals L, Finset.notMem_empty p⟩⟩,
          ⟨{p}, Finset.mem_filter.mpr ⟨singleton_mem_blockIntervals L p, Finset.mem_singleton_self p⟩⟩⟩

private lemma split_nonempty_blockIntervalsNE {L : List ℕ} (h2 : 2 ≤ L.sum) (p : BlockPt L) :
    (splitZero (blockIntervalsNE L) p).Nonempty ∧ (splitOne (blockIntervalsNE L) p).Nonempty := by
  have hex : ∃ q : BlockPt L, q ≠ p := by
    have hcard_univ : (Finset.univ : Finset (BlockPt L)).card = L.sum := by
      rw [Finset.card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (list_sum_eq_fin_sum L).symm
    have hgt : 1 < (Finset.univ : Finset (BlockPt L)).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨q₁, _, q₂, _, hne⟩
    by_cases h1 : q₁ = p
    · exact ⟨q₂, by rw [← h1]; exact hne.symm⟩
    · exact ⟨q₁, h1⟩
  rcases hex with ⟨q, hqp⟩
  refine ⟨⟨{q}, Finset.mem_filter.mpr ⟨mem_blockIntervalsNE_iff.mpr
            ⟨mem_blockIntervals_iff.mp (singleton_mem_blockIntervals L q), Finset.singleton_nonempty q⟩,
            by simp [hqp.symm]⟩⟩,
          ⟨{p}, Finset.mem_filter.mpr ⟨mem_blockIntervalsNE_iff.mpr
            ⟨mem_blockIntervals_iff.mp (singleton_mem_blockIntervals L p), Finset.singleton_nonempty p⟩,
            Finset.mem_singleton_self p⟩⟩⟩

/-- Every single-block interval `[l, r]` inside block `i` of `L`. -/
def mkBlockInterval (L : List ℕ) (i : Fin L.length) (l r : ℕ) : Finset (BlockPt L) :=
  (Finset.univ : Finset (Fin (L.get i))).filter (fun y => l ≤ y.val ∧ y.val ≤ r)
    |>.map ⟨fun y => ⟨i, y⟩, fun _ _ h => by simpa using h⟩

private lemma mem_mkBlockInterval_iff {L : List ℕ} {i : Fin L.length} {l r : ℕ} {q : BlockPt L} :
    q ∈ mkBlockInterval L i l r ↔ ∃ h : q.1 = i, l ≤ q.2.val ∧ q.2.val ≤ r := by
  unfold mkBlockInterval
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨rfl, hy⟩
  · rintro ⟨heq, hle⟩
    rcases q with ⟨j, y⟩; dsimp only at heq hle; subst heq; exact ⟨y, hle, rfl⟩

/-- **Exact `y = 1` Branch Reduction:**
Querying `p = ⟨i, x⟩` leaves `splitOne` isomorphic to `prodClass (thresholds x.val) (thresholds (L.get i - 1 - x.val))`,
hence `minimaxVal (splitOne (blockIntervals L) p) = T(x.val + 1) + T(L.get i - 1 - x.val + 1)`. -/
lemma minimaxVal_splitOne_blockIntervals (L : List ℕ) (p : BlockPt L) :
    minimaxVal (splitOne (blockIntervals L) p) =
      thresholdVal (p.2.val + 1) + thresholdVal (L.get p.1 - 1 - p.2.val + 1) := by
  rcases p with ⟨i, x⟩
  let a := L.get i
  let Llen := x.val
  let Rlen := a - 1 - x.val
  let emb : Fin Llen ⊕ Fin Rlen ↪ BlockPt L :=
    ⟨fun z => match z with
      | Sum.inl j => ⟨i, ⟨x.val - 1 - j.val, by omega⟩⟩
      | Sum.inr j => ⟨i, ⟨x.val + 1 + j.val, by omega⟩⟩,
     fun z₁ z₂ h => by
       cases z₁ with
       | inl j₁ =>
         cases z₂ with
         | inl j₂ =>
           simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h
           exact congrArg Sum.inl (Fin.ext (by omega))
         | inr j₂ =>
           simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h; omega
       | inr j₁ =>
         cases z₂ with
         | inl j₂ =>
           simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h; omega
         | inr j₂ =>
           simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h
           exact congrArg Sum.inr (Fin.ext (by omega))⟩
  set C1 := splitOne (blockIntervals L) ⟨i, x⟩
  let f : Finset (BlockPt L) → Finset (Fin Llen ⊕ Fin Rlen) := fun h =>
    (Finset.univ : Finset (Fin Llen ⊕ Fin Rlen)).filter (fun z => emb z ∈ h)
  have hmem1 : ∀ h, h ∈ C1 ↔
      ∃ k₁ ≤ Llen, ∃ k₂ ≤ Rlen, h = mkBlockInterval L i (x.val - k₁) (x.val + k₂) := by
    intro h
    simp only [C1, splitOne, Finset.mem_filter, mem_blockIntervals_iff]
    constructor
    · rintro ⟨hbi, hxin⟩
      rcases hbi with rfl | ⟨i', hall, hconv⟩
      · exact absurd hxin (Finset.notMem_empty _)
      · have hi' : i = i' := hall ⟨i, x⟩ hxin
        subst hi'
        set S := (Finset.univ : Finset (Fin a)).filter (fun y => (⟨i, y⟩ : BlockPt L) ∈ h)
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxin⟩
        have hSne : S.Nonempty := ⟨x, hxS⟩
        set l := S.min' hSne
        set r := S.max' hSne
        have hlx : l.val ≤ x.val := Finset.min'_le S x hxS
        have hxr : x.val ≤ r.val := Finset.le_max' S x hxS
        have hlh : (⟨i, l⟩ : BlockPt L) ∈ h := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hrh : (⟨i, r⟩ : BlockPt L) ∈ h := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        refine ⟨x.val - l.val, by omega, r.val - x.val, by omega, ?_⟩
        ext ⟨j, y⟩
        rw [mem_mkBlockInterval_iff]
        constructor
        · intro hjy
          have hji : j = i := hall ⟨j, y⟩ hjy
          subst hji
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy⟩
          have hly : l.val ≤ y.val := Finset.min'_le S y hyS
          have hyr : y.val ≤ r.val := Finset.le_max' S y hyS
          exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · rintro ⟨rfl, hlo, hhi⟩
          dsimp only at hlo hhi
          have hl_eq : x.val - (x.val - l.val) = l.val := Nat.sub_sub_self hlx
          have hr_eq : x.val + (r.val - x.val) = r.val := Nat.add_sub_of_le hxr
          rw [hl_eq] at hlo
          rw [hr_eq] at hhi
          exact hconv l y r hlh hrh hlo hhi
    · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      refine ⟨Or.inr ⟨i, ?_, ?_⟩, ?_⟩
      · intro q hq; exact (mem_mkBlockInterval_iff.mp hq).1
      · intro u v w hu hw huv hvw
        have hu' := (mem_mkBlockInterval_iff.mp hu).2
        have hw' := (mem_mkBlockInterval_iff.mp hw).2
        dsimp only at hu' hw'
        have huv' : u.val ≤ v.val := huv
        have hvw' : v.val ≤ w.val := hvw
        rw [mem_mkBlockInterval_iff]
        exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · rw [mem_mkBlockInterval_iff]; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  have hembL : ∀ j : Fin Llen, emb (Sum.inl j) = ⟨i, ⟨x.val - 1 - j.val, by omega⟩⟩ := fun _ => rfl
  have hembR : ∀ j : Fin Rlen, emb (Sum.inr j) = ⟨i, ⟨x.val + 1 + j.val, by omega⟩⟩ := fun _ => rfl
  have hf_mk : ∀ k₁ ≤ Llen, ∀ k₂ ≤ Rlen,
      f (mkBlockInterval L i (x.val - k₁) (x.val + k₂)) =
        (threshSet Llen k₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (threshSet Rlen k₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro k₁ hk₁ k₂ hk₂
    ext z
    cases z with
    | inl j =>
      simp only [f, mem_mkBlockInterval_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false, threshSet]
      have hj := j.isLt
      have h1 : (emb (Sum.inl j)).1 = i := rfl
      have h2 : (emb (Sum.inl j)).2.val = x.val - 1 - j.val := rfl
      exact ⟨fun ⟨_, h⟩ => by rw [h2] at h; omega, fun h => ⟨h1, by rw [h2]; omega, by rw [h2]; omega⟩⟩
    | inr j =>
      simp only [f, mem_mkBlockInterval_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, false_or, threshSet]
      have hj := j.isLt
      have h1 : (emb (Sum.inr j)).1 = i := rfl
      have h2 : (emb (Sum.inr j)).2.val = x.val + 1 + j.val := rfl
      exact ⟨fun ⟨_, h⟩ => by rw [h2] at h; omega, fun h => ⟨h1, by rw [h2]; omega, by rw [h2]; omega⟩⟩
  have heq_val : minimaxVal C1 =
      minimaxVal (prodClass (thresholds Llen) (thresholds Rlen)) := by
    apply minimaxVal_eq_of_splitEquiv f
    · intro h₁ hh₁ h₂ hh₂ hfeq
      rcases (hmem1 h₁).mp hh₁ with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      rcases (hmem1 h₂).mp hh₂ with ⟨k₁', hk₁', k₂', hk₂', rfl⟩
      rw [hf_mk k₁ hk₁ k₂ hk₂, hf_mk k₁' hk₁' k₂' hk₂'] at hfeq
      have hleft : threshSet Llen k₁ = threshSet Llen k₁' := by
        ext j; have hmem := Finset.ext_iff.mp hfeq (Sum.inl j); simpa using hmem
      have hright : threshSet Rlen k₂ = threshSet Rlen k₂' := by
        ext j; have hmem := Finset.ext_iff.mp hfeq (Sum.inr j); simpa using hmem
      have eq1 : k₁ = k₁' :=
        threshSet_injOn Llen (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hleft
      have eq2 : k₂ = k₂' :=
        threshSet_injOn Rlen (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hright
      rw [eq1, eq2]
    · ext g
      simp only [Finset.mem_image, mem_prodClass_iff, mem_thresholds_iff, hmem1]
      constructor
      · rintro ⟨_, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
        exact ⟨threshSet Llen k₁, ⟨k₁, hk₁, rfl⟩, threshSet Rlen k₂, ⟨k₂, hk₂, rfl⟩, hf_mk k₁ hk₁ k₂ hk₂⟩
      · rintro ⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩
        exact ⟨mkBlockInterval L i (x.val - k₁) (x.val + k₂), ⟨k₁, hk₁, k₂, hk₂, rfl⟩, hf_mk k₁ hk₁ k₂ hk₂⟩
    · intro q hq0 hq1
      have hqi : q.1 = i := by
        rcases hq1 with ⟨h, hh⟩
        rcases (hmem1 h).mp (Finset.mem_filter.mp hh).1 with ⟨k₁, _, k₂, _, rfl⟩
        exact (mem_mkBlockInterval_iff.mp (Finset.mem_filter.mp hh).2).1
      rcases q with ⟨j, y⟩; dsimp only at hqi; subst j
      have hyne : y ≠ x := by
        intro heq; subst y
        rcases hq0 with ⟨h, hh⟩
        have hh1 : h ∈ splitOne (blockIntervals L) ⟨i, x⟩ := (Finset.mem_filter.mp hh).1
        exact (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hh1).2
      have hval : ∃ z : Fin Llen ⊕ Fin Rlen, emb z = ⟨i, y⟩ := by
        by_cases hlt : y.val < x.val
        · refine ⟨Sum.inl ⟨x.val - 1 - y.val, by omega⟩, ?_⟩
          rw [hembL]; congr 1; ext; dsimp; omega
        · have hgt : x.val < y.val := by
            have : y.val ≠ x.val := fun h => hyne (Fin.ext h); omega
          refine ⟨Sum.inr ⟨y.val - (x.val + 1), by omega⟩, ?_⟩
          rw [hembR]; congr 1; ext; dsimp; omega
      rcases hval with ⟨z, hz⟩
      refine ⟨z, Or.inl ⟨?_, ?_⟩⟩
      · ext g
        simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_prodClass_iff,
          mem_thresholds_iff, hmem1]
        constructor
        · rintro ⟨_, ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, hnz⟩, rfl⟩
          refine ⟨⟨threshSet Llen k₁, ⟨k₁, hk₁, rfl⟩, threshSet Rlen k₂, ⟨k₂, hk₂, rfl⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩, ?_⟩
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, hz]
          exact hnz
        · rintro ⟨⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩, hnz⟩
          refine ⟨mkBlockInterval L i (x.val - k₁) (x.val + k₂), ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩
          rw [← hf_mk k₁ hk₁ k₂ hk₂] at hnz
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, hz] at hnz
          exact hnz
      · ext g
        simp only [Finset.mem_image, splitOne, Finset.mem_filter, mem_prodClass_iff,
          mem_thresholds_iff, hmem1]
        constructor
        · rintro ⟨_, ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, hin⟩, rfl⟩
          refine ⟨⟨threshSet Llen k₁, ⟨k₁, hk₁, rfl⟩, threshSet Rlen k₂, ⟨k₂, hk₂, rfl⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩, ?_⟩
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, hz]
          exact hin
        · rintro ⟨⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩, hin⟩
          refine ⟨mkBlockInterval L i (x.val - k₁) (x.val + k₂), ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩
          rw [← hf_mk k₁ hk₁ k₂ hk₂] at hin
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, hz] at hin
          exact hin
    · intro z _ _
      refine ⟨emb z, Or.inl ⟨?_, ?_⟩⟩
      · ext g
        simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_prodClass_iff,
          mem_thresholds_iff, hmem1]
        constructor
        · rintro ⟨_, ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, hnz⟩, rfl⟩
          refine ⟨⟨threshSet Llen k₁, ⟨k₁, hk₁, rfl⟩, threshSet Rlen k₂, ⟨k₂, hk₂, rfl⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩, ?_⟩
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hnz
        · rintro ⟨⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩, hnz⟩
          refine ⟨mkBlockInterval L i (x.val - k₁) (x.val + k₂), ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩
          rw [← hf_mk k₁ hk₁ k₂ hk₂] at hnz
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hnz
          exact hnz
      · ext g
        simp only [Finset.mem_image, splitOne, Finset.mem_filter, mem_prodClass_iff,
          mem_thresholds_iff, hmem1]
        constructor
        · rintro ⟨_, ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, hin⟩, rfl⟩
          refine ⟨⟨threshSet Llen k₁, ⟨k₁, hk₁, rfl⟩, threshSet Rlen k₂, ⟨k₂, hk₂, rfl⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩, ?_⟩
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hin
        · rintro ⟨⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩, hin⟩
          refine ⟨mkBlockInterval L i (x.val - k₁) (x.val + k₂), ⟨⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩,
            hf_mk k₁ hk₁ k₂ hk₂⟩
          rw [← hf_mk k₁ hk₁ k₂ hk₂] at hin
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hin
          exact hin
  have hne1 : (thresholds Llen).Nonempty := ⟨threshSet Llen 0, mem_thresholds_iff.mpr ⟨0, Nat.zero_le _, rfl⟩⟩
  have hne2 : (thresholds Rlen).Nonempty := ⟨threshSet Rlen 0, mem_thresholds_iff.mpr ⟨0, Nat.zero_le _, rfl⟩⟩
  rw [heq_val, minimaxVal_prodClass hne1 hne2, minimaxVal_thresholds, minimaxVal_thresholds]

lemma splitOne_blockIntervalsNE_eq (L : List ℕ) (p : BlockPt L) :
    splitOne (blockIntervalsNE L) p = splitOne (blockIntervals L) p := by
  ext h
  simp only [splitOne, Finset.mem_filter, mem_blockIntervalsNE_iff, mem_blockIntervals_iff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ⟨p, h2⟩⟩, h2⟩⟩

/-- Updated block list `L'` after querying `p = ⟨i, x⟩` and receiving `y = 0`:
`L' = x.val :: (L.get i - 1 - x.val) :: L.eraseIdx i`. -/
def splitBlockList (L : List ℕ) (p : BlockPt L) : List ℕ :=
  p.2.val :: (L.get p.1 - 1 - p.2.val) :: L.eraseIdx p.1.val

private lemma splitBlockList_multiset (L : List ℕ) (p : BlockPt L) :
    ((L.get p.1) ::ₘ ((L.eraseIdx p.1.val) : Multiset ℕ)) = (L : Multiset ℕ) ∧
    (splitBlockList L p : Multiset ℕ) =
      p.2.val ::ₘ (L.get p.1 - 1 - p.2.val) ::ₘ (L.eraseIdx p.1.val : Multiset ℕ) := by
  refine ⟨?_, rfl⟩
  have hperm : List.Perm (L.get p.1 :: L.eraseIdx p.1.val) L := by
    have hmem : L[p.1.val] = L.get p.1 := rfl
    rw [← hmem]
    exact list_cons_eraseIdx_perm L p.1.val p.1.isLt
  exact Quotient.sound hperm

private lemma splitBlockList_sum (L : List ℕ) (p : BlockPt L) :
    (splitBlockList L p).sum + 1 = L.sum := by
  have ⟨h1, h2⟩ := splitBlockList_multiset L p
  have hs1 : (L : Multiset ℕ).sum = L.sum := Multiset.sum_coe L
  have hs2 : (splitBlockList L p : Multiset ℕ).sum = (splitBlockList L p).sum := Multiset.sum_coe _
  rw [← hs1, ← h1, Multiset.sum_cons, ← hs2, h2, Multiset.sum_cons, Multiset.sum_cons]
  have hx := p.2.isLt
  omega

/-- Embedding `BlockPt (splitBlockList L p) ↪ BlockPt L` whose image is precisely `{r | r ≠ p}`. -/
private def splitBlockEmb (L : List ℕ) (p : BlockPt L) :
    BlockPt (splitBlockList L p) ↪ BlockPt L :=
  ⟨fun
    | ⟨⟨0, _⟩, y⟩ => ⟨p.1, ⟨y.val, by
        have hlt : y.val < p.2.val := y.isLt; have := p.2.isLt; omega⟩⟩
    | ⟨⟨1, _⟩, y⟩ => ⟨p.1, ⟨p.2.val + 1 + y.val, by
        have hlt : y.val < L.get p.1 - 1 - p.2.val := y.isLt; have := p.2.isLt; omega⟩⟩
    | ⟨⟨k + 2, hk⟩, y⟩ =>
      if hlt : k < p.1.val then
        ⟨⟨k, by omega⟩, ⟨y.val, by
          have hk' : k < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hk; omega
          have hlt2 : y.val < (L.eraseIdx p.1.val)[k]'hk' := y.isLt
          have hget : (L.eraseIdx p.1.val)[k]'hk' = L[k]'(by omega) :=
            List.getElem_eraseIdx_of_lt hk' hlt
          simpa [List.get_eq_getElem, hget] using hlt2⟩⟩
      else
        ⟨⟨k + 1, by dsimp [splitBlockList] at hk; rw [List.length_eraseIdx_of_lt p.1.isLt] at hk; omega⟩,
         ⟨y.val, by
          have hk' : k < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hk; omega
          have hlt2 : y.val < (L.eraseIdx p.1.val)[k]'hk' := y.isLt
          have hlen : k + 1 < L.length := by
            dsimp [splitBlockList] at hk; rw [List.length_eraseIdx_of_lt p.1.isLt] at hk; omega
          have hget : (L.eraseIdx p.1.val)[k]'hk' = L[k + 1]'hlen :=
            List.getElem_eraseIdx_of_ge hk' (by omega)
          simpa [List.get_eq_getElem, hget] using hlt2⟩⟩,
   by
    rintro ⟨⟨i₁, hi₁⟩, y₁⟩ ⟨⟨i₂, hi₂⟩, y₂⟩ heq
    match i₁, i₂ with
    | 0, 0 =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at heq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
    | 0, 1 =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at heq
      have h1 : y₁.val < p.2.val := y₁.isLt; omega
    | 1, 0 =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at heq
      have h2 : y₂.val < p.2.val := y₂.isLt; omega
    | 1, 1 =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at heq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | 0, k₂ + 2 =>
      exfalso; have hfst := congrArg (fun z : BlockPt L => z.1.val) heq; dsimp only at hfst
      split_ifs at hfst <;> dsimp only at hfst <;> omega
    | 1, k₂ + 2 =>
      exfalso; have hfst := congrArg (fun z : BlockPt L => z.1.val) heq; dsimp only at hfst
      split_ifs at hfst <;> dsimp only at hfst <;> omega
    | k₁ + 2, 0 =>
      exfalso; have hfst := congrArg (fun z : BlockPt L => z.1.val) heq; dsimp only at hfst
      split_ifs at hfst <;> dsimp only at hfst <;> omega
    | k₁ + 2, 1 =>
      exfalso; have hfst := congrArg (fun z : BlockPt L => z.1.val) heq; dsimp only at hfst
      split_ifs at hfst <;> dsimp only at hfst <;> omega
    | k₁ + 2, k₂ + 2 =>
      have hfst := congrArg (fun z : BlockPt L => z.1.val) heq; dsimp only at hfst
      have hk_eq : k₁ = k₂ := by
        split_ifs at hfst <;> dsimp only at hfst <;> omega
      subst hk_eq
      by_cases hlt : k₁ < p.1.val
      · simp [hlt] at heq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      · simp [hlt] at heq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))⟩

private lemma splitBlockEmb_zero (L : List ℕ) (p : BlockPt L) (h0 : 0 < (splitBlockList L p).length)
    (y : Fin ((splitBlockList L p).get ⟨0, h0⟩)) :
    splitBlockEmb L p ⟨⟨0, h0⟩, y⟩ =
      ⟨p.1, ⟨y.val, by have hlt : y.val < p.2.val := y.isLt; have := p.2.isLt; omega⟩⟩ := rfl

private lemma splitBlockEmb_one (L : List ℕ) (p : BlockPt L) (h1 : 1 < (splitBlockList L p).length)
    (y : Fin ((splitBlockList L p).get ⟨1, h1⟩)) :
    splitBlockEmb L p ⟨⟨1, h1⟩, y⟩ =
      ⟨p.1, ⟨p.2.val + 1 + y.val, by have hlt : y.val < L.get p.1 - 1 - p.2.val := y.isLt; have := p.2.isLt; omega⟩⟩ := rfl

private lemma splitBlockEmb_add_two_fst (L : List ℕ) (p : BlockPt L) (k : ℕ)
    (hk : k + 2 < (splitBlockList L p).length) (y : Fin ((splitBlockList L p).get ⟨k + 2, hk⟩)) :
    (splitBlockEmb L p ⟨⟨k + 2, hk⟩, y⟩).1.val = if k < p.1.val then k else k + 1 := by
  change (if hlt : k < p.1.val then (⟨⟨k, _⟩, _⟩ : BlockPt L) else ⟨⟨k + 1, _⟩, _⟩).1.val = _
  split_ifs <;> rfl

private lemma splitBlockEmb_add_two_snd (L : List ℕ) (p : BlockPt L) (k : ℕ)
    (hk : k + 2 < (splitBlockList L p).length) (y : Fin ((splitBlockList L p).get ⟨k + 2, hk⟩)) :
    (splitBlockEmb L p ⟨⟨k + 2, hk⟩, y⟩).2.val = y.val := by
  by_cases hlt : k < p.1.val
  · have h : splitBlockEmb L p ⟨⟨k + 2, hk⟩, y⟩ =
        ⟨⟨k, by omega⟩, ⟨y.val, by
          have hk' : k < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hk; omega
          have hlt2 : y.val < (L.eraseIdx p.1.val)[k]'hk' := y.isLt
          have hget : (L.eraseIdx p.1.val)[k]'hk' = L[k]'(by omega) :=
            List.getElem_eraseIdx_of_lt hk' hlt
          simpa [List.get_eq_getElem, hget] using hlt2⟩⟩ := by
      change (if h : k < p.1.val then _ else _) = _
      simp only [hlt, ↓reduceDIte]
    rw [h]
  · have h : splitBlockEmb L p ⟨⟨k + 2, hk⟩, y⟩ =
        ⟨⟨k + 1, by dsimp [splitBlockList] at hk; rw [List.length_eraseIdx_of_lt p.1.isLt] at hk; omega⟩,
         ⟨y.val, by
          have hk' : k < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hk; omega
          have hlt2 : y.val < (L.eraseIdx p.1.val)[k]'hk' := y.isLt
          have hlen : k + 1 < L.length := by
            dsimp [splitBlockList] at hk; rw [List.length_eraseIdx_of_lt p.1.isLt] at hk; omega
          have hget : (L.eraseIdx p.1.val)[k]'hk' = L[k + 1]'hlen :=
            List.getElem_eraseIdx_of_ge hk' (by omega)
          simpa [List.get_eq_getElem, hget] using hlt2⟩⟩ := by
      change (if h : k < p.1.val then _ else _) = _
      simp only [hlt, ↓reduceDIte]
    rw [h]

private lemma splitBlockEmb_ne (L : List ℕ) (p : BlockPt L) (q : BlockPt (splitBlockList L p)) :
    splitBlockEmb L p q ≠ p := by
  rcases q with ⟨⟨idx, hidx⟩, y⟩
  match idx with
  | 0 =>
    intro heq
    rw [splitBlockEmb_zero] at heq
    have hval := congrArg (fun z : BlockPt L => z.2.val) heq
    have hy : y.val < p.2.val := y.isLt
    dsimp only at hval; omega
  | 1 =>
    intro heq
    rw [splitBlockEmb_one] at heq
    have hval := congrArg (fun z : BlockPt L => z.2.val) heq
    dsimp only at hval; omega
  | k + 2 =>
    intro heq
    have h1 := congrArg (fun z : BlockPt L => z.1.val) heq
    rw [splitBlockEmb_add_two_fst] at h1
    split_ifs at h1 <;> omega

private lemma splitBlockEmb_surj (L : List ℕ) (p : BlockPt L) {r : BlockPt L} (hr : r ≠ p) :
    ∃ q : BlockPt (splitBlockList L p), splitBlockEmb L p q = r := by
  rcases r with ⟨j, y⟩
  by_cases hji : j = p.1
  · subst hji
    have hyne : y.val ≠ p.2.val := fun h => hr (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
    by_cases hlt : y.val < p.2.val
    · have h0 : 0 < (splitBlockList L p).length := by simp [splitBlockList]
      refine ⟨⟨⟨0, h0⟩, ⟨y.val, hlt⟩⟩, ?_⟩
      rw [splitBlockEmb_zero]
    · have h1 : 1 < (splitBlockList L p).length := by simp [splitBlockList]
      refine ⟨⟨⟨1, h1⟩, ⟨y.val - (p.2.val + 1), by
        change y.val - (p.2.val + 1) < L.get p.1 - 1 - p.2.val; have := y.isLt; omega⟩⟩, ?_⟩
      rw [splitBlockEmb_one]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
  · have hjne : j.val ≠ p.1.val := fun h => hji (Fin.ext h)
    by_cases hlt : j.val < p.1.val
    · have hklen : j.val + 2 < (splitBlockList L p).length := by
        dsimp [splitBlockList]; rw [List.length_eraseIdx_of_lt p.1.isLt]; have := j.isLt; omega
      have hget : (splitBlockList L p).get ⟨j.val + 2, hklen⟩ = L.get j := by
        have hk' : j.val < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hklen; omega
        change (L.eraseIdx p.1.val)[j.val]'hk' = L.get j
        simpa [List.get_eq_getElem] using List.getElem_eraseIdx_of_lt hk' hlt
      refine ⟨⟨⟨j.val + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩, ?_⟩
      have h1 : (splitBlockEmb L p ⟨⟨j.val + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩).1 = j := by
        apply Fin.ext
        rw [splitBlockEmb_add_two_fst]
        simp only [hlt, ↓reduceIte]
      have h2 : (splitBlockEmb L p ⟨⟨j.val + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩).2.val = y.val :=
        splitBlockEmb_add_two_snd L p j.val hklen _
      exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg L.get h1)).mpr h2)
    · have hgt : p.1.val < j.val := by omega
      have hklen : (j.val - 1) + 2 < (splitBlockList L p).length := by
        dsimp [splitBlockList]; rw [List.length_eraseIdx_of_lt p.1.isLt]; have := j.isLt; omega
      have hget : (splitBlockList L p).get ⟨(j.val - 1) + 2, hklen⟩ = L.get j := by
        have hk' : j.val - 1 < (L.eraseIdx p.1.val).length := by dsimp [splitBlockList] at hklen; omega
        change (L.eraseIdx p.1.val)[j.val - 1]'hk' = L.get j
        have h1 := List.getElem_eraseIdx_of_ge hk' (by omega)
        have hj1 : j.val - 1 + 1 = j.val := by omega
        simpa [List.get_eq_getElem, hj1] using h1
      refine ⟨⟨⟨(j.val - 1) + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩, ?_⟩
      have h1 : (splitBlockEmb L p ⟨⟨(j.val - 1) + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩).1 = j := by
        apply Fin.ext
        rw [splitBlockEmb_add_two_fst]
        simp only [show ¬ (j.val - 1 < p.1.val) by omega, ↓reduceIte]
        omega
      have h2 : (splitBlockEmb L p ⟨⟨(j.val - 1) + 2, hklen⟩, ⟨y.val, by rw [hget]; exact y.isLt⟩⟩).2.val = y.val :=
        splitBlockEmb_add_two_snd L p (j.val - 1) hklen _
      exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg L.get h1)).mpr h2)

/-- Block-interval preservation under `splitBlockEmb L p`. -/
private lemma isBlockInterval_map_splitBlockEmb (L : List ℕ) (p : BlockPt L)
    (h : Finset (BlockPt (splitBlockList L p))) :
    isBlockInterval L (h.map (splitBlockEmb L p)) ↔ isBlockInterval (splitBlockList L p) h := by
  by_cases hempty : h = ∅
  · subst hempty; simp [isBlockInterval]
  · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨q₀, hq₀⟩
    constructor
    · intro hbi
      rcases hbi with h0 | ⟨i₀, hall, hconv⟩
      · exact absurd (Finset.map_eq_empty.mp h0) hempty
      · right
        -- Show every `q ∈ h` has `q.1 = q₀.1`!
        have hsame : ∀ q ∈ h, q.1 = q₀.1 := by
          intro q hq
          have h1 : (splitBlockEmb L p q).1 = i₀ := hall _ (Finset.mem_map_of_mem _ hq)
          have h2 : (splitBlockEmb L p q₀).1 = i₀ := hall _ (Finset.mem_map_of_mem _ hq₀)
          rcases q with ⟨⟨idx, hidx⟩, y⟩
          rcases q₀ with ⟨⟨idx₀, hidx₀⟩, y₀⟩
          match idx, idx₀ with
          | 0, 0 => rfl
          | 1, 1 => rfl
          | 0, 1 =>
            exfalso
            have hi₀ : i₀ = p.1 := by rw [splitBlockEmb_zero] at h1; exact h1.symm
            subst hi₀
            have hy : y.val < p.2.val := y.isLt
            have hy₀ : y₀.val < L.get p.1 - 1 - p.2.val := y₀.isLt
            have hmemA : (⟨p.1, ⟨y.val, by have := p.2.isLt; omega⟩⟩ : BlockPt L) ∈ h.map (splitBlockEmb L p) := by
              rw [← splitBlockEmb_zero L p hidx y]; exact Finset.mem_map_of_mem (splitBlockEmb L p) hq
            have hmemC : (⟨p.1, ⟨p.2.val + 1 + y₀.val, by have := p.2.isLt; omega⟩⟩ : BlockPt L) ∈ h.map (splitBlockEmb L p) := by
              rw [← splitBlockEmb_one L p hidx₀ y₀]; exact Finset.mem_map_of_mem (splitBlockEmb L p) hq₀
            have hp_mem : p ∈ h.map (splitBlockEmb L p) :=
              hconv _ p.2 _ hmemA hmemC
                (Fin.le_def.mpr (by change y.val ≤ p.2.val; omega))
                (Fin.le_def.mpr (by change p.2.val ≤ p.2.val + 1 + y₀.val; omega))
            rcases Finset.mem_map.mp hp_mem with ⟨r, _, hr⟩
            exact splitBlockEmb_ne L p r hr
          | 1, 0 =>
            exfalso
            have hi₀ : i₀ = p.1 := by rw [splitBlockEmb_one] at h1; exact h1.symm
            subst hi₀
            have hy₀ : y₀.val < p.2.val := y₀.isLt
            have hy : y.val < L.get p.1 - 1 - p.2.val := y.isLt
            have hmemA : (⟨p.1, ⟨y₀.val, by have := p.2.isLt; omega⟩⟩ : BlockPt L) ∈ h.map (splitBlockEmb L p) := by
              rw [← splitBlockEmb_zero L p hidx₀ y₀]; exact Finset.mem_map_of_mem (splitBlockEmb L p) hq₀
            have hmemC : (⟨p.1, ⟨p.2.val + 1 + y.val, by have := p.2.isLt; omega⟩⟩ : BlockPt L) ∈ h.map (splitBlockEmb L p) := by
              rw [← splitBlockEmb_one L p hidx y]; exact Finset.mem_map_of_mem (splitBlockEmb L p) hq
            have hp_mem : p ∈ h.map (splitBlockEmb L p) :=
              hconv _ p.2 _ hmemA hmemC
                (Fin.le_def.mpr (by change y₀.val ≤ p.2.val; omega))
                (Fin.le_def.mpr (by change p.2.val ≤ p.2.val + 1 + y.val; omega))
            rcases Finset.mem_map.mp hp_mem with ⟨r, _, hr⟩
            exact splitBlockEmb_ne L p r hr
          | 0, k₀ + 2 =>
            exfalso
            have heq := congrArg Fin.val (h1.trans h2.symm)
            rw [splitBlockEmb_zero, splitBlockEmb_add_two_fst] at heq
            dsimp only at heq; split_ifs at heq <;> omega
          | 1, k₀ + 2 =>
            exfalso
            have heq := congrArg Fin.val (h1.trans h2.symm)
            rw [splitBlockEmb_one, splitBlockEmb_add_two_fst] at heq
            dsimp only at heq; split_ifs at heq <;> omega
          | k + 2, 0 =>
            exfalso
            have heq := congrArg Fin.val (h1.trans h2.symm)
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_zero] at heq
            dsimp only at heq; split_ifs at heq <;> omega
          | k + 2, 1 =>
            exfalso
            have heq := congrArg Fin.val (h1.trans h2.symm)
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_one] at heq
            dsimp only at heq; split_ifs at heq <;> omega
          | k + 2, k₀ + 2 =>
            have heq := congrArg Fin.val (h1.trans h2.symm)
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_add_two_fst] at heq
            have hkk : k = k₀ := by split_ifs at heq <;> omega
            exact Fin.ext (by dsimp only; omega)
        refine ⟨q₀.1, hsame, fun a b c ha hc hab hbc => ?_⟩
        -- Map `a, b, c` through `splitBlockEmb L p`, apply `hconv`, pull back by injectivity!
        have hmem_a := Finset.mem_map_of_mem (splitBlockEmb L p) ha
        have hmem_c := Finset.mem_map_of_mem (splitBlockEmb L p) hc
        have h1a : (splitBlockEmb L p ⟨q₀.1, a⟩).1 = i₀ := hall _ hmem_a
        have h1b : (splitBlockEmb L p ⟨q₀.1, b⟩).1 = (splitBlockEmb L p ⟨q₀.1, a⟩).1 := by
          rcases q₀ with ⟨⟨idx₀, hidx₀⟩, _⟩
          match idx₀ with
          | 0 => rfl
          | 1 => rfl
          | k₀ + 2 =>
            apply Fin.ext
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_add_two_fst]
        have h1c : (splitBlockEmb L p ⟨q₀.1, c⟩).1 = (splitBlockEmb L p ⟨q₀.1, a⟩).1 := by
          rcases q₀ with ⟨⟨idx₀, hidx₀⟩, _⟩
          match idx₀ with
          | 0 => rfl
          | 1 => rfl
          | k₀ + 2 =>
            apply Fin.ext
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_add_two_fst]
        have hord_ab : (splitBlockEmb L p ⟨q₀.1, a⟩).2.val ≤ (splitBlockEmb L p ⟨q₀.1, b⟩).2.val := by
          rcases q₀ with ⟨⟨idx₀, hidx₀⟩, _⟩
          match idx₀ with
          | 0 => exact hab
          | 1 => rw [splitBlockEmb_one, splitBlockEmb_one]; dsimp only; have : a.val ≤ b.val := hab; omega
          | k₀ + 2 => rw [splitBlockEmb_add_two_snd, splitBlockEmb_add_two_snd]; exact hab
        have hord_bc : (splitBlockEmb L p ⟨q₀.1, b⟩).2.val ≤ (splitBlockEmb L p ⟨q₀.1, c⟩).2.val := by
          rcases q₀ with ⟨⟨idx₀, hidx₀⟩, _⟩
          match idx₀ with
          | 0 => exact hbc
          | 1 => rw [splitBlockEmb_one, splitBlockEmb_one]; dsimp only; have : b.val ≤ c.val := hbc; omega
          | k₀ + 2 => rw [splitBlockEmb_add_two_snd, splitBlockEmb_add_two_snd]; exact hbc
        -- Apply `hconv` at `i₀`
        rcases eqA : splitBlockEmb L p ⟨q₀.1, a⟩ with ⟨ia, ya⟩
        rcases eqB : splitBlockEmb L p ⟨q₀.1, b⟩ with ⟨ib, yb⟩
        rcases eqC : splitBlockEmb L p ⟨q₀.1, c⟩ with ⟨ic, yc⟩
        rw [eqA] at h1a h1b h1c hmem_a hord_ab
        rw [eqB] at h1b hord_ab hord_bc
        rw [eqC] at h1c hmem_c hord_bc
        dsimp only at h1a h1b h1c hord_ab hord_bc
        subst ib; subst ic; subst ia
        have hb_map : (⟨i₀, yb⟩ : BlockPt L) ∈ h.map (splitBlockEmb L p) :=
          hconv ya yb yc hmem_a hmem_c (Fin.mk_le_mk.mpr hord_ab) (Fin.mk_le_mk.mpr hord_bc)
        rw [← eqB] at hb_map
        exact (Finset.mem_map' (splitBlockEmb L p)).mp hb_map
    · intro hbi
      rcases hbi with h0 | ⟨idx₀, hall, hconv⟩
      · exact absurd h0 hempty
      · right
        have hq₀_idx : q₀.1 = idx₀ := hall q₀ hq₀
        let target : Fin L.length := (splitBlockEmb L p q₀).1
        have hfst_eq : ∀ y : Fin ((splitBlockList L p).get idx₀),
            (splitBlockEmb L p ⟨idx₀, y⟩).1 = target := by
          intro y
          dsimp only [target]
          rcases q₀ with ⟨j₀, y₀⟩
          dsimp only at hq₀_idx; subst j₀
          rcases idx₀ with ⟨idx, hidx⟩
          match idx with
          | 0 => rfl
          | 1 => rfl
          | k + 2 =>
            apply Fin.ext
            rw [splitBlockEmb_add_two_fst, splitBlockEmb_add_two_fst]
        refine ⟨target, ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_map.mp hr with ⟨q, hq, rfl⟩
          have hqidx : q.1 = idx₀ := hall q hq
          rcases q with ⟨j, y⟩; dsimp only at hqidx; subst j
          exact hfst_eq y
        · intro a b c ha hc hab hbc
          rcases Finset.mem_map.mp ha with ⟨⟨ja, ya⟩, hqa, hea⟩
          rcases Finset.mem_map.mp hc with ⟨⟨jc, yc⟩, hqc, hec⟩
          have hja : ja = idx₀ := hall _ hqa
          have hjc : jc = idx₀ := hall _ hqc
          subst ja; subst jc
          -- Find `yb : Fin ((splitBlockList L p).get idx₀)` with `splitBlockEmb L p ⟨idx₀, yb⟩ = ⟨target, b⟩`!
          have hb_ne : (⟨target, b⟩ : BlockPt L) ≠ p := by
            rcases idx₀ with ⟨idx, hidx⟩
            match idx with
            | 0 =>
              have hcval : c.val = yc.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) hec
                rw [splitBlockEmb_zero] at this; exact this.symm
              have hylt : yc.val < p.2.val := yc.isLt
              intro heq
              have hbval := congrArg (fun z : BlockPt L => z.2.val) heq
              have : b.val ≤ c.val := hbc
              dsimp only at hbval; omega
            | 1 =>
              have haval : a.val = p.2.val + 1 + ya.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) hea
                rw [splitBlockEmb_one] at this; exact this.symm
              intro heq
              have hbval := congrArg (fun z : BlockPt L => z.2.val) heq
              have : a.val ≤ b.val := hab
              dsimp only at hbval; omega
            | k + 2 =>
              intro heq
              have h1 := congrArg (fun z : BlockPt L => z.1.val) heq
              have ht := congrArg Fin.val (hfst_eq ya)
              dsimp only at h1
              rw [← ht, splitBlockEmb_add_two_fst] at h1
              split_ifs at h1 <;> omega
          rcases splitBlockEmb_surj L p hb_ne with ⟨⟨jb, yb⟩, heb⟩
          -- Show `jb = idx₀` and `ya ≤ yb ≤ yc`!
          have hjb : jb = idx₀ := by
            have h1 : (splitBlockEmb L p ⟨jb, yb⟩).1 = (splitBlockEmb L p ⟨idx₀, ya⟩).1 := by
              rw [heb, hea]
            rcases idx₀ with ⟨idx, hidx⟩
            rcases jb with ⟨jidx, hjidx⟩
            match jidx, idx with
            | 0, 0 => rfl
            | 1, 1 => rfl
            | 0, 1 =>
              exfalso
              have hbval : b.val = yb.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) heb
                rw [splitBlockEmb_zero] at this; exact this.symm
              have haval : a.val = p.2.val + 1 + ya.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) hea
                rw [splitBlockEmb_one] at this; exact this.symm
              have hylt : yb.val < p.2.val := yb.isLt
              have : a.val ≤ b.val := hab
              omega
            | 1, 0 =>
              exfalso
              have hbval : b.val = p.2.val + 1 + yb.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) heb
                rw [splitBlockEmb_one] at this; exact this.symm
              have hcval : c.val = yc.val := by
                have := congrArg (fun z : BlockPt L => z.2.val) hec
                rw [splitBlockEmb_zero] at this; exact this.symm
              have hylt : yc.val < p.2.val := yc.isLt
              have : b.val ≤ c.val := hbc
              omega
            | 0, k + 2 =>
              exfalso; have hv := congrArg Fin.val h1
              rw [splitBlockEmb_zero, splitBlockEmb_add_two_fst] at hv
              dsimp only at hv; split_ifs at hv <;> omega
            | 1, k + 2 =>
              exfalso; have hv := congrArg Fin.val h1
              rw [splitBlockEmb_one, splitBlockEmb_add_two_fst] at hv
              dsimp only at hv; split_ifs at hv <;> omega
            | k + 2, 0 =>
              exfalso; have hv := congrArg Fin.val h1
              rw [splitBlockEmb_add_two_fst, splitBlockEmb_zero] at hv
              dsimp only at hv; split_ifs at hv <;> omega
            | k + 2, 1 =>
              exfalso; have hv := congrArg Fin.val h1
              rw [splitBlockEmb_add_two_fst, splitBlockEmb_one] at hv
              dsimp only at hv; split_ifs at hv <;> omega
            | k₁ + 2, k₂ + 2 =>
              have hv := congrArg Fin.val h1
              rw [splitBlockEmb_add_two_fst, splitBlockEmb_add_two_fst] at hv
              have hkk : k₁ = k₂ := by split_ifs at hv <;> omega
              exact Fin.ext (by dsimp only; omega)
          subst jb
          have hyab : ya ≤ yb := by
            have h1 : a.val ≤ b.val := hab
            have hva := congrArg (fun z : BlockPt L => z.2.val) hea
            have hvb := congrArg (fun z : BlockPt L => z.2.val) heb
            rcases idx₀ with ⟨idx, hidx⟩
            match idx with
            | 0 => rw [splitBlockEmb_zero] at hva hvb; dsimp only at hva hvb; exact Fin.mk_le_mk.mpr (by omega)
            | 1 => rw [splitBlockEmb_one] at hva hvb; dsimp only at hva hvb; exact Fin.mk_le_mk.mpr (by omega)
            | k + 2 =>
              rw [splitBlockEmb_add_two_snd] at hva hvb
              dsimp only at hva hvb; exact Fin.mk_le_mk.mpr (by omega)
          have hybc : yb ≤ yc := by
            have h1 : b.val ≤ c.val := hbc
            have hvb := congrArg (fun z : BlockPt L => z.2.val) heb
            have hvc := congrArg (fun z : BlockPt L => z.2.val) hec
            rcases idx₀ with ⟨idx, hidx⟩
            match idx with
            | 0 => rw [splitBlockEmb_zero] at hvb hvc; dsimp only at hvb hvc; exact Fin.mk_le_mk.mpr (by omega)
            | 1 => rw [splitBlockEmb_one] at hvb hvc; dsimp only at hvb hvc; exact Fin.mk_le_mk.mpr (by omega)
            | k + 2 =>
              rw [splitBlockEmb_add_two_snd] at hvb hvc
              dsimp only at hvb hvc; exact Fin.mk_le_mk.mpr (by omega)
          have hqb : (⟨idx₀, yb⟩ : BlockPt (splitBlockList L p)) ∈ h := hconv ya yb yc hqa hqc hyab hybc
          rw [← heb]
          exact Finset.mem_map_of_mem (splitBlockEmb L p) hqb

/-- **Exact `y = 0` Branch Reduction (with empty interval):**
`minimaxVal (splitZero (blockIntervals L) p) = minimaxVal (blockIntervals (splitBlockList L p))`. -/
lemma minimaxVal_splitZero_blockIntervals (L : List ℕ) (p : BlockPt L) :
    minimaxVal (splitZero (blockIntervals L) p) = minimaxVal (blockIntervals (splitBlockList L p)) := by
  let emb := splitBlockEmb L p
  let f : Finset (BlockPt (splitBlockList L p)) → Finset (BlockPt L) := fun h => h.map emb
  symm
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ _ h₂ _ heq
    exact Finset.map_injective emb heq
  · ext g
    simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervals_iff, f]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, ?_⟩
      intro hp
      rcases Finset.mem_map.mp hp with ⟨q, _, hq⟩
      exact splitBlockEmb_ne L p q hq
    · rintro ⟨hgbi, hgp⟩
      let h : Finset (BlockPt (splitBlockList L p)) :=
        (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun q => emb q ∈ g)
      have hmap : h.map emb = g := by
        ext r
        simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hqg, rfl⟩; exact hqg
        · intro hrg
          have hrne : r ≠ p := fun heq => hgp (heq ▸ hrg)
          rcases splitBlockEmb_surj L p hrne with ⟨q, rfl⟩
          exact ⟨q, hrg, rfl⟩
      exact ⟨h, (isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hmap⟩
  · intro q _ _
    refine ⟨emb q, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervals_iff, f]
      constructor
      · rintro ⟨h, ⟨hh, hnq⟩, rfl⟩
        refine ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, ?_⟩, ?_⟩
        · intro hp; rcases Finset.mem_map.mp hp with ⟨r, _, hr⟩; exact splitBlockEmb_ne L p r hr
        · intro hmq; exact hnq ((Finset.mem_map' emb).mp hmq)
      · rintro ⟨⟨hgbi, hgp⟩, hng⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun r => emb r ∈ g)
        have hmap : h.map emb = g := by
          ext r; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hr => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩; exact ⟨u, hr, rfl⟩⟩
        refine ⟨h, ⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hng
    · ext g
      simp only [Finset.mem_image, splitOne, splitZero, Finset.mem_filter, mem_blockIntervals_iff, f]
      constructor
      · rintro ⟨h, ⟨hh, hq⟩, rfl⟩
        refine ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, ?_⟩, Finset.mem_map_of_mem emb hq⟩
        intro hp; rcases Finset.mem_map.mp hp with ⟨r, _, hr⟩; exact splitBlockEmb_ne L p r hr
      · rintro ⟨⟨hgbi, hgp⟩, hmg⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun r => emb r ∈ g)
        have hmap : h.map emb = g := by
          ext r; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hr => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩; exact ⟨u, hr, rfl⟩⟩
        refine ⟨h, ⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmg
  · intro r _ hr1
    have hrne : r ≠ p := by
      intro heq; subst heq
      rcases hr1 with ⟨g, hg⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp hg).2
    rcases splitBlockEmb_surj L p hrne with ⟨q, rfl⟩
    refine ⟨q, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervals_iff, f]
      constructor
      · rintro ⟨h, ⟨hh, hnq⟩, rfl⟩
        refine ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, ?_⟩, ?_⟩
        · intro hp; rcases Finset.mem_map.mp hp with ⟨u, _, hu⟩; exact splitBlockEmb_ne L p u hu
        · intro hmq; exact hnq ((Finset.mem_map' emb).mp hmq)
      · rintro ⟨⟨hgbi, hgp⟩, hng⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun u => emb u ∈ g)
        have hmap : h.map emb = g := by
          ext u; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hu => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩; exact ⟨v, hu, rfl⟩⟩
        refine ⟨h, ⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hng
    · ext g
      simp only [Finset.mem_image, splitOne, splitZero, Finset.mem_filter, mem_blockIntervals_iff, f]
      constructor
      · rintro ⟨h, ⟨hh, hq⟩, rfl⟩
        refine ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, ?_⟩, Finset.mem_map_of_mem emb hq⟩
        intro hp; rcases Finset.mem_map.mp hp with ⟨u, _, hu⟩; exact splitBlockEmb_ne L p u hu
      · rintro ⟨⟨hgbi, hgp⟩, hmg⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun u => emb u ∈ g)
        have hmap : h.map emb = g := by
          ext u; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hu => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩; exact ⟨v, hu, rfl⟩⟩
        refine ⟨h, ⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmg

/-- **Exact `y = 0` Branch Reduction (nonempty intervals):**
`minimaxVal (splitZero (blockIntervalsNE L) p) = minimaxVal (blockIntervalsNE (splitBlockList L p))`. -/
lemma minimaxVal_splitZero_blockIntervalsNE (L : List ℕ) (p : BlockPt L) :
    minimaxVal (splitZero (blockIntervalsNE L) p) = minimaxVal (blockIntervalsNE (splitBlockList L p)) := by
  let emb := splitBlockEmb L p
  let f : Finset (BlockPt (splitBlockList L p)) → Finset (BlockPt L) := fun h => h.map emb
  symm
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ _ h₂ _ heq; exact Finset.map_injective emb heq
  · ext g
    simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervalsNE_iff, f]
    constructor
    · rintro ⟨h, ⟨hh, hne⟩, rfl⟩
      refine ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, hne.map⟩, ?_⟩
      intro hp; rcases Finset.mem_map.mp hp with ⟨q, _, hq⟩; exact splitBlockEmb_ne L p q hq
    · rintro ⟨⟨hgbi, hgne⟩, hgp⟩
      let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun q => emb q ∈ g)
      have hmap : h.map emb = g := by
        ext r; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hr => by
          rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩; exact ⟨u, hr, rfl⟩⟩
      have hhne : h.Nonempty := by
        rcases hgne with ⟨r, hr⟩
        rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩
        exact ⟨u, by simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr⟩
      exact ⟨h, ⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hhne⟩, hmap⟩
  · intro q _ _
    refine ⟨emb q, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervalsNE_iff, f]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hnq⟩, rfl⟩
        refine ⟨⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, hne.map⟩, ?_⟩, ?_⟩
        · intro hp; rcases Finset.mem_map.mp hp with ⟨r, _, hr⟩; exact splitBlockEmb_ne L p r hr
        · intro hmq; exact hnq ((Finset.mem_map' emb).mp hmq)
      · rintro ⟨⟨⟨hgbi, hgne⟩, hgp⟩, hng⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun r => emb r ∈ g)
        have hmap : h.map emb = g := by
          ext r; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hr => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩; exact ⟨u, hr, rfl⟩⟩
        have hhne : h.Nonempty := by
          rcases hgne with ⟨r, hr⟩
          rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩
          exact ⟨u, by simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr⟩
        refine ⟨h, ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hhne⟩, ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hng
    · ext g
      simp only [Finset.mem_image, splitOne, splitZero, Finset.mem_filter, mem_blockIntervalsNE_iff, f]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, hne.map⟩, ?_⟩, Finset.mem_map_of_mem emb hq⟩
        intro hp; rcases Finset.mem_map.mp hp with ⟨r, _, hr⟩; exact splitBlockEmb_ne L p r hr
      · rintro ⟨⟨⟨hgbi, hgne⟩, hgp⟩, hmg⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun r => emb r ∈ g)
        have hmap : h.map emb = g := by
          ext r; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hr => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩; exact ⟨u, hr, rfl⟩⟩
        have hhne : h.Nonempty := by
          rcases hgne with ⟨r, hr⟩
          rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hr)) with ⟨u, rfl⟩
          exact ⟨u, by simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr⟩
        refine ⟨h, ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hhne⟩, ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmg
  · intro r _ hr1
    have hrne : r ≠ p := by
      intro heq; subst heq
      rcases hr1 with ⟨g, hg⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp hg).2
    rcases splitBlockEmb_surj L p hrne with ⟨q, rfl⟩
    refine ⟨q, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, mem_blockIntervalsNE_iff, f]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hnq⟩, rfl⟩
        refine ⟨⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, hne.map⟩, ?_⟩, ?_⟩
        · intro hp; rcases Finset.mem_map.mp hp with ⟨u, _, hu⟩; exact splitBlockEmb_ne L p u hu
        · intro hmq; exact hnq ((Finset.mem_map' emb).mp hmq)
      · rintro ⟨⟨⟨hgbi, hgne⟩, hgp⟩, hng⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun u => emb u ∈ g)
        have hmap : h.map emb = g := by
          ext u; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hu => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩; exact ⟨v, hu, rfl⟩⟩
        have hhne : h.Nonempty := by
          rcases hgne with ⟨u, hu⟩
          rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩
          exact ⟨v, by simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu⟩
        refine ⟨h, ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hhne⟩, ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hng
    · ext g
      simp only [Finset.mem_image, splitOne, splitZero, Finset.mem_filter, mem_blockIntervalsNE_iff, f]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mpr hh, hne.map⟩, ?_⟩, Finset.mem_map_of_mem emb hq⟩
        intro hp; rcases Finset.mem_map.mp hp with ⟨u, _, hu⟩; exact splitBlockEmb_ne L p u hu
      · rintro ⟨⟨⟨hgbi, hgne⟩, hgp⟩, hmg⟩
        let h := (Finset.univ : Finset (BlockPt (splitBlockList L p))).filter (fun u => emb u ∈ g)
        have hmap : h.map emb = g := by
          ext u; simp only [Finset.mem_map, h, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨v, hv, he⟩ => he ▸ hv, fun hu => by
            rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩; exact ⟨v, hu, rfl⟩⟩
        have hhne : h.Nonempty := by
          rcases hgne with ⟨u, hu⟩
          rcases splitBlockEmb_surj L p (fun he => hgp (he ▸ hu)) with ⟨v, rfl⟩
          exact ⟨v, by simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu⟩
        refine ⟨h, ⟨⟨(isBlockInterval_map_splitBlockEmb L p h).mp (hmap.symm ▸ hgbi), hhne⟩, ?_⟩, hmap⟩
        simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmg

/-- Helper: every list `L` with `L.sum ≥ 1` has a maximum-element index `i*` with `L.get i* ≥ 1`. -/
private lemma exists_max_block {L : List ℕ} (hpos : 1 ≤ L.sum) :
    ∃ i : Fin L.length, 1 ≤ L.get i ∧ ∀ b ∈ (L.eraseIdx i.val : Multiset ℕ), b ≤ L.get i := by
  have hne : (Finset.univ : Finset (Fin L.length)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlen : L.length = 0 := by
      by_contra h0
      have : (⟨0, by omega⟩ : Fin L.length) ∈ (Finset.univ : Finset (Fin L.length)) := Finset.mem_univ _
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hL; simp at hpos
  rcases Finset.exists_max_image Finset.univ (fun i : Fin L.length => L.get i) hne with ⟨i, _, himax⟩
  have hi1 : 1 ≤ L.get i := by
    by_contra h0
    have hzero : L.sum = 0 := by
      rw [list_sum_eq_fin_sum L]
      apply Finset.sum_eq_zero
      intro j _
      have := himax j (Finset.mem_univ j)
      omega
    omega
  refine ⟨i, hi1, ?_⟩
  intro b hb
  have hbL : b ∈ L := List.mem_of_mem_eraseIdx hb
  rcases List.mem_iff_get.mp hbL with ⟨j, rfl⟩
  exact himax j (Finset.mem_univ j)

/-- **Master Multiset Theorem (with empty interval):**
For every list `L : List ℕ`, `minimaxVal (blockIntervals L) = phiMultiset (L : Multiset ℕ)`. -/
lemma minimaxVal_blockIntervals :
    ∀ n : ℕ, ∀ L : List ℕ, L.sum = n →
      minimaxVal (blockIntervals L) = phiMultiset (L : Multiset ℕ) := by
  intro n
  induction n with
  | zero =>
    intro L h0
    rw [minimaxVal_of_card_le_one (card_blockIntervals_le_one_of_sum_zero h0)]
    have hzero : ∀ a ∈ (L : Multiset ℕ), a = 0 := by
      intro a ha
      have : a ≤ L.sum := List.le_sum_of_mem ha
      omega
    rw [phiMultiset_eq_phiBound (B := 0) (fun a ha => by rw [hzero a ha])]
    simp [phiBound]
  | succ n ih =>
    intro L hsum
    apply le_antisymm
    · -- Upper bound via Bellman inequality `phiMultiset_bellman_upper`!
      rw [minimaxVal_le_iff (phiMultiset_nonneg _)]
      intro p _ _
      rw [minimaxVal_splitZero_blockIntervals, minimaxVal_splitOne_blockIntervals]
      have hdrop := splitBlockList_sum L p
      rw [ih (splitBlockList L p) (by omega)]
      have ⟨hL_eq, hL'_eq⟩ := splitBlockList_multiset L p
      rw [← hL_eq, hL'_eq]
      exact phiMultiset_bellman_upper (L.eraseIdx p.1.val : Multiset ℕ)
        (by have := p.2.isLt; omega) (by have := p.2.isLt; omega)
    · -- Lower bound via querying the `pow2Split` point of a maximum-length block `i*`!
      rcases exists_max_block (by omega : 1 ≤ L.sum) with ⟨i, hi1, himax⟩
      set a := L.get i
      set Lstar := (pow2Split a).1
      set Rstar := (pow2Split a).2
      have hLR := pow2Split_sum hi1
      let p : BlockPt L := ⟨i, ⟨Lstar, by omega⟩⟩
      have hsp := split_nonempty_blockIntervals L p
      have hstep := le_minimaxVal_of_split p hsp.1 hsp.2
      rw [minimaxVal_splitZero_blockIntervals, minimaxVal_splitOne_blockIntervals] at hstep
      have hdrop := splitBlockList_sum L p
      rw [ih (splitBlockList L p) (by omega)] at hstep
      have ⟨hL_eq, hL'_eq⟩ := splitBlockList_multiset L p
      have hR_eq : L.get p.1 - 1 - p.2.val = Rstar := by change a - 1 - Lstar = Rstar; omega
      have hL_pt : p.2.val = Lstar := rfl
      rw [hL'_eq, hR_eq, hL_pt] at hstep
      have hV1 := pow2Split_threshold_eq hi1
      have hrec := phiMultiset_max_pow2Split hi1 himax
      rw [hL_eq] at hrec
      have havg := avg_le_bellmanF (phiMultiset (Lstar ::ₘ Rstar ::ₘ (L.eraseIdx i.val : Multiset ℕ)))
        (thresholdVal (Lstar + 1) + thresholdVal (Rstar + 1))
      linarith

/-- **Master Multiset Theorem (nonempty intervals):**
For every list `L : List ℕ` with `1 ≤ L.sum`,
`minimaxVal (blockIntervalsNE L) = phiMultiset (L : Multiset ℕ) - (1 / 2 : ℚ) ^ L.sum`. -/
lemma minimaxVal_blockIntervalsNE :
    ∀ n : ℕ, ∀ L : List ℕ, L.sum = n + 1 →
      minimaxVal (blockIntervalsNE L) = phiMultiset (L : Multiset ℕ) - (1 / 2 : ℚ) ^ L.sum := by
  intro n
  induction n with
  | zero =>
    intro L h1
    rw [minimaxVal_of_card_le_one (card_blockIntervalsNE_le_one_of_sum_one h1)]
    -- When `L.sum = 1`, `(L : Multiset ℕ)` has a single `1` and remaining `0`s, so `phiMultiset = 1/2`!
    rcases exists_max_block (by omega : 1 ≤ L.sum) with ⟨i, hi1, _⟩
    have hget : L.get i = 1 := by
      have : L.get i ≤ L.sum := List.le_sum_of_mem (List.get_mem L i)
      omega
    have hzero : ∀ b ∈ (L.eraseIdx i.val : Multiset ℕ), b = 0 := by
      intro b hb
      have hperm : List.Perm (L.get i :: L.eraseIdx i.val) L := by
        have hmem : L[i.val] = L.get i := rfl; rw [← hmem]; exact list_cons_eraseIdx_perm L i.val i.isLt
      have hsum_er : (L.eraseIdx i.val).sum = 0 := by
        have := hperm.sum_eq; rw [List.sum_cons, hget] at this; omega
      have : b ≤ (L.eraseIdx i.val).sum := List.le_sum_of_mem hb
      omega
    have hphi : phiMultiset (L : Multiset ℕ) = 1 / 2 := by
      rw [phiMultiset_eq_phiBound (B := 1) (fun a ha => by have := List.le_sum_of_mem ha; omega)]
      unfold phiBound
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hC1 : C_sum (L : Multiset ℕ) 1 = 1 := by
        have hperm : ((L.get i) ::ₘ (L.eraseIdx i.val : Multiset ℕ)) = (L : Multiset ℕ) := by
          have hmem : L[i.val] = L.get i := rfl
          exact Quotient.sound (by rw [← hmem]; exact list_cons_eraseIdx_perm L i.val i.isLt)
        rw [← hperm, C_sum_cons, hget]
        have her : C_sum (L.eraseIdx i.val : Multiset ℕ) 1 = 0 :=
          C_sum_eq_zero_of_gt (fun b hb => by rw [hzero b hb]; omega)
        rw [her, add_zero]
        simp [C_count]
      rw [hC1]
      unfold dyadicStep
      simp
      norm_num
    rw [hphi, h1]
    norm_num
  | succ n ih =>
    intro L hsum
    have hne_nonneg : 0 ≤ phiMultiset (L : Multiset ℕ) - (1 / 2 : ℚ) ^ L.sum := by
      rcases exists_max_block (by omega : 1 ≤ L.sum) with ⟨i, hi1, _⟩
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (L : Multiset ℕ).sum :=
        Finset.mem_Icc.mpr ⟨le_rfl, by rw [Multiset.sum_coe]; omega⟩
      have hC1 : 1 ≤ C_sum (L : Multiset ℕ) 1 := by
        have hperm : ((L.get i) ::ₘ (L.eraseIdx i.val : Multiset ℕ)) = (L : Multiset ℕ) := by
          have hmem : L[i.val] = L.get i := rfl
          exact Quotient.sound (by rw [← hmem]; exact list_cons_eraseIdx_perm L i.val i.isLt)
        rw [← hperm, C_sum_cons]
        have : 1 ≤ C_count (L.get i) 1 := by
          unfold C_count
          simp only [show ¬ L.get i < 1 by omega, ↓reduceIte]
          exact Nat.le_add_left 1 _
        omega
      have hphi_ge : 1 / 2 ≤ phiMultiset (L : Multiset ℕ) := by
        unfold phiMultiset phiBound
        have hle := Finset.single_le_sum
          (f := fun K => dyadicStep K * (1 - (1 / 2 : ℚ) ^ C_sum (L : Multiset ℕ) K))
          (fun K _ => mul_nonneg (le_of_lt (dyadicStep_pos K))
            (by have : (1 / 2 : ℚ) ^ C_sum (L : Multiset ℕ) K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith))
          h1mem
        have hstep1 : dyadicStep 1 = 1 / 2 := by unfold dyadicStep; simp
        have hpow1 : (1 / 2 : ℚ) ^ C_sum (L : Multiset ℕ) 1 ≤ 1 / 2 := by
          calc (1 / 2 : ℚ) ^ C_sum (L : Multiset ℕ) 1 ≤ (1 / 2 : ℚ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hC1
            _ = 1 / 2 := by norm_num
        rw [hstep1] at hle
        linarith
      have hpow_le : (1 / 2 : ℚ) ^ L.sum ≤ 1 / 2 := by
        calc (1 / 2 : ℚ) ^ L.sum ≤ (1 / 2 : ℚ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      linarith
    apply le_antisymm
    · rw [minimaxVal_le_iff hne_nonneg]
      intro p _ _
      rw [minimaxVal_splitZero_blockIntervalsNE, splitOne_blockIntervalsNE_eq,
          minimaxVal_splitOne_blockIntervals]
      have hdrop := splitBlockList_sum L p
      rw [ih (splitBlockList L p) (by omega)]
      have ⟨hL_eq, hL'_eq⟩ := splitBlockList_multiset L p
      have hs1 : (L : Multiset ℕ).sum = L.sum := Multiset.sum_coe L
      have hs2 : (splitBlockList L p : Multiset ℕ).sum = (splitBlockList L p).sum := Multiset.sum_coe _
      rw [← hs1, ← hs2, ← hL_eq, hL'_eq]
      exact phiMultiset_ne_bellman_upper (L.eraseIdx p.1.val : Multiset ℕ)
        (by have := p.2.isLt; omega) (by have := p.2.isLt; omega) (by rw [hL_eq, hs1]; omega)
    · rcases exists_max_block (by omega : 1 ≤ L.sum) with ⟨i, hi1, himax⟩
      set a := L.get i
      set Lstar := (pow2Split a).1
      set Rstar := (pow2Split a).2
      have hLR := pow2Split_sum hi1
      let p : BlockPt L := ⟨i, ⟨Lstar, by omega⟩⟩
      have hsp := split_nonempty_blockIntervalsNE (by omega) p
      have hstep := le_minimaxVal_of_split p hsp.1 hsp.2
      rw [minimaxVal_splitZero_blockIntervalsNE, splitOne_blockIntervalsNE_eq,
          minimaxVal_splitOne_blockIntervals] at hstep
      have hdrop := splitBlockList_sum L p
      rw [ih (splitBlockList L p) (by omega)] at hstep
      have ⟨hL_eq, hL'_eq⟩ := splitBlockList_multiset L p
      have hR_eq : L.get p.1 - 1 - p.2.val = Rstar := by change a - 1 - Lstar = Rstar; omega
      have hL_pt : p.2.val = Lstar := rfl
      rw [hL'_eq, hR_eq, hL_pt] at hstep
      have hV1 := pow2Split_threshold_eq hi1
      have hrec := phiMultiset_max_pow2Split hi1 himax
      rw [hL_eq] at hrec
      have hpow_step : (1 / 2 : ℚ) ^ L.sum = (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (splitBlockList L p).sum := by
        rw [← hdrop, pow_succ']
      have havg := avg_le_bellmanF
        (phiMultiset (Lstar ::ₘ Rstar ::ₘ (L.eraseIdx i.val : Multiset ℕ)) - (1 / 2 : ℚ) ^ (splitBlockList L p).sum)
        (thresholdVal (Lstar + 1) + thresholdVal (Rstar + 1))
      linarith

/-- Equivalence between `intervalsWithEmpty m` on `Fin m` and `blockIntervals [m]` on `BlockPt [m]`. -/
private lemma minimaxVal_intervalsWithEmpty_eq_block (m : ℕ) :
    minimaxVal (intervalsWithEmpty m) = minimaxVal (blockIntervals [m]) := by
  let e : Fin m ≃ BlockPt [m] :=
    { toFun := fun x => ⟨⟨0, by simp⟩, x⟩
      invFun := fun p => match p with | ⟨⟨0, _⟩, x⟩ => x
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨0, _⟩, _⟩ => rfl }
  let f : Finset (Fin m) → Finset (BlockPt [m]) := fun h => h.map e.toEmbedding
  have hbi_iff : ∀ h : Finset (Fin m), isBlockInterval [m] (f h) ↔ isInterval h := by
    intro h
    constructor
    · intro hbi a b c ha hc hab hbc
      rcases hbi with h0 | ⟨i₀, _, hconv⟩
      · have : h = ∅ := Finset.map_eq_empty.mp h0
        subst this; exact absurd ha (Finset.notMem_empty _)
      · have hi₀ : i₀ = ⟨0, by simp⟩ := Fin.ext (by dsimp only; have : i₀.val < 1 := i₀.isLt; omega)
        subst hi₀
        have hma : (⟨⟨0, by simp⟩, a⟩ : BlockPt [m]) ∈ f h := Finset.mem_map_of_mem e.toEmbedding ha
        have hmc : (⟨⟨0, by simp⟩, c⟩ : BlockPt [m]) ∈ f h := Finset.mem_map_of_mem e.toEmbedding hc
        exact (Finset.mem_map' e.toEmbedding).mp (hconv a b c hma hmc hab hbc)
    · intro hint
      right
      refine ⟨⟨0, by simp⟩, fun ⟨⟨0, _⟩, _⟩ _ => rfl, fun a b c ha hc hab hbc => ?_⟩
      exact Finset.mem_map_of_mem e.toEmbedding
        (hint a b c ((Finset.mem_map' e.toEmbedding).mp ha) ((Finset.mem_map' e.toEmbedding).mp hc) hab hbc)
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ _ h₂ _ heq; exact Finset.map_injective e.toEmbedding heq
  · ext g
    simp only [Finset.mem_image, intervalsWithEmpty, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_blockIntervals_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact (hbi_iff h).mpr hh
    · intro hg
      refine ⟨g.map e.symm.toEmbedding, ?_, ?_⟩
      · rw [← hbi_iff]
        have hback : f (g.map e.symm.toEmbedding) = g := by
          ext p; simp [f, Finset.mem_map]
        rwa [hback]
      · ext p; simp [f, Finset.mem_map]
  · intro x _ _
    refine ⟨e x, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, intervalsWithEmpty, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_blockIntervals_iff]
      constructor
      · rintro ⟨h, ⟨hh, hnx⟩, rfl⟩
        exact ⟨(hbi_iff h).mpr hh, fun hm => hnx ((Finset.mem_map' e.toEmbedding).mp hm)⟩
      · rintro ⟨hg, hng⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext p; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨(hbi_iff _).mp (hback.symm ▸ hg), ?_⟩, hback⟩
        intro hm; exact hng (by rw [← hback]; exact Finset.mem_map_of_mem e.toEmbedding hm)
    · ext g
      simp only [Finset.mem_image, splitOne, intervalsWithEmpty, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_blockIntervals_iff]
      constructor
      · rintro ⟨h, ⟨hh, hmx⟩, rfl⟩
        exact ⟨(hbi_iff h).mpr hh, Finset.mem_map_of_mem e.toEmbedding hmx⟩
      · rintro ⟨hg, hmg⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext p; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨(hbi_iff _).mp (hback.symm ▸ hg), ?_⟩, hback⟩
        exact (Finset.mem_map' e.toEmbedding).mp (by change e.toEmbedding x ∈ f (g.map e.symm.toEmbedding); rw [hback]; exact hmg)
  · intro p _ _
    refine ⟨e.symm p, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, intervalsWithEmpty, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_blockIntervals_iff]
      constructor
      · rintro ⟨h, ⟨hh, hnx⟩, rfl⟩
        exact ⟨(hbi_iff h).mpr hh, fun hm => hnx (by
          have : e (e.symm p) = p := e.apply_symm_apply p
          rw [← this] at hm; exact (Finset.mem_map' e.toEmbedding).mp hm)⟩
      · rintro ⟨hg, hng⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext q; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨(hbi_iff _).mp (hback.symm ▸ hg), ?_⟩, hback⟩
        intro hm
        have hm' : e (e.symm p) ∈ f (g.map e.symm.toEmbedding) := Finset.mem_map_of_mem e.toEmbedding hm
        rw [hback, e.apply_symm_apply] at hm'; exact hng hm'
    · ext g
      simp only [Finset.mem_image, splitOne, intervalsWithEmpty, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_blockIntervals_iff]
      constructor
      · rintro ⟨h, ⟨hh, hmx⟩, rfl⟩
        have hm' : e (e.symm p) ∈ f h := Finset.mem_map_of_mem e.toEmbedding hmx
        rw [e.apply_symm_apply] at hm'
        exact ⟨(hbi_iff h).mpr hh, hm'⟩
      · rintro ⟨hg, hmg⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext q; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨(hbi_iff _).mp (hback.symm ▸ hg), ?_⟩, hback⟩
        have hm' : e (e.symm p) ∈ f (g.map e.symm.toEmbedding) := by simpa [hback] using hmg
        exact (Finset.mem_map' e.toEmbedding).mp hm'

/-- Equivalence between `intervalsNonEmpty m` on `Fin m` and `blockIntervalsNE [m]` on `BlockPt [m]`. -/
private lemma minimaxVal_intervalsNonEmpty_eq_block (m : ℕ) :
    minimaxVal (intervalsNonEmpty m) = minimaxVal (blockIntervalsNE [m]) := by
  let e : Fin m ≃ BlockPt [m] :=
    { toFun := fun x => ⟨⟨0, by simp⟩, x⟩
      invFun := fun p => match p with | ⟨⟨0, _⟩, x⟩ => x
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨0, _⟩, _⟩ => rfl }
  let f : Finset (Fin m) → Finset (BlockPt [m]) := fun h => h.map e.toEmbedding
  have hbi_iff : ∀ h : Finset (Fin m), isBlockInterval [m] (f h) ↔ isInterval h := by
    intro h
    constructor
    · intro hbi a b c ha hc hab hbc
      rcases hbi with h0 | ⟨i₀, _, hconv⟩
      · have : h = ∅ := Finset.map_eq_empty.mp h0
        subst this; exact absurd ha (Finset.notMem_empty _)
      · have hi₀ : i₀ = ⟨0, by simp⟩ := Fin.ext (by dsimp only; have : i₀.val < 1 := i₀.isLt; omega)
        subst hi₀
        have hma : (⟨⟨0, by simp⟩, a⟩ : BlockPt [m]) ∈ f h := Finset.mem_map_of_mem e.toEmbedding ha
        have hmc : (⟨⟨0, by simp⟩, c⟩ : BlockPt [m]) ∈ f h := Finset.mem_map_of_mem e.toEmbedding hc
        exact (Finset.mem_map' e.toEmbedding).mp (hconv a b c hma hmc hab hbc)
    · intro hint
      right
      refine ⟨⟨0, by simp⟩, fun ⟨⟨0, _⟩, _⟩ _ => rfl, fun a b c ha hc hab hbc => ?_⟩
      exact Finset.mem_map_of_mem e.toEmbedding
        (hint a b c ((Finset.mem_map' e.toEmbedding).mp ha) ((Finset.mem_map' e.toEmbedding).mp hc) hab hbc)
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ _ h₂ _ heq; exact Finset.map_injective e.toEmbedding heq
  · ext g
    simp only [Finset.mem_image, intervalsNonEmpty, intervalsWithEmpty, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_blockIntervalsNE_iff]
    constructor
    · rintro ⟨h, ⟨hh, hne⟩, rfl⟩; exact ⟨(hbi_iff h).mpr hh, hne.map⟩
    · rintro ⟨hg, hgne⟩
      have hback : f (g.map e.symm.toEmbedding) = g := by ext p; simp [f, Finset.mem_map]
      exact ⟨g.map e.symm.toEmbedding, ⟨(hbi_iff _).mp (hback.symm ▸ hg), hgne.map⟩, hback⟩
  · intro x _ _
    refine ⟨e x, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, intervalsNonEmpty, intervalsWithEmpty, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_blockIntervalsNE_iff]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hnx⟩, rfl⟩
        exact ⟨⟨(hbi_iff h).mpr hh, hne.map⟩, fun hm => hnx ((Finset.mem_map' e.toEmbedding).mp hm)⟩
      · rintro ⟨⟨hg, hgne⟩, hng⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext p; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨⟨(hbi_iff _).mp (hback.symm ▸ hg), hgne.map⟩, ?_⟩, hback⟩
        intro hm; exact hng (by rw [← hback]; exact Finset.mem_map_of_mem e.toEmbedding hm)
    · ext g
      simp only [Finset.mem_image, splitOne, intervalsNonEmpty, intervalsWithEmpty, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_blockIntervalsNE_iff]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hmx⟩, rfl⟩
        exact ⟨⟨(hbi_iff h).mpr hh, hne.map⟩, Finset.mem_map_of_mem e.toEmbedding hmx⟩
      · rintro ⟨⟨hg, hgne⟩, hmg⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext p; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨⟨(hbi_iff _).mp (hback.symm ▸ hg), hgne.map⟩, ?_⟩, hback⟩
        exact (Finset.mem_map' e.toEmbedding).mp (by change e.toEmbedding x ∈ f (g.map e.symm.toEmbedding); rw [hback]; exact hmg)
  · intro p _ _
    refine ⟨e.symm p, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, intervalsNonEmpty, intervalsWithEmpty, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_blockIntervalsNE_iff]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hnx⟩, rfl⟩
        exact ⟨⟨(hbi_iff h).mpr hh, hne.map⟩, fun hm => hnx (by
          have : e (e.symm p) = p := e.apply_symm_apply p
          rw [← this] at hm; exact (Finset.mem_map' e.toEmbedding).mp hm)⟩
      · rintro ⟨⟨hg, hgne⟩, hng⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext q; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨⟨(hbi_iff _).mp (hback.symm ▸ hg), hgne.map⟩, ?_⟩, hback⟩
        intro hm
        have hm' : e (e.symm p) ∈ f (g.map e.symm.toEmbedding) := Finset.mem_map_of_mem e.toEmbedding hm
        rw [hback, e.apply_symm_apply] at hm'; exact hng hm'
    · ext g
      simp only [Finset.mem_image, splitOne, intervalsNonEmpty, intervalsWithEmpty, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_blockIntervalsNE_iff]
      constructor
      · rintro ⟨h, ⟨⟨hh, hne⟩, hmx⟩, rfl⟩
        have hm' : e (e.symm p) ∈ f h := Finset.mem_map_of_mem e.toEmbedding hmx
        rw [e.apply_symm_apply] at hm'
        exact ⟨⟨(hbi_iff h).mpr hh, hne.map⟩, hm'⟩
      · rintro ⟨⟨hg, hgne⟩, hmg⟩
        have hback : f (g.map e.symm.toEmbedding) = g := by ext q; simp [f, Finset.mem_map]
        refine ⟨g.map e.symm.toEmbedding, ⟨⟨(hbi_iff _).mp (hback.symm ▸ hg), hgne.map⟩, ?_⟩, hback⟩
        have hm' : e (e.symm p) ∈ f (g.map e.symm.toEmbedding) := by simpa [hback] using hmg
        exact (Finset.mem_map' e.toEmbedding).mp hm'

end BlockIntervals

/-! ### Exported Theorems 2, 3, and 4 -/

/-- **Theorem 2 (Daga–Ramu Conjecture, with empty interval):** Exact randomized Littlestone
dimension of all discrete intervals `I_m` on `{1, ..., m}` for every `m ≥ 1`. -/
theorem minimaxVal_intervalsWithEmpty (m : ℕ) (hm : 1 ≤ m) :
    minimaxVal (intervalsWithEmpty m) = closedForm m := by
  rw [minimaxVal_intervalsWithEmpty_eq_block m, minimaxVal_blockIntervals m [m] (by simp)]
  exact phiMultiset_singleton_eq_closedForm hm

/-- **Theorem 3 (Daga–Ramu Conjecture, nonempty intervals):** Exact randomized Littlestone
dimension of all nonempty discrete intervals `I_m^{ne}` on `{1, ..., m}` for every `m ≥ 1`. -/
theorem minimaxVal_intervalsNonEmpty (m : ℕ) (hm : 1 ≤ m) :
    minimaxVal (intervalsNonEmpty m) = closedForm m - (1 / 2 : ℚ) ^ m := by
  rw [minimaxVal_intervalsNonEmpty_eq_block m,
      minimaxVal_blockIntervalsNE (m - 1) [m] (by simp; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero]
  change phiMultiset {m} - (1 / 2 : ℚ) ^ m = closedForm m - (1 / 2 : ℚ) ^ m
  rw [phiMultiset_singleton_eq_closedForm hm]

/-- **Theorem 4 (Calibration at `m = 5`):** Verifies exact values `63/32` (with empty interval,
strictly exceeding the midpoint split `61/32`) and `31/16` (nonempty intervals). -/
theorem intervals_calibration_five :
    minimaxVal (intervalsWithEmpty 5) = 63 / 32 ∧
    minimaxVal (intervalsNonEmpty 5) = 31 / 16 := by
  have hcf5 : closedForm 5 = 63 / 32 := by
    unfold closedForm
    dsimp only
    have hlog6 : Nat.log 2 6 = 2 := by decide
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    change (Nat.log 2 6 : ℚ) + ((6 - 2 ^ Nat.log 2 6 : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.log 2 6 + 1) -
      2 * ∑ q ∈ Finset.Icc 1 (Nat.log 2 6),
        ((1 / 2 : ℚ) ^ (6 / 2 ^ (q - 1))) * (1 - ((6 % 2 ^ (q - 1) : ℕ) : ℚ) / (2 : ℚ) ^ q) = 63 / 32
    rw [hlog6, hIcc]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [minimaxVal_intervalsWithEmpty 5 (by omega), hcf5]
  · rw [minimaxVal_intervalsNonEmpty 5 (by omega), hcf5]; norm_num

end LittlestoneIntervals
