module

public import LittlestoneIntervals.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Minimax Game Framework, Product Additivity (Lemma 1), and Thresholds (Lemma 2)

Proves:
- Basic properties of `bellmanF` and `minimaxVal` (including split-equivalence invariance).
- Lemma 1: Disjoint-domain product additivity `minimaxVal (prodClass C₁ C₂) = minimaxVal C₁ + minimaxVal C₂`.
- Lemma 2: Step-sum identity, concavity/subadditivity, dyadic equality, and `minimaxVal_thresholds`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace LittlestoneIntervals

section GameBasics

lemma bellmanF_comm (u v : ℚ) : bellmanF u v = bellmanF v u := by
  unfold bellmanF
  rw [max_comm u v]
  ring_nf

lemma bellmanF_mono {u₁ u₂ v₁ v₂ : ℚ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    bellmanF u₁ v₁ ≤ bellmanF u₂ v₂ := by
  unfold bellmanF
  apply max_le_max
  · exact max_le_max hu hv
  · linarith

lemma bellmanF_add (u v c : ℚ) : bellmanF (u + c) (v + c) = bellmanF u v + c := by
  unfold bellmanF
  have havg : (1 + (u + c) + (v + c)) / 2 = (1 + u + v) / 2 + c := by ring
  rw [havg, max_add_add_right, max_add_add_right]

lemma bellmanF_nonneg {u v : ℚ} (hu : 0 ≤ u) : 0 ≤ bellmanF u v := by
  unfold bellmanF
  exact le_trans hu (le_trans (le_max_left u v) (le_max_left _ _))

lemma le_bellmanF_left (u v : ℚ) : u ≤ bellmanF u v :=
  le_trans (le_max_left u v) (le_max_left _ _)

lemma le_bellmanF_right (u v : ℚ) : v ≤ bellmanF u v :=
  le_trans (le_max_right u v) (le_max_left _ _)

lemma avg_le_bellmanF (u v : ℚ) : (1 + u + v) / 2 ≤ bellmanF u v :=
  le_max_right _ _

lemma bellmanF_le_iff {u v c : ℚ} :
    bellmanF u v ≤ c ↔ u ≤ c ∧ v ≤ c ∧ (1 + u + v) / 2 ≤ c := by
  unfold bellmanF
  rw [max_le_iff, max_le_iff, and_assoc]

lemma fold_max_le_iff {α : Type*} (s : Finset α) (b c : ℚ) (f : α → ℚ) :
    s.fold max b f ≤ c ↔ b ≤ c ∧ ∀ x ∈ s, f x ≤ c := by
  exact Finset.fold_op_rel_iff_and (r := fun c y => y ≤ c) (fun {_ _ _} => max_le_iff)

lemma le_fold_max_iff {α : Type*} (s : Finset α) (b c : ℚ) (f : α → ℚ) :
    c ≤ s.fold max b f ↔ c ≤ b ∨ ∃ x ∈ s, c ≤ f x := by
  exact Finset.fold_op_rel_iff_or (r := fun c y => c ≤ y) (fun {_ _ _} => le_max_iff)

lemma minimaxVal_nonneg {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Finset X)) :
    0 ≤ minimaxVal C := by
  rw [minimaxVal]
  split_ifs
  · exact le_rfl
  · rw [le_fold_max_iff]
    left
    exact le_rfl

lemma minimaxVal_of_card_le_one {X : Type*} [Fintype X] [DecidableEq X] {C : Finset (Finset X)}
    (hC : C.card ≤ 1) : minimaxVal C = 0 := by
  rw [minimaxVal]
  simp only [hC, ↓reduceIte]

lemma minimaxVal_le_iff {X : Type*} [Fintype X] [DecidableEq X] {C : Finset (Finset X)} {c : ℚ}
    (hc : 0 ≤ c) :
    minimaxVal C ≤ c ↔
      ∀ x : X, (splitZero C x).Nonempty → (splitOne C x).Nonempty →
        bellmanF (minimaxVal (splitZero C x)) (minimaxVal (splitOne C x)) ≤ c := by
  conv_lhs => rw [minimaxVal]
  split_ifs with hcard
  · constructor
    · intro _ x h0 h1
      exfalso
      have hlt : (splitZero C x).card < C.card := card_splitZero_lt h1
      have hpos : 0 < (splitZero C x).card := Finset.Nonempty.card_pos h0
      omega
    · intro _; exact hc
  · rw [fold_max_le_iff]
    constructor
    · intro h x h0 h1
      have hx := h.2 x (Finset.mem_univ x)
      simp only [h0, h1, and_self, ↓reduceDIte] at hx
      exact hx
    · intro h
      refine ⟨hc, fun x _ => ?_⟩
      split_ifs with hsp
      · exact h x hsp.1 hsp.2
      · exact hc

lemma le_minimaxVal_of_split {X : Type*} [Fintype X] [DecidableEq X] {C : Finset (Finset X)}
    (x : X) (h0 : (splitZero C x).Nonempty) (h1 : (splitOne C x).Nonempty) :
    bellmanF (minimaxVal (splitZero C x)) (minimaxVal (splitOne C x)) ≤ minimaxVal C := by
  have hgt : ¬ C.card ≤ 1 := by
    have hlt := card_splitZero_lt h1
    have hpos := Finset.Nonempty.card_pos h0
    omega
  conv_rhs => rw [minimaxVal]
  simp only [hgt, ↓reduceIte]
  rw [le_fold_max_iff]
  right
  refine ⟨x, Finset.mem_univ x, ?_⟩
  simp only [h0, h1, and_self, ↓reduceDIte, le_rfl]

lemma exists_split_eq_minimaxVal {X : Type*} [Fintype X] [DecidableEq X] {C : Finset (Finset X)}
    (hpos : 0 < minimaxVal C) :
    ∃ x : X, (splitZero C x).Nonempty ∧ (splitOne C x).Nonempty ∧
      minimaxVal C = bellmanF (minimaxVal (splitZero C x)) (minimaxVal (splitOne C x)) := by
  have hnotle : ¬ C.card ≤ 1 := by
    intro hle
    rw [minimaxVal_of_card_le_one hle] at hpos
    exact lt_irrefl 0 hpos
  have hle : minimaxVal C ≤ minimaxVal C := le_rfl
  conv_rhs at hle => rw [minimaxVal]; simp only [hnotle, ↓reduceIte]
  rw [le_fold_max_iff] at hle
  rcases hle with hle0 | ⟨x, _, hx⟩
  · linarith
  · split_ifs at hx with hsp
    · refine ⟨x, hsp.1, hsp.2, le_antisymm hx (le_minimaxVal_of_split x hsp.1 hsp.2)⟩
    · linarith

/-- General invariance of `minimaxVal` under domain-agnostic concept-class isomorphisms
(allowing arbitrary coordinate relabellings, dropping constant coordinates, and 0/1 flips). -/
lemma minimaxVal_eq_of_bij {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    ∀ n : ℕ, ∀ (C : Finset (Finset X)) (D : Finset (Finset Y)),
      C.card ≤ n →
      ∀ (f : Finset X → Finset Y),
        Set.InjOn f (C : Set (Finset X)) →
        C.image f = D →
        (∀ x : X, (splitZero C x).Nonempty → (splitOne C x).Nonempty →
          ∃ y : Y,
            ((splitZero C x).image f = splitZero D y ∧ (splitOne C x).image f = splitOne D y) ∨
            ((splitZero C x).image f = splitOne D y ∧ (splitOne C x).image f = splitZero D y)) →
        (∀ y : Y, (splitZero D y).Nonempty → (splitOne D y).Nonempty →
          ∃ x : X,
            ((splitZero C x).image f = splitZero D y ∧ (splitOne C x).image f = splitOne D y) ∨
            ((splitZero C x).image f = splitOne D y ∧ (splitOne C x).image f = splitZero D y)) →
        minimaxVal C = minimaxVal D := by
  intro n
  induction n with
  | zero =>
    intro C D hC f hinj himg _ _
    have hC0 : C.card ≤ 1 := by omega
    have hD0 : D.card ≤ 1 := by rw [← himg, Finset.card_image_of_injOn hinj]; omega
    rw [minimaxVal_of_card_le_one hC0, minimaxVal_of_card_le_one hD0]
  | succ n ih =>
    intro C D hC f hinj himg hXY hYX
    have hsub : ∀ C' ⊆ C, ∀ D', C'.image f = D' →
        (∀ x : X, (splitZero C' x).Nonempty → (splitOne C' x).Nonempty →
          ∃ y : Y,
            ((splitZero C' x).image f = splitZero D' y ∧ (splitOne C' x).image f = splitOne D' y) ∨
            ((splitZero C' x).image f = splitOne D' y ∧ (splitOne C' x).image f = splitZero D' y)) →
        (∀ y : Y, (splitZero D' y).Nonempty → (splitOne D' y).Nonempty →
          ∃ x : X,
            ((splitZero C' x).image f = splitZero D' y ∧ (splitOne C' x).image f = splitOne D' y) ∨
            ((splitZero C' x).image f = splitOne D' y ∧ (splitOne C' x).image f = splitZero D' y)) →
        C'.card ≤ n → minimaxVal C' = minimaxVal D' := by
      intro C' hC'sub D' hD'img h1 h2 hcard'
      exact ih C' D' hcard' f (hinj.mono (by exact_mod_cast hC'sub)) hD'img h1 h2
    have restrict_split : ∀ {C' : Finset (Finset X)} {D' : Finset (Finset Y)},
        C' ⊆ C → C'.image f = D' →
        ∀ {x : X} {y : Y},
          ((splitZero C x).image f = splitZero D y ∧ (splitOne C x).image f = splitOne D y) →
          (splitZero C' x).image f = splitZero D' y ∧ (splitOne C' x).image f = splitOne D' y := by
      intro C' D' hC'sub hD'img x y ⟨h0eq, h1eq⟩
      constructor
      · ext g
        simp only [Finset.mem_image, splitZero, Finset.mem_filter]
        constructor
        · rintro ⟨h, ⟨hhC', hxn⟩, rfl⟩
          refine ⟨by rw [← hD'img]; exact Finset.mem_image_of_mem f hhC', ?_⟩
          have : f h ∈ splitZero D y := by
            rw [← h0eq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hC'sub hhC', hxn⟩)
          exact (Finset.mem_filter.mp this).2
        · rintro ⟨hgD', hyn⟩
          rw [← hD'img] at hgD'
          rcases Finset.mem_image.mp hgD' with ⟨h, hhC', rfl⟩
          refine ⟨h, ⟨hhC', ?_⟩, rfl⟩
          have : f h ∈ (splitZero C x).image f := by
            rw [h0eq]
            exact Finset.mem_filter.mpr ⟨by rw [← himg]; exact Finset.mem_image_of_mem f (hC'sub hhC'), hyn⟩
          rcases Finset.mem_image.mp this with ⟨h', hh', hfeq⟩
          have h'C : h' ∈ C := (Finset.mem_filter.mp hh').1
          have heq : h' = h := hinj h'C (hC'sub hhC') hfeq
          rw [← heq]
          exact (Finset.mem_filter.mp hh').2
      · ext g
        simp only [Finset.mem_image, splitOne, Finset.mem_filter]
        constructor
        · rintro ⟨h, ⟨hhC', hxm⟩, rfl⟩
          refine ⟨by rw [← hD'img]; exact Finset.mem_image_of_mem f hhC', ?_⟩
          have : f h ∈ splitOne D y := by
            rw [← h1eq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hC'sub hhC', hxm⟩)
          exact (Finset.mem_filter.mp this).2
        · rintro ⟨hgD', hym⟩
          rw [← hD'img] at hgD'
          rcases Finset.mem_image.mp hgD' with ⟨h, hhC', rfl⟩
          refine ⟨h, ⟨hhC', ?_⟩, rfl⟩
          have : f h ∈ (splitOne C x).image f := by
            rw [h1eq]
            exact Finset.mem_filter.mpr ⟨by rw [← himg]; exact Finset.mem_image_of_mem f (hC'sub hhC'), hym⟩
          rcases Finset.mem_image.mp this with ⟨h', hh', hfeq⟩
          have h'C : h' ∈ C := (Finset.mem_filter.mp hh').1
          have heq : h' = h := hinj h'C (hC'sub hhC') hfeq
          rw [← heq]
          exact (Finset.mem_filter.mp hh').2
    have restrict_split_swap : ∀ {C' : Finset (Finset X)} {D' : Finset (Finset Y)},
        C' ⊆ C → C'.image f = D' →
        ∀ {x : X} {y : Y},
          ((splitZero C x).image f = splitOne D y ∧ (splitOne C x).image f = splitZero D y) →
          (splitZero C' x).image f = splitOne D' y ∧ (splitOne C' x).image f = splitZero D' y := by
      intro C' D' hC'sub hD'img x y ⟨h0eq, h1eq⟩
      constructor
      · ext g
        simp only [Finset.mem_image, splitZero, splitOne, Finset.mem_filter]
        constructor
        · rintro ⟨h, ⟨hhC', hxn⟩, rfl⟩
          refine ⟨by rw [← hD'img]; exact Finset.mem_image_of_mem f hhC', ?_⟩
          have : f h ∈ splitOne D y := by
            rw [← h0eq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hC'sub hhC', hxn⟩)
          exact (Finset.mem_filter.mp this).2
        · rintro ⟨hgD', hym⟩
          rw [← hD'img] at hgD'
          rcases Finset.mem_image.mp hgD' with ⟨h, hhC', rfl⟩
          refine ⟨h, ⟨hhC', ?_⟩, rfl⟩
          have : f h ∈ (splitZero C x).image f := by
            rw [h0eq]
            exact Finset.mem_filter.mpr ⟨by rw [← himg]; exact Finset.mem_image_of_mem f (hC'sub hhC'), hym⟩
          rcases Finset.mem_image.mp this with ⟨h', hh', hfeq⟩
          have h'C : h' ∈ C := (Finset.mem_filter.mp hh').1
          have heq : h' = h := hinj h'C (hC'sub hhC') hfeq
          rw [← heq]
          exact (Finset.mem_filter.mp hh').2
      · ext g
        simp only [Finset.mem_image, splitZero, splitOne, Finset.mem_filter]
        constructor
        · rintro ⟨h, ⟨hhC', hxm⟩, rfl⟩
          refine ⟨by rw [← hD'img]; exact Finset.mem_image_of_mem f hhC', ?_⟩
          have : f h ∈ splitZero D y := by
            rw [← h1eq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hC'sub hhC', hxm⟩)
          exact (Finset.mem_filter.mp this).2
        · rintro ⟨hgD', hyn⟩
          rw [← hD'img] at hgD'
          rcases Finset.mem_image.mp hgD' with ⟨h, hhC', rfl⟩
          refine ⟨h, ⟨hhC', ?_⟩, rfl⟩
          have : f h ∈ (splitOne C x).image f := by
            rw [h1eq]
            exact Finset.mem_filter.mpr ⟨by rw [← himg]; exact Finset.mem_image_of_mem f (hC'sub hhC'), hyn⟩
          rcases Finset.mem_image.mp this with ⟨h', hh', hfeq⟩
          have h'C : h' ∈ C := (Finset.mem_filter.mp hh').1
          have heq : h' = h := hinj h'C (hC'sub hhC') hfeq
          rw [← heq]
          exact (Finset.mem_filter.mp hh').2
    have sub_eq : ∀ {C' : Finset (Finset X)} {D' : Finset (Finset Y)},
        C' ⊆ C → C'.image f = D' → C'.card < C.card → minimaxVal C' = minimaxVal D' := by
      intro C' D' hC'sub hD'img hlt
      apply hsub C' hC'sub D' hD'img
      · intro x h0' h1'
        have h0 : (splitZero C x).Nonempty := h0'.mono (Finset.filter_subset_filter _ hC'sub)
        have h1 : (splitOne C x).Nonempty := h1'.mono (Finset.filter_subset_filter _ hC'sub)
        rcases hXY x h0 h1 with ⟨y, hdirect | hswap⟩
        · exact ⟨y, Or.inl (restrict_split hC'sub hD'img hdirect)⟩
        · exact ⟨y, Or.inr (restrict_split_swap hC'sub hD'img hswap)⟩
      · intro y h0' h1'
        have hD'sub : D' ⊆ D := by rw [← hD'img, ← himg]; exact Finset.image_subset_image hC'sub
        have h0 : (splitZero D y).Nonempty := h0'.mono (Finset.filter_subset_filter _ hD'sub)
        have h1 : (splitOne D y).Nonempty := h1'.mono (Finset.filter_subset_filter _ hD'sub)
        rcases hYX y h0 h1 with ⟨x, hdirect | hswap⟩
        · exact ⟨x, Or.inl (restrict_split hC'sub hD'img hdirect)⟩
        · exact ⟨x, Or.inr (restrict_split_swap hC'sub hD'img hswap)⟩
      · omega
    apply le_antisymm
    · rw [minimaxVal_le_iff (minimaxVal_nonneg D)]
      intro x h0 h1
      rcases hXY x h0 h1 with ⟨y, ⟨h0eq, h1eq⟩ | ⟨h0eq, h1eq⟩⟩
      · have hy0 : (splitZero D y).Nonempty := by rw [← h0eq]; exact h0.image f
        have hy1 : (splitOne D y).Nonempty := by rw [← h1eq]; exact h1.image f
        have hsub0 : minimaxVal (splitZero C x) = minimaxVal (splitZero D y) :=
          sub_eq (C' := splitZero C x) (Finset.filter_subset _ _) h0eq (card_splitZero_lt h1)
        have hsub1 : minimaxVal (splitOne C x) = minimaxVal (splitOne D y) :=
          sub_eq (C' := splitOne C x) (Finset.filter_subset _ _) h1eq (card_splitOne_lt h0)
        rw [hsub0, hsub1]
        exact le_minimaxVal_of_split y hy0 hy1
      · have hy1 : (splitOne D y).Nonempty := by rw [← h0eq]; exact h0.image f
        have hy0 : (splitZero D y).Nonempty := by rw [← h1eq]; exact h1.image f
        have hsub0 : minimaxVal (splitZero C x) = minimaxVal (splitOne D y) :=
          sub_eq (C' := splitZero C x) (Finset.filter_subset _ _) h0eq (card_splitZero_lt h1)
        have hsub1 : minimaxVal (splitOne C x) = minimaxVal (splitZero D y) :=
          sub_eq (C' := splitOne C x) (Finset.filter_subset _ _) h1eq (card_splitOne_lt h0)
        rw [hsub0, hsub1, bellmanF_comm]
        exact le_minimaxVal_of_split y hy0 hy1
    · rw [minimaxVal_le_iff (minimaxVal_nonneg C)]
      intro y h0 h1
      rcases hYX y h0 h1 with ⟨x, ⟨h0eq, h1eq⟩ | ⟨h0eq, h1eq⟩⟩
      · have hx0 : (splitZero C x).Nonempty := by
          rcases h0 with ⟨g, hg⟩; rw [← h0eq] at hg
          rcases Finset.mem_image.mp hg with ⟨h, hh, _⟩; exact ⟨h, hh⟩
        have hx1 : (splitOne C x).Nonempty := by
          rcases h1 with ⟨g, hg⟩; rw [← h1eq] at hg
          rcases Finset.mem_image.mp hg with ⟨h, hh, _⟩; exact ⟨h, hh⟩
        have hsub0 : minimaxVal (splitZero C x) = minimaxVal (splitZero D y) :=
          sub_eq (C' := splitZero C x) (Finset.filter_subset _ _) h0eq (card_splitZero_lt hx1)
        have hsub1 : minimaxVal (splitOne C x) = minimaxVal (splitOne D y) :=
          sub_eq (C' := splitOne C x) (Finset.filter_subset _ _) h1eq (card_splitOne_lt hx0)
        rw [← hsub0, ← hsub1]
        exact le_minimaxVal_of_split x hx0 hx1
      · have hx0 : (splitZero C x).Nonempty := by
          rcases h1 with ⟨g, hg⟩; rw [← h0eq] at hg
          rcases Finset.mem_image.mp hg with ⟨h, hh, _⟩; exact ⟨h, hh⟩
        have hx1 : (splitOne C x).Nonempty := by
          rcases h0 with ⟨g, hg⟩; rw [← h1eq] at hg
          rcases Finset.mem_image.mp hg with ⟨h, hh, _⟩; exact ⟨h, hh⟩
        have hsub0 : minimaxVal (splitZero C x) = minimaxVal (splitOne D y) :=
          sub_eq (C' := splitZero C x) (Finset.filter_subset _ _) h0eq (card_splitZero_lt hx1)
        have hsub1 : minimaxVal (splitOne C x) = minimaxVal (splitZero D y) :=
          sub_eq (C' := splitOne C x) (Finset.filter_subset _ _) h1eq (card_splitOne_lt hx0)
        rw [← hsub1, ← hsub0, bellmanF_comm]
        exact le_minimaxVal_of_split x hx0 hx1

/-- Convenient wrapper for `minimaxVal_eq_of_bij` without passing the cardinality bound `n`. -/
lemma minimaxVal_eq_of_splitEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    {C : Finset (Finset X)} {D : Finset (Finset Y)}
    (f : Finset X → Finset Y)
    (hinj : Set.InjOn f (C : Set (Finset X)))
    (himg : C.image f = D)
    (hXY : ∀ x : X, (splitZero C x).Nonempty → (splitOne C x).Nonempty →
      ∃ y : Y,
        ((splitZero C x).image f = splitZero D y ∧ (splitOne C x).image f = splitOne D y) ∨
        ((splitZero C x).image f = splitOne D y ∧ (splitOne C x).image f = splitZero D y))
    (hYX : ∀ y : Y, (splitZero D y).Nonempty → (splitOne D y).Nonempty →
      ∃ x : X,
        ((splitZero C x).image f = splitZero D y ∧ (splitOne C x).image f = splitOne D y) ∨
        ((splitZero C x).image f = splitOne D y ∧ (splitOne C x).image f = splitZero D y)) :
    minimaxVal C = minimaxVal D :=
  minimaxVal_eq_of_bij C.card C D le_rfl f hinj himg hXY hYX

end GameBasics

/-! ### Lemma 1: Disjoint-Domain Product Additivity -/

section ProductAdditivity

/-- Disjoint-domain product of two finite concept classes `C₁` on `X` and `C₂` on `Y`,
realized on the disjoint union `X ⊕ Y`. -/
def prodClass {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (C₁ : Finset (Finset X)) (C₂ : Finset (Finset Y)) : Finset (Finset (X ⊕ Y)) :=
  (C₁ ×ˢ C₂).image (fun p => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩)

lemma mem_prodClass_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {C₁ : Finset (Finset X)} {C₂ : Finset (Finset Y)} {h : Finset (X ⊕ Y)} :
    h ∈ prodClass C₁ C₂ ↔
      ∃ h₁ ∈ C₁, ∃ h₂ ∈ C₂,
        h = h₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ h₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  unfold prodClass
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, heq⟩ => ⟨a, ha, b, hb, heq.symm⟩,
         fun ⟨a, ha, b, hb, heq⟩ => ⟨a, b, ⟨ha, hb⟩, heq.symm⟩⟩

private lemma splitZero_prodClass_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (C₁ : Finset (Finset X)) (C₂ : Finset (Finset Y)) (x : X) :
    splitZero (prodClass C₁ C₂) (Sum.inl x) = prodClass (splitZero C₁ x) C₂ := by
  ext h
  simp only [splitZero, Finset.mem_filter, mem_prodClass_iff]
  constructor
  · rintro ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, hnot⟩
    refine ⟨h₁, ⟨hh₁, ?_⟩, h₂, hh₂, rfl⟩
    intro hx
    exact hnot (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
  · rintro ⟨h₁, ⟨hh₁, hnot⟩, h₂, hh₂, rfl⟩
    refine ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, ?_⟩
    simp [hnot]

private lemma splitOne_prodClass_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (C₁ : Finset (Finset X)) (C₂ : Finset (Finset Y)) (x : X) :
    splitOne (prodClass C₁ C₂) (Sum.inl x) = prodClass (splitOne C₁ x) C₂ := by
  ext h
  simp only [splitOne, Finset.mem_filter, mem_prodClass_iff]
  constructor
  · rintro ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, hin⟩
    refine ⟨h₁, ⟨hh₁, ?_⟩, h₂, hh₂, rfl⟩
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hin
    exact hin
  · rintro ⟨h₁, ⟨hh₁, hin⟩, h₂, hh₂, rfl⟩
    refine ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hin, rfl⟩)

private lemma splitZero_prodClass_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (C₁ : Finset (Finset X)) (C₂ : Finset (Finset Y)) (y : Y) :
    splitZero (prodClass C₁ C₂) (Sum.inr y) = prodClass C₁ (splitZero C₂ y) := by
  ext h
  simp only [splitZero, Finset.mem_filter, mem_prodClass_iff]
  constructor
  · rintro ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, hnot⟩
    refine ⟨h₁, hh₁, h₂, ⟨hh₂, ?_⟩, rfl⟩
    intro hy
    exact hnot (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
  · rintro ⟨h₁, hh₁, h₂, ⟨hh₂, hnot⟩, rfl⟩
    refine ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, ?_⟩
    simp [hnot]

private lemma splitOne_prodClass_inr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (C₁ : Finset (Finset X)) (C₂ : Finset (Finset Y)) (y : Y) :
    splitOne (prodClass C₁ C₂) (Sum.inr y) = prodClass C₁ (splitOne C₂ y) := by
  ext h
  simp only [splitOne, Finset.mem_filter, mem_prodClass_iff]
  constructor
  · rintro ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, hin⟩
    refine ⟨h₁, hh₁, h₂, ⟨hh₂, ?_⟩, rfl⟩
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or] at hin
    exact hin
  · rintro ⟨h₁, hh₁, h₂, ⟨hh₂, hin⟩, rfl⟩
    refine ⟨⟨h₁, hh₁, h₂, hh₂, rfl⟩, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y, hin, rfl⟩)

private lemma prodClass_nonempty_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {C₁ : Finset (Finset X)} {C₂ : Finset (Finset Y)} :
    (prodClass C₁ C₂).Nonempty ↔ C₁.Nonempty ∧ C₂.Nonempty := by
  unfold prodClass
  rw [Finset.image_nonempty]
  exact ⟨fun ⟨p, hp⟩ => ⟨⟨p.1, (Finset.mem_product.mp hp).1⟩, ⟨p.2, (Finset.mem_product.mp hp).2⟩⟩,
         fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩⟩

/-- **Lemma 1 (Disjoint-Domain Product Additivity):**
For any nonempty finite concept classes `C₁` on `X` and `C₂` on `Y`,
`V(C₁ ⊠ C₂) = V(C₁) + V(C₂)`. -/
lemma minimaxVal_prodClass {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {C₁ : Finset (Finset X)} {C₂ : Finset (Finset Y)}
    (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    minimaxVal (prodClass C₁ C₂) = minimaxVal C₁ + minimaxVal C₂ := by
  suffices ∀ n : ℕ, ∀ (A : Finset (Finset X)) (B : Finset (Finset Y)),
      A.card + B.card ≤ n → A.Nonempty → B.Nonempty →
      minimaxVal (prodClass A B) = minimaxVal A + minimaxVal B from
    this (C₁.card + C₂.card) C₁ C₂ le_rfl hC₁ hC₂
  intro n
  induction n with
  | zero =>
    intro A B hAB hA _
    have := Finset.Nonempty.card_pos hA
    omega
  | succ n ih =>
    intro A B hAB hA hB
    apply le_antisymm
    · rw [minimaxVal_le_iff (add_nonneg (minimaxVal_nonneg A) (minimaxVal_nonneg B))]
      intro z h0 h1
      cases z with
      | inl x =>
        rw [splitZero_prodClass_inl] at h0 ⊢
        rw [splitOne_prodClass_inl] at h1 ⊢
        have hA0 : (splitZero A x).Nonempty := (prodClass_nonempty_iff.mp h0).1
        have hA1 : (splitOne A x).Nonempty := (prodClass_nonempty_iff.mp h1).1
        have hlt0 : (splitZero A x).card < A.card := card_splitZero_lt hA1
        have hlt1 : (splitOne A x).card < A.card := card_splitOne_lt hA0
        rw [ih _ _ (by omega) hA0 hB, ih _ _ (by omega) hA1 hB, bellmanF_add]
        linarith [le_minimaxVal_of_split x hA0 hA1]
      | inr y =>
        rw [splitZero_prodClass_inr] at h0 ⊢
        rw [splitOne_prodClass_inr] at h1 ⊢
        have hB0 : (splitZero B y).Nonempty := (prodClass_nonempty_iff.mp h0).2
        have hB1 : (splitOne B y).Nonempty := (prodClass_nonempty_iff.mp h1).2
        have hlt0 : (splitZero B y).card < B.card := card_splitZero_lt hB1
        have hlt1 : (splitOne B y).card < B.card := card_splitOne_lt hB0
        rw [ih _ _ (by omega) hA hB0, ih _ _ (by omega) hA hB1,
            add_comm (minimaxVal A), add_comm (minimaxVal A), bellmanF_add, add_comm]
        linarith [le_minimaxVal_of_split y hB0 hB1]
    · have hnonneg : 0 ≤ minimaxVal (prodClass A B) := minimaxVal_nonneg _
      by_cases hA0 : minimaxVal A = 0
      · rw [hA0, zero_add]
        by_cases hB0 : minimaxVal B = 0
        · rw [hB0]; exact hnonneg
        · have hBpos : 0 < minimaxVal B := lt_of_le_of_ne (minimaxVal_nonneg B) (Ne.symm hB0)
          rcases exists_split_eq_minimaxVal hBpos with ⟨y, hy0, hy1, heq⟩
          rw [heq]
          have hlt0 := card_splitZero_lt hy1
          have hlt1 := card_splitOne_lt hy0
          have h0 : (splitZero (prodClass A B) (Sum.inr y)).Nonempty := by
            rw [splitZero_prodClass_inr]; exact prodClass_nonempty_iff.mpr ⟨hA, hy0⟩
          have h1 : (splitOne (prodClass A B) (Sum.inr y)).Nonempty := by
            rw [splitOne_prodClass_inr]; exact prodClass_nonempty_iff.mpr ⟨hA, hy1⟩
          have hstep := le_minimaxVal_of_split (Sum.inr y) h0 h1
          rw [splitZero_prodClass_inr, splitOne_prodClass_inr,
              ih _ _ (by omega) hA hy0, ih _ _ (by omega) hA hy1, hA0, zero_add, zero_add] at hstep
          exact hstep
      · have hApos : 0 < minimaxVal A := lt_of_le_of_ne (minimaxVal_nonneg A) (Ne.symm hA0)
        rcases exists_split_eq_minimaxVal hApos with ⟨x, hx0, hx1, heq⟩
        rw [heq, ← bellmanF_add]
        have hlt0 := card_splitZero_lt hx1
        have hlt1 := card_splitOne_lt hx0
        have h0 : (splitZero (prodClass A B) (Sum.inl x)).Nonempty := by
          rw [splitZero_prodClass_inl]; exact prodClass_nonempty_iff.mpr ⟨hx0, hB⟩
        have h1 : (splitOne (prodClass A B) (Sum.inl x)).Nonempty := by
          rw [splitOne_prodClass_inl]; exact prodClass_nonempty_iff.mpr ⟨hx1, hB⟩
        have hstep := le_minimaxVal_of_split (Sum.inl x) h0 h1
        rw [splitZero_prodClass_inl, splitOne_prodClass_inl,
            ih _ _ (by omega) hx0 hB, ih _ _ (by omega) hx1 hB] at hstep
        exact hstep

end ProductAdditivity

/-! ### Lemma 2: Exact Randomized Littlestone Dimension of Thresholds -/

section Thresholds

/-- Step size `2^{-(⌊log_2 K⌋ + 1)}` for `K ≥ 1`. -/
def dyadicStep (K : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ (Nat.log 2 K + 1)

lemma dyadicStep_pos (K : ℕ) : 0 < dyadicStep K := by
  unfold dyadicStep
  positivity

lemma dyadicStep_antitone {a b : ℕ} (hab : a ≤ b) : dyadicStep b ≤ dyadicStep a := by
  unfold dyadicStep
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma thresholdVal_zero : thresholdVal 0 = 0 := by simp [thresholdVal]
lemma thresholdVal_one : thresholdVal 1 = 0 := by simp [thresholdVal]

lemma thresholdVal_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    thresholdVal n = (Nat.log 2 n : ℚ) / 2 + ((n - 2 ^ Nat.log 2 n : ℕ) : ℚ) / (2 : ℚ) ^ (Nat.log 2 n + 1) := by
  unfold thresholdVal
  have hne : ¬ n ≤ 1 := by omega
  simp only [hne, ↓reduceIte]

lemma thresholdVal_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    thresholdVal (n + 1) - thresholdVal n = dyadicStep n := by
  rw [thresholdVal_of_two_le (by omega)]
  unfold dyadicStep
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : Nat.log 2 2 = 1 := by decide
    have h2 : Nat.log 2 1 = 0 := by decide
    simp [thresholdVal_one, h1, h2]
  · rw [thresholdVal_of_two_le (by omega)]
    set p := Nat.log 2 n
    have hle : 2 ^ p ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) n
    by_cases htop : n + 1 = 2 ^ (p + 1)
    · have hlog1 : Nat.log 2 (n + 1) = p + 1 := by
        rw [htop, Nat.log_pow (by omega)]
      rw [hlog1, htop, Nat.sub_self, Nat.cast_zero, zero_div, add_zero]
      have hr : n - 2 ^ p = 2 ^ p - 1 := by omega
      rw [hr]
      have h2p : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
      have hcast : ((2 ^ p - 1 : ℕ) : ℚ) = (2 : ℚ) ^ p - 1 := by
        rw [Nat.cast_sub h2p]; simp
      rw [hcast, one_div_pow, pow_succ' (2 : ℚ) p]
      have hne : (2 : ℚ) ^ p ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · have hlt1 : n + 1 < 2 ^ (p + 1) := by omega
      have hle1 : 2 ^ p ≤ n + 1 := by omega
      have hlog1 : Nat.log 2 (n + 1) = p :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt1))
          (Nat.le_log_of_pow_le (by omega) hle1)
      rw [hlog1]
      have hsub : n + 1 - 2 ^ p = (n - 2 ^ p) + 1 := by omega
      rw [hsub, one_div_pow]
      push_cast
      have hne : (2 : ℚ) ^ (p + 1) ≠ 0 := by positivity
      field_simp
      ring

/-- Exact discrete step-sum representation:
`T(n + 1) = ∑_{K = 1}^n 2^{-(⌊log_2 K⌋ + 1)}`. -/
lemma thresholdVal_eq_sum (n : ℕ) :
    thresholdVal (n + 1) = ∑ K ∈ Finset.Icc 1 n, dyadicStep K := by
  induction n with
  | zero => simp [thresholdVal]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have h := thresholdVal_succ_sub (n := n + 1) (by omega)
    linarith

lemma thresholdVal_mono {a b : ℕ} (hab : a ≤ b) : thresholdVal a ≤ thresholdVal b := by
  cases a with
  | zero =>
    rw [thresholdVal_zero]
    cases b with
    | zero => exact le_rfl
    | succ b =>
      rw [thresholdVal_eq_sum]
      exact Finset.sum_nonneg (fun K _ => le_of_lt (dyadicStep_pos K))
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [thresholdVal_eq_sum, thresholdVal_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun K _ _ => le_of_lt (dyadicStep_pos K))

lemma thresholdVal_two_mul {n : ℕ} (hn : 1 ≤ n) :
    thresholdVal (2 * n) = thresholdVal n + 1 / 2 := by
  rw [thresholdVal_of_two_le (by omega)]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : Nat.log 2 2 = 1 := by decide
    simp [thresholdVal_one, h2]
  · rw [thresholdVal_of_two_le (by omega)]
    have hlog : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
      rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
    rw [hlog]
    have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsub : 2 * n - 2 ^ (Nat.log 2 n + 1) = 2 * (n - 2 ^ Nat.log 2 n) := by
      rw [pow_succ']; omega
    rw [hsub]
    push_cast
    have hne : (2 : ℚ) ^ (Nat.log 2 n + 1) ≠ 0 := by positivity
    rw [pow_succ (2 : ℚ) (Nat.log 2 n + 1)]
    field_simp
    ring

/-- Balanced split achieves `T(⌊N/2⌋) + T(⌈N/2⌉) = 2 T(N) - 1` for all `N ≥ 2`. -/
lemma thresholdVal_half_sum {N : ℕ} (hN : 2 ≤ N) :
    thresholdVal (N / 2) + thresholdVal (N - N / 2) = 2 * thresholdVal N - 1 := by
  set k := N / 2
  have hk : 1 ≤ k := by omega
  by_cases heven : N = 2 * k
  · have hrem : N - k = k := by omega
    rw [hrem, heven, thresholdVal_two_mul hk]
    ring
  · have hodd : N = 2 * k + 1 := by omega
    have hrem : N - k = k + 1 := by omega
    rw [hrem, hodd]
    have h1 := thresholdVal_succ_sub hk
    have h2 := thresholdVal_succ_sub (n := 2 * k) (by omega)
    have h3 := thresholdVal_two_mul hk
    have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
      rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
    have hstep : dyadicStep (2 * k) = dyadicStep k / 2 := by
      unfold dyadicStep
      rw [hlog, pow_succ]
      ring
    linarith

/-- Discrete concavity of `thresholdVal`: moving `(a, b)` inward toward the midpoint
never decreases `T(a) + T(b)`. -/
lemma thresholdVal_add_le_of_step {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 < b) :
    thresholdVal a + thresholdVal b ≤ thresholdVal (a + 1) + thresholdVal (b - 1) := by
  have h1 := thresholdVal_succ_sub ha
  have h2 := thresholdVal_succ_sub (n := b - 1) (by omega)
  have hb : b - 1 + 1 = b := by omega
  rw [hb] at h2
  have hanti : dyadicStep (b - 1) ≤ dyadicStep a := dyadicStep_antitone (by omega)
  linarith

/-- **Subadditivity identity (Eq. (5)):** For all `x, y ≥ 1`, `T(x) + T(y) ≤ 2 T(x + y) - 1`. -/
lemma thresholdVal_add_le {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    thresholdVal x + thresholdVal y ≤ 2 * thresholdVal (x + y) - 1 := by
  suffices ∀ d : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ b → b - a ≤ d →
      thresholdVal a + thresholdVal b ≤ 2 * thresholdVal (a + b) - 1 by
    by_cases hxy : x ≤ y
    · exact this (y - x) x y hx hy hxy le_rfl
    · rw [add_comm (thresholdVal x), add_comm x y]
      exact this (x - y) y x hy hx (by omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro a b ha hb hab hd
    have heq : a = b := by omega
    subst heq
    have h := thresholdVal_two_mul ha
    have h2 : a + a = 2 * a := by omega
    rw [h2, h]
    linarith
  | succ d ih =>
    intro a b ha hb hab hd
    by_cases hclose : b ≤ a + 1
    · have hhalf := thresholdVal_half_sum (N := a + b) (by omega)
      have ha_eq : (a + b) / 2 = a := by omega
      rw [ha_eq, show a + b - a = b by omega] at hhalf
      linarith
    · have hsum_eq : (a + 1) + (b - 1) = a + b := by omega
      calc thresholdVal a + thresholdVal b
          ≤ thresholdVal (a + 1) + thresholdVal (b - 1) :=
            thresholdVal_add_le_of_step ha (by omega)
        _ ≤ 2 * thresholdVal ((a + 1) + (b - 1)) - 1 :=
            ih (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
        _ = 2 * thresholdVal (a + b) - 1 := by rw [hsum_eq]

/-- **Dyadic equality in Eq. (5):** Whenever `x, y ∈ [2^{p-1}, 2^p]` (with `p ≥ 1`),
`T(x) + T(y) = 2 T(x + y) - 1`. -/
lemma thresholdVal_add_eq_of_dyadic {p x y : ℕ} (hp : 1 ≤ p)
    (hxlo : 2 ^ (p - 1) ≤ x) (hxhi : x ≤ 2 ^ p)
    (hylo : 2 ^ (p - 1) ≤ y) (hyhi : y ≤ 2 ^ p) :
    thresholdVal x + thresholdVal y = 2 * thresholdVal (x + y) - 1 := by
  have h2p_split : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ']
  have hlin : ∀ z : ℕ, 2 ^ (p - 1) ≤ z → z ≤ 2 ^ p →
      thresholdVal z = ((p - 1 : ℕ) : ℚ) / 2 + ((z - 2 ^ (p - 1) : ℕ) : ℚ) / (2 : ℚ) ^ p := by
    intro z hlo hhi
    have h2pm1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by omega)
    by_cases hz1 : z = 1
    · have hp1 : p = 1 := by
        by_contra hne
        have : 2 ≤ 2 ^ (p - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      subst hp1; subst hz1; simp [thresholdVal]
    · rw [thresholdVal_of_two_le (by omega)]
      by_cases htop : z = 2 ^ p
      · rw [htop, Nat.log_pow (by omega), Nat.sub_self, Nat.cast_zero, zero_div, add_zero]
        have hsub : 2 ^ p - 2 ^ (p - 1) = 2 ^ (p - 1) := by omega
        rw [hsub]
        have hpcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
          rw [Nat.cast_sub hp]; simp
        rw [hpcast]
        have hpow : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
          exact_mod_cast h2p_split
        push_cast
        rw [hpow]
        have hne : (2 : ℚ) ^ (p - 1) ≠ 0 := by positivity
        field_simp
        ring
      · have hlt : z < 2 ^ ((p - 1) + 1) := by
          rw [show (p - 1) + 1 = p by omega]; omega
        have hlog : Nat.log 2 z = p - 1 :=
          le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt))
            (Nat.le_log_of_pow_le (by omega) hlo)
        rw [hlog, show p - 1 + 1 = p by omega]
  have h2pm1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by omega)
  have hxy_lo : 2 ^ p ≤ x + y := by omega
  have hxy_hi : x + y ≤ 2 ^ (p + 1) := by
    have : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
    omega
  have hlin_sum : thresholdVal (x + y) =
      (p : ℚ) / 2 + ((x + y - 2 ^ p : ℕ) : ℚ) / (2 : ℚ) ^ (p + 1) := by
    by_cases htop : x + y = 2 ^ (p + 1)
    · have h2p1 : 2 ≤ 2 ^ (p + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [htop, thresholdVal_of_two_le h2p1, Nat.log_pow (by omega), Nat.sub_self]
      have hsub : 2 ^ (p + 1) - 2 ^ p = 2 ^ p := by rw [pow_succ']; omega
      rw [hsub]
      push_cast
      rw [pow_succ' (2 : ℚ) p]
      have hne : (2 : ℚ) ^ p ≠ 0 := by positivity
      field_simp
      ring
    · have hge2 : 2 ≤ x + y := by
        have : 2 ≤ 2 ^ p := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
        omega
      rw [thresholdVal_of_two_le hge2]
      have hlog : Nat.log 2 (x + y) = p :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega)))
          (Nat.le_log_of_pow_le (by omega) hxy_lo)
      rw [hlog]
  rw [hlin x hxlo hxhi, hlin y hylo hyhi, hlin_sum]
  have hnat : (x - 2 ^ (p - 1)) + (y - 2 ^ (p - 1)) = x + y - 2 ^ p := by omega
  have hcast : ((x - 2 ^ (p - 1) : ℕ) : ℚ) + ((y - 2 ^ (p - 1) : ℕ) : ℚ) =
      ((x + y - 2 ^ p : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hpcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp]; simp
  rw [hpcast, pow_succ (2 : ℚ) p]
  have hne : (2 : ℚ) ^ p ≠ 0 := by positivity
  calc (((p : ℚ) - 1) / 2 + ((x - 2 ^ (p - 1) : ℕ) : ℚ) / (2 : ℚ) ^ p) +
        (((p : ℚ) - 1) / 2 + ((y - 2 ^ (p - 1) : ℕ) : ℚ) / (2 : ℚ) ^ p)
      = ((p : ℚ) - 1) + (((x - 2 ^ (p - 1) : ℕ) : ℚ) + ((y - 2 ^ (p - 1) : ℕ) : ℚ)) / (2 : ℚ) ^ p := by
        ring
    _ = ((p : ℚ) - 1) + ((x + y - 2 ^ p : ℕ) : ℚ) / (2 : ℚ) ^ p := by rw [hcast]
    _ = 2 * ((p : ℚ) / 2 + ((x + y - 2 ^ p : ℕ) : ℚ) / ((2 : ℚ) ^ p * 2)) - 1 := by
        field_simp; ring

/-- The `k`-th threshold concept `{i : Fin m | i.val < k}`. -/
def threshSet (m k : ℕ) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)

lemma threshSet_injOn (m : ℕ) :
    Set.InjOn (threshSet m) ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (⟨a, by omega⟩ : Fin m) ∈ threshSet m b := by simp [threshSet, hlt]
    rw [← hab] at hmem
    simp [threshSet] at hmem
  · have hmem : (⟨b, by omega⟩ : Fin m) ∈ threshSet m a := by simp [threshSet, hgt]
    rw [hab] at hmem
    simp [threshSet] at hmem

private lemma card_thresholds (m : ℕ) : (thresholds m).card = m + 1 := by
  change ((Finset.range (m + 1)).image (threshSet m)).card = m + 1
  rw [Finset.card_image_of_injOn (threshSet_injOn m), Finset.card_range]

lemma mem_thresholds_iff {m : ℕ} {h : Finset (Fin m)} :
    h ∈ thresholds m ↔ ∃ k ≤ m, h = threshSet m k := by
  unfold thresholds threshSet
  simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ => ⟨k, hk, heq.symm⟩⟩

private lemma splitZero_thresholds_equiv (m : ℕ) (x : Fin m) :
    minimaxVal (splitZero (thresholds m) x) = minimaxVal (thresholds x.val) := by
  set C0 := splitZero (thresholds m) x
  let emb : Fin x.val ↪ Fin m := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
  have hemb : ∀ i : Fin x.val, (emb i).val = i.val := fun _ => rfl
  let f : Finset (Fin m) → Finset (Fin x.val) := fun h =>
    (Finset.univ : Finset (Fin x.val)).filter (fun i => emb i ∈ h)
  have hf_thresh : ∀ k ≤ x.val, f (threshSet m k) = threshSet x.val k := by
    intro k _
    ext i
    simp only [f, threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb]
  have hmem0 : ∀ h, h ∈ C0 ↔ ∃ k ≤ x.val, h = threshSet m k := by
    intro h
    simp only [C0, splitZero, Finset.mem_filter, mem_thresholds_iff]
    constructor
    · rintro ⟨⟨k, _, rfl⟩, hnot⟩
      refine ⟨k, ?_, rfl⟩
      simp [threshSet] at hnot
      omega
    · rintro ⟨k, hkx, rfl⟩
      refine ⟨⟨k, by omega, rfl⟩, ?_⟩
      simp [threshSet]; omega
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ hh₁ h₂ hh₂ hfeq
    rcases (hmem0 h₁).mp hh₁ with ⟨k₁, hk₁, rfl⟩
    rcases (hmem0 h₂).mp hh₂ with ⟨k₂, hk₂, rfl⟩
    rw [hf_thresh k₁ hk₁, hf_thresh k₂ hk₂] at hfeq
    have hk := threshSet_injOn x.val (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hfeq
    rw [hk]
  · ext g
    simp only [Finset.mem_image, mem_thresholds_iff, hmem0]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, hf_thresh k hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨threshSet m k, ⟨k, hk, rfl⟩, hf_thresh k hk⟩
  · intro z _ hz1
    have hzx : z.val < x.val := by
      rcases hz1 with ⟨h, hh⟩
      have hh0 : h ∈ C0 := (Finset.mem_filter.mp hh).1
      have hzh : z ∈ h := (Finset.mem_filter.mp hh).2
      rcases (hmem0 h).mp hh0 with ⟨k, hkx, rfl⟩
      simp [threshSet] at hzh
      omega
    refine ⟨⟨z.val, hzx⟩, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, hmem0, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hk, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k, hk, hf_thresh k hk⟩, ?_⟩
        rw [hf_thresh k hk]; simp [threshSet] at hnz ⊢; exact hnz
      · rintro ⟨⟨k, hk, rfl⟩, hnz⟩
        refine ⟨threshSet m k, ⟨⟨k, hk, rfl⟩, ?_⟩, hf_thresh k hk⟩
        simp [threshSet] at hnz ⊢; exact hnz
    · ext g
      simp only [Finset.mem_image, splitOne, Finset.mem_filter, hmem0, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hk, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k, hk, hf_thresh k hk⟩, ?_⟩
        rw [hf_thresh k hk]; simp [threshSet] at hnz ⊢; exact hnz
      · rintro ⟨⟨k, hk, rfl⟩, hnz⟩
        refine ⟨threshSet m k, ⟨⟨k, hk, rfl⟩, ?_⟩, hf_thresh k hk⟩
        simp [threshSet] at hnz ⊢; exact hnz
  · intro y _ _
    refine ⟨emb y, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, hmem0, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hk, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k, hk, hf_thresh k hk⟩, ?_⟩
        rw [hf_thresh k hk]; simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢; exact hnz
      · rintro ⟨⟨k, hk, rfl⟩, hnz⟩
        refine ⟨threshSet m k, ⟨⟨k, hk, rfl⟩, ?_⟩, hf_thresh k hk⟩
        simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢; exact hnz
    · ext g
      simp only [Finset.mem_image, splitOne, Finset.mem_filter, hmem0, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hk, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k, hk, hf_thresh k hk⟩, ?_⟩
        rw [hf_thresh k hk]; simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢; exact hnz
      · rintro ⟨⟨k, hk, rfl⟩, hnz⟩
        refine ⟨threshSet m k, ⟨⟨k, hk, rfl⟩, ?_⟩, hf_thresh k hk⟩
        simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢; exact hnz

private lemma splitOne_thresholds_equiv (m : ℕ) (x : Fin m) :
    minimaxVal (splitOne (thresholds m) x) = minimaxVal (thresholds (m - 1 - x.val)) := by
  set C1 := splitOne (thresholds m) x
  let r := m - 1 - x.val
  let emb : Fin r ↪ Fin m := ⟨fun i => ⟨x.val + 1 + i.val, by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hemb : ∀ i : Fin r, (emb i).val = x.val + 1 + i.val := fun _ => rfl
  let f : Finset (Fin m) → Finset (Fin r) := fun h =>
    (Finset.univ : Finset (Fin r)).filter (fun i => emb i ∈ h)
  have hf_thresh : ∀ k, x.val + 1 ≤ k → k ≤ m →
      f (threshSet m k) = threshSet r (k - (x.val + 1)) := by
    intro k hlo _
    ext i
    simp only [f, threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb]
    omega
  have hmem1 : ∀ h, h ∈ C1 ↔
      ∃ k, x.val + 1 ≤ k ∧ k ≤ m ∧ h = threshSet m k := by
    intro h
    simp only [C1, splitOne, Finset.mem_filter, mem_thresholds_iff]
    constructor
    · rintro ⟨⟨k, hkm, rfl⟩, hin⟩
      simp [threshSet] at hin
      exact ⟨k, by omega, hkm, rfl⟩
    · rintro ⟨k, hlo, hhi, rfl⟩
      refine ⟨⟨k, hhi, rfl⟩, ?_⟩
      simp [threshSet]; omega
  apply minimaxVal_eq_of_splitEquiv f
  · intro h₁ hh₁ h₂ hh₂ hfeq
    rcases (hmem1 h₁).mp hh₁ with ⟨k₁, hlo₁, hhi₁, rfl⟩
    rcases (hmem1 h₂).mp hh₂ with ⟨k₂, hlo₂, hhi₂, rfl⟩
    rw [hf_thresh k₁ hlo₁ hhi₁, hf_thresh k₂ hlo₂ hhi₂] at hfeq
    have hk := threshSet_injOn r (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hfeq
    have : k₁ = k₂ := by omega
    rw [this]
  · ext g
    simp only [Finset.mem_image, mem_thresholds_iff, hmem1]
    constructor
    · rintro ⟨_, ⟨k, hlo, hhi, rfl⟩, rfl⟩
      exact ⟨k - (x.val + 1), by omega, hf_thresh k hlo hhi⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨threshSet m (x.val + 1 + j), ⟨x.val + 1 + j, by omega, by omega, rfl⟩, ?_⟩
      rw [hf_thresh (x.val + 1 + j) (by omega) (by omega)]
      congr 1; omega
  · intro z hz0 _
    have hzx : x.val + 1 ≤ z.val := by
      rcases hz0 with ⟨h, hh⟩
      have hh1 : h ∈ C1 := (Finset.mem_filter.mp hh).1
      have hnz : z ∉ h := (Finset.mem_filter.mp hh).2
      rcases (hmem1 h).mp hh1 with ⟨k, hlo, _, rfl⟩
      simp [threshSet] at hnz
      omega
    refine ⟨⟨z.val - (x.val + 1), by omega⟩, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, hmem1, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hlo, hhi, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k - (x.val + 1), by omega, hf_thresh k hlo hhi⟩, ?_⟩
        rw [hf_thresh k hlo hhi]; simp [threshSet] at hnz ⊢; omega
      · rintro ⟨⟨j, hj, rfl⟩, hnz⟩
        refine ⟨threshSet m (x.val + 1 + j), ⟨⟨x.val + 1 + j, by omega, by omega, rfl⟩, ?_⟩, ?_⟩
        · simp [threshSet] at hnz ⊢; omega
        · rw [hf_thresh _ (by omega) (by omega)]; congr 1; omega
    · ext g
      simp only [Finset.mem_image, splitOne, Finset.mem_filter, hmem1, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hlo, hhi, rfl⟩, hin⟩, rfl⟩
        refine ⟨⟨k - (x.val + 1), by omega, hf_thresh k hlo hhi⟩, ?_⟩
        rw [hf_thresh k hlo hhi]; simp [threshSet] at hin ⊢; omega
      · rintro ⟨⟨j, hj, rfl⟩, hin⟩
        refine ⟨threshSet m (x.val + 1 + j), ⟨⟨x.val + 1 + j, by omega, by omega, rfl⟩, ?_⟩, ?_⟩
        · simp [threshSet] at hin ⊢; omega
        · rw [hf_thresh _ (by omega) (by omega)]; congr 1; omega
  · intro y _ _
    refine ⟨emb y, Or.inl ⟨?_, ?_⟩⟩
    · ext g
      simp only [Finset.mem_image, splitZero, Finset.mem_filter, hmem1, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hlo, hhi, rfl⟩, hnz⟩, rfl⟩
        refine ⟨⟨k - (x.val + 1), by omega, hf_thresh k hlo hhi⟩, ?_⟩
        rw [hf_thresh k hlo hhi]
        simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢
        omega
      · rintro ⟨⟨j, hj, rfl⟩, hnz⟩
        refine ⟨threshSet m (x.val + 1 + j), ⟨⟨x.val + 1 + j, by omega, by omega, rfl⟩, ?_⟩, ?_⟩
        · simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hnz ⊢; omega
        · rw [hf_thresh _ (by omega) (by omega)]; congr 1; omega
    · ext g
      simp only [Finset.mem_image, splitOne, Finset.mem_filter, hmem1, mem_thresholds_iff]
      constructor
      · rintro ⟨_, ⟨⟨k, hlo, hhi, rfl⟩, hin⟩, rfl⟩
        refine ⟨⟨k - (x.val + 1), by omega, hf_thresh k hlo hhi⟩, ?_⟩
        rw [hf_thresh k hlo hhi]
        simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hin ⊢
        omega
      · rintro ⟨⟨j, hj, rfl⟩, hin⟩
        refine ⟨threshSet m (x.val + 1 + j), ⟨⟨x.val + 1 + j, by omega, by omega, rfl⟩, ?_⟩, ?_⟩
        · simp only [threshSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb] at hin ⊢; omega
        · rw [hf_thresh _ (by omega) (by omega)]; congr 1; omega

/-- **Theorem 1 (Thresholds):** Exact randomized Littlestone dimension of `m + 1` thresholds. -/
theorem minimaxVal_thresholds (m : ℕ) :
    minimaxVal (thresholds m) = thresholdVal (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [minimaxVal_of_card_le_one (by rw [card_thresholds]), thresholdVal_one]
    | succ m' =>
      set m := m' + 1
      have hTnonneg : 0 ≤ thresholdVal (m + 1) := by
        rw [thresholdVal_eq_sum]
        exact Finset.sum_nonneg (fun K _ => le_of_lt (dyadicStep_pos K))
      apply le_antisymm
      · rw [minimaxVal_le_iff hTnonneg]
        intro x _ _
        rw [splitZero_thresholds_equiv, splitOne_thresholds_equiv,
            ih x.val x.isLt, ih (m - 1 - x.val) (by omega)]
        rw [bellmanF_le_iff]
        refine ⟨thresholdVal_mono (by omega), thresholdVal_mono (by omega), ?_⟩
        have hsub := thresholdVal_add_le (x := x.val + 1) (y := m - 1 - x.val + 1) (by omega) (by omega)
        have hsum : (x.val + 1) + (m - 1 - x.val + 1) = m + 1 := by omega
        rw [hsum] at hsub
        linarith
      · set k := (m + 1) / 2
        have hk : 1 ≤ k ∧ k ≤ m := by omega
        let x : Fin m := ⟨k - 1, by omega⟩
        have hx0 : (splitZero (thresholds m) x).Nonempty := by
          refine ⟨threshSet m 0, Finset.mem_filter.mpr ⟨mem_thresholds_iff.mpr ⟨0, by omega, rfl⟩, ?_⟩⟩
          simp [threshSet]
        have hx1 : (splitOne (thresholds m) x).Nonempty := by
          refine ⟨threshSet m m, Finset.mem_filter.mpr ⟨mem_thresholds_iff.mpr ⟨m, le_rfl, rfl⟩, ?_⟩⟩
          simp [threshSet, x]
        have hstep := le_minimaxVal_of_split x hx0 hx1
        rw [splitZero_thresholds_equiv, splitOne_thresholds_equiv,
            ih x.val x.isLt, ih (m - 1 - x.val) (by omega)] at hstep
        have hhalf := thresholdVal_half_sum (N := m + 1) (by omega)
        have h1 : x.val + 1 = (m + 1) / 2 := by dsimp [x]; omega
        have h2 : m - 1 - x.val + 1 = (m + 1) - (m + 1) / 2 := by dsimp [x]; omega
        rw [h1, h2] at hstep
        have havg := avg_le_bellmanF (thresholdVal ((m + 1) / 2)) (thresholdVal (m + 1 - (m + 1) / 2))
        linarith

end Thresholds

end LittlestoneIntervals
