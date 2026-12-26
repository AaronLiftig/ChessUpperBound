import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# Counting piece combinations (Part 1 of the README)

`c i` is the number of copies of the kind `i`. A combination keeps `v i` copies of each kind, with
`0 ≤ v i ≤ c i`. The nested sum of the README is written in terms of `a j`, the number of kinds with
exactly `j` copies.
-/

namespace ChessUpperBound

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The combinations: each kind keeps anywhere from none to all of its copies. -/
def combinations (c : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i => range (c i + 1)

theorem mem_combinations {c v : ι → ℕ} : v ∈ combinations c ↔ v ≤ c := by
  simp [combinations, Fintype.mem_piFinset, Pi.le_def]

/-- The number of combinations is the product of `c i + 1` over the kinds. -/
theorem card_combinations (c : ι → ℕ) : #(combinations c) = ∏ i, (c i + 1) := by
  simp [combinations, Fintype.card_piFinset]

/-- The number of kinds with exactly `j` copies. -/
def exactly (c : ι → ℕ) (j : ℕ) : ℕ := #{i | c i = j}

/-- `A_j = a_j + ... + a_M`, the number of kinds with at least `j` copies. -/
def atLeast (a : ℕ → ℕ) (M j : ℕ) : ℕ := ∑ k ∈ Ico j (M + 1), a k

omit [DecidableEq ι] in
/-- `A_j` as defined by the sum does count the kinds with at least `j` copies. -/
theorem atLeast_exactly {c : ι → ℕ} {M : ℕ} (hM : ∀ i, c i ≤ M) (j : ℕ) :
    atLeast (exactly c) M j = #{i | j ≤ c i} := by
  rw [atLeast, card_eq_sum_card_fiberwise (f := c) (t := Ico j (M + 1))]
  · refine sum_congr rfl fun k hk => congrArg card ?_
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have := (mem_Ico.1 hk).1
    omega
  · intro i hi
    have h1 := hM i
    have h2 : j ≤ c i := by simpa using hi
    exact mem_coe.2 (mem_Ico.2 ⟨h2, by omega⟩)

/-- The nested sum from level `j` down to level 1, when `u` kinds are already used at the higher
levels: choose which `i` of the `A_j - u` available kinds keep exactly `j` copies. -/
def nestedSum (A : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, u => ∑ i ∈ range (A (j + 1) - u + 1), (A (j + 1) - u).choose i * nestedSum A j (u + i)

theorem atLeast_eq_add {a : ℕ → ℕ} {M j : ℕ} (h : j ≤ M) :
    atLeast a M j = a j + atLeast a M (j + 1) := by
  rw [atLeast, atLeast, sum_eq_sum_Ico_succ_bot (by omega)]

/-- The nested sum below level `j`: with `u` kinds used, it is `(j + 1)^(A_j - u)` times the product
for the smaller sizes. -/
theorem nestedSum_eq (a : ℕ → ℕ) (M : ℕ) : ∀ j ≤ M, ∀ u ≤ atLeast a M j,
    nestedSum (atLeast a M) j u =
      (j + 1) ^ (atLeast a M j - u) * ∏ k ∈ range j, (k + 1) ^ a k := by
  intro j
  induction j with
  | zero => intro _ u _; simp [nestedSum]
  | succ j ih =>
    intro hj u hu
    have hA := atLeast_eq_add (a := a) (M := M) (j := j) (by omega)
    set B := atLeast a M (j + 1)
    calc nestedSum (atLeast a M) (j + 1) u
        = ∑ i ∈ range (B - u + 1), (B - u).choose i *
            ((j + 1) ^ (B - u - i) * ((j + 1) ^ a j * ∏ k ∈ range j, (k + 1) ^ a k)) := by
          rw [nestedSum]
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.1 hi
          rw [ih (by omega) (u + i) (by omega), hA,
            show a j + B - (u + i) = B - u - i + a j by omega, pow_add, mul_assoc]
      _ = (∑ i ∈ range (B - u + 1), 1 ^ i * (j + 1) ^ (B - u - i) * (B - u).choose i) *
            ((j + 1) ^ a j * ∏ k ∈ range j, (k + 1) ^ a k) := by
          rw [sum_mul]
          exact sum_congr rfl fun i _ => by ring
      _ = _ := by
          have h := add_pow 1 (j + 1) (B - u)
          simp only [Nat.cast_id] at h
          rw [prod_range_succ, show j + 1 + 1 = 1 + (j + 1) by ring, h]
          ring

theorem prod_Icc_one (f : ℕ → ℕ) (M : ℕ) : ∏ j ∈ Icc 1 M, f j = ∏ k ∈ range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- The general expression: the nested sum over the levels `M, ..., 1` equals the closed form, the
product of `(j + 1)^(a_j)`. -/
theorem nestedSum_closed (a : ℕ → ℕ) (M : ℕ) :
    nestedSum (atLeast a M) M 0 = ∏ j ∈ Icc 1 M, (j + 1) ^ a j := by
  rw [nestedSum_eq a M M le_rfl 0 (Nat.zero_le _), Nat.sub_zero, atLeast, Nat.Ico_succ_singleton,
    sum_singleton, mul_comm, ← prod_range_succ (fun k => (k + 1) ^ a k), prod_range_succ',
    zero_add, one_pow, mul_one, prod_Icc_one]

omit [DecidableEq ι] in
/-- The product over the kinds, grouped by the number of copies. -/
theorem prod_kinds_eq {c : ι → ℕ} {M : ℕ} (hM : ∀ i, c i ≤ M) :
    ∏ i, (c i + 1) = ∏ j ∈ Icc 1 M, (j + 1) ^ exactly c j := by
  have h : ∏ i, (c i + 1) = ∏ j ∈ range (M + 1), (j + 1) ^ exactly c j := by
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := range (M + 1)) (g := c)
      fun i _ => mem_range.2 (Nat.lt_succ_of_le (hM i))]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const, exactly]
  rw [h, prod_range_succ', zero_add, one_pow, mul_one, prod_Icc_one]

/-- The nested sum counts the combinations, for any number of kinds and copies. -/
theorem card_combinations_eq_nestedSum {c : ι → ℕ} {M : ℕ} (hM : ∀ i, c i ≤ M) :
    #(combinations c) = nestedSum (atLeast (exactly c) M) M 0 := by
  rw [card_combinations, prod_kinds_eq hM, nestedSum_closed]

/-- The second closed form, with the cumulative counts: the product of `(1 + 1/j)^(A_j)`. -/
theorem closed_form_cumulative (a : ℕ → ℕ) (M : ℕ) :
    ∏ j ∈ Icc 1 M, (1 + 1 / (j : ℚ)) ^ atLeast a M j = ∏ j ∈ Icc 1 M, ((j : ℚ) + 1) ^ a j := by
  have htel : ∀ M : ℕ, ∏ j ∈ Icc 1 M, (1 + 1 / (j : ℚ)) = M + 1 := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [prod_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
  induction M with
  | zero => simp
  | succ M ih =>
    have hA : ∀ j ∈ Icc 1 (M + 1), atLeast a (M + 1) j = atLeast a M j + a (M + 1) := fun j hj => by
      rw [atLeast, atLeast, sum_Ico_succ_top (by have := (mem_Icc.1 hj).2; omega)]
    rw [prod_congr rfl fun j hj => by rw [hA j hj, pow_add], prod_mul_distrib, prod_pow, htel,
      prod_Icc_succ_top (by omega), ih, prod_Icc_succ_top (by omega), atLeast, Ico_self, sum_empty,
      pow_zero, mul_one]

open Polynomial in
/-- Counting by number of pieces: the coefficient of `x^n` in the product of `1 + x + ... + x^(c i)`
is the number of combinations with exactly `n` pieces. -/
theorem coeff_generating (c : ι → ℕ) (n : ℕ) :
    (∏ i, ∑ k ∈ range (c i + 1), (X : ℕ[X]) ^ k).coeff n =
      #{v ∈ combinations c | ∑ i, v i = n} := by
  rw [prod_univ_sum, finsetSum_coeff, card_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_pow_eq_pow_sum, coeff_X_pow]
  simp only [eq_comm]

/-- Standard chess: six kinds with two copies and two kinds with one. -/
def chessKinds : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 2, 1, 1]

/-- Standard chess has 2,916 combinations. -/
theorem chess_2916 : #(combinations chessKinds) = 2916 := by
  rw [card_combinations]; decide

/-- The factor of the 2011 bound. -/
theorem chess_original_factor :
    ∑ z ∈ range 7, ∑ y ∈ range (9 - z), Nat.choose 6 z * Nat.choose (8 - z) y = 2916 := by
  decide +kernel

/-- One side without promotions: 54 piece combinations, 486 materials with 0 to 8 pawns, and the
pairs for both sides. -/
theorem chess_side : #(combinations ![2, 2, 2, 1]) = 54 ∧ 9 * 54 = 486 ∧
    486 ^ 2 = 81 * #(combinations chessKinds) := by
  rw [chess_2916, card_combinations]; decide

end ChessUpperBound
