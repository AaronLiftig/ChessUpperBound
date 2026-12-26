import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# The upper bound on positions, for any board and army (Part 2 and "Other games" in the README)

The board has `r` ranks and `f` files. Each side has one king, up to `P` pawns, and pieces of the
types in `τ`. The three rules of the README define `Valid`, directly on arrangements of men on
squares. The main theorem, `card_valid`, says that the number of valid arrangements is the sum in
the README. `card_valid_grouped` is the faster form that the app uses.
-/

namespace ChessUpperBound

open Finset Nat

/-! ## Definitions -/

/-- The kinds of men: a king, a pawn, or a piece of some type `t`. -/
inductive Kind (τ : Type)
  | king
  | pawn
  | piece (t : τ)
  deriving DecidableEq

/-- A man has a colour (`true` for White, `false` for Black) and a kind. -/
abbrev Man (τ : Type) := Bool × Kind τ

/-- A square is a rank and a file, both numbered from 0. -/
abbrev Square (r f : ℕ) := Fin r × Fin f

/-- An arrangement puts at most one man on each square. Men of the same colour and kind are
identical. -/
abbrev Arrangement (r f : ℕ) (τ : Type) := Square r f → Option (Man τ)

/-- The kinds are a king, a pawn and the piece types, so there are finitely many. -/
def Kind.equivOption (τ : Type) : Option (Option τ) ≃ Kind τ where
  toFun
    | none => .king
    | some none => .pawn
    | some (some t) => .piece t
  invFun
    | .king => none
    | .pawn => some none
    | .piece t => some (some t)
  left_inv x := by rcases x with _ | _ | t <;> rfl
  right_inv k := by cases k <;> rfl

instance {τ : Type} [Fintype τ] : Fintype (Kind τ) := .ofEquiv _ (Kind.equivOption τ)

variable {r f : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The number of men of colour `b` and kind `k` on the board. -/
def count (x : Arrangement r f τ) (b : Bool) (k : Kind τ) : ℕ := #{s | x s = some (b, k)}

/-- The three rules of the README, for at most `P` pawns a side, a starting army with `army t`
pieces of type `t` besides the king and pawns, and pawns that promote to the types in
`promotable`. -/
structure Valid (P : ℕ) (army : τ → ℕ) (promotable : τ → Prop) (x : Arrangement r f τ) :
    Prop where
  /-- Rule 1: each side has exactly one king. -/
  one_king : ∀ b, count x b .king = 1
  /-- Rule 2: no pawn stands on the first or the last rank. -/
  pawn_rank : ∀ s b, x s = some (b, .pawn) → s.1.val ≠ 0 ∧ s.1.val + 1 ≠ r
  /-- Rule 3, the budget: pawns and pieces beyond the starting army come from the `P` pawns. -/
  budget : ∀ b, count x b .pawn + ∑ t, (count x b (.piece t) - army t) ≤ P
  /-- Rule 3, the other types: a type that pawns cannot promote to never gains a piece. -/
  no_promotion : ∀ b t, ¬ promotable t → count x b (.piece t) ≤ army t

instance (P : ℕ) (army : τ → ℕ) (promotable : τ → Prop) [DecidablePred promotable]
    (x : Arrangement r f τ) : Decidable (Valid P army promotable x) :=
  decidable_of_iff ((∀ b, count x b .king = 1) ∧
      (∀ s b, x s = some (b, .pawn) → s.1.val ≠ 0 ∧ s.1.val + 1 ≠ r) ∧
      (∀ b, count x b .pawn + ∑ t, (count x b (.piece t) - army t) ≤ P) ∧
      ∀ b t, ¬ promotable t → count x b (.piece t) ≤ army t)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- One side's material besides its king: the number of pawns, and the number of pieces of each
type. -/
abbrev Material (τ : Type) := ℕ × (τ → ℕ)

/-- The materials that one side can reach by captures and promotions. The ranges only make the set
finite: `mem_feasible` shows that they exclude nothing. -/
def feasible (P : ℕ) (army : τ → ℕ) (promotable : τ → Prop) [DecidablePred promotable] :
    Finset (Material τ) :=
  {W ∈ range (P + 1) ×ˢ Fintype.piFinset fun t => range (army t + P + 1) |
    W.1 + ∑ t, (W.2 t - army t) ≤ P ∧ ∀ t, ¬ promotable t → W.2 t ≤ army t}

theorem mem_feasible {P : ℕ} {army : τ → ℕ} {promotable : τ → Prop} [DecidablePred promotable]
    {W : Material τ} : W ∈ feasible P army promotable ↔
      W.1 + ∑ t, (W.2 t - army t) ≤ P ∧ ∀ t, ¬ promotable t → W.2 t ≤ army t := by
  simp only [feasible, mem_filter, mem_product, mem_range, Fintype.mem_piFinset,
    and_iff_right_iff_imp]
  refine fun h => ⟨by omega, fun t => ?_⟩
  have := single_le_sum (f := fun t => W.2 t - army t) (fun _ _ => Nat.zero_le _) (mem_univ t)
  have h1 := h.1
  omega

/-- The number `n` of kings and other pieces of both sides together. -/
def men (W B : Material τ) : ℕ := 2 + (∑ t, W.2 t + ∑ t, B.2 t)

/-- The product of `c!` over the groups of identical pieces of one side. The king is a group of
one, so it adds a factor of 1. -/
def symmetry (W : Material τ) : ℕ := ∏ t, (W.2 t)!

/-- The term of the README for White's material `W` and Black's material `B`: pawn squares, pawn
colours, piece squares and arrangement. The division is exact by `symmetry_dvd`. -/
def term (r f : ℕ) (W B : Material τ) : ℕ :=
  ((r - 2) * f).choose (W.1 + B.1) * (W.1 + B.1).choose W.1 *
    (r * f - W.1 - B.1).choose (men W B) * ((men W B)! / (symmetry W * symmetry B))

omit [DecidableEq τ] in
/-- The division in the arrangement factor is exact. -/
theorem symmetry_dvd (W B : Material τ) : symmetry W * symmetry B ∣ (men W B)! := by
  have h1 := Nat.prod_factorial_dvd_factorial_sum univ W.2
  have h2 := Nat.prod_factorial_dvd_factorial_sum univ B.2
  exact ((mul_dvd_mul h1 h2).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
    (Nat.factorial_dvd_factorial (by simp [men]))

/-! ## Placing men with prescribed numbers -/

section Placing

variable {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M]

/-- The ways to put men of the kinds in `K` on squares in `U`, with exactly `m k` men of kind `k`,
all of them on squares in `allowed k`. -/
def placements (allowed : M → Finset α) (m : M → ℕ) (U : Finset α) (K : Finset M) :
    Finset (α → Option M) :=
  {x | (∀ s k, x s = some k → k ∈ K ∧ s ∈ U ∧ s ∈ allowed k) ∧
    ∀ k ∈ K, #{s | x s = some k} = m k}

theorem mem_placements {allowed : M → Finset α} {m : M → ℕ} {U : Finset α} {K : Finset M}
    {x : α → Option M} : x ∈ placements allowed m U K ↔
      (∀ s k, x s = some k → k ∈ K ∧ s ∈ U ∧ s ∈ allowed k) ∧
        ∀ k ∈ K, #{s | x s = some k} = m k := by
  simp [placements]

/-- Place the men of one kind first, on some set `T` of squares, and then the others. -/
theorem card_placements_insert (allowed : M → Finset α) (m : M → ℕ) (U : Finset α) {K : Finset M}
    {k : M} (hk : k ∉ K) : #(placements allowed m U (insert k K)) =
      ∑ T ∈ powersetCard (m k) (U ∩ allowed k), #(placements allowed m (U \ T) K) := by
  rw [card_eq_sum_card_fiberwise (f := fun x => ({s | x s = some k} : Finset α))
    (t := powersetCard (m k) (U ∩ allowed k))]
  · refine sum_congr rfl fun T hT => ?_
    obtain ⟨hTU, hTc⟩ := mem_powersetCard.1 hT
    refine card_bij' (fun x _ s => if s ∈ T then none else x s)
      (fun y _ s => if s ∈ T then some k else y s) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hxT⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_placements.1 hx
      have hT' : ∀ s, s ∈ T ↔ x s = some k := fun s => by simp [← hxT]
      refine mem_placements.2 ⟨fun s j hs => ?_, fun j hj => ?_⟩
      · by_cases hsT : s ∈ T
        · simp [hsT] at hs
        · simp only [hsT, ite_false] at hs
          obtain ⟨a, b, c⟩ := h1 s j hs
          refine ⟨(mem_insert.1 a).resolve_left ?_, mem_sdiff.2 ⟨b, hsT⟩, c⟩
          rintro rfl
          exact hsT ((hT' s).2 hs)
      · rw [← h2 j (mem_insert_of_mem hj)]
        congr 1
        ext s
        simp only [mem_filter, mem_univ, true_and]
        by_cases hsT : s ∈ T
        · have : k ≠ j := fun h => hk (h ▸ hj)
          simp [hsT, (hT' s).1 hsT, this]
        · simp [hsT]
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_placements.1 hy
      have hyT : ∀ s ∈ T, ∀ j, y s ≠ some j := fun s hs j h =>
        (mem_sdiff.1 (h1 s j h).2.1).2 hs
      have hfib : ({s | (if s ∈ T then some k else y s) = some k} : Finset α) = T := by
        ext s
        simp only [mem_filter, mem_univ, true_and]
        by_cases hsT : s ∈ T
        · simp [hsT]
        · simp only [hsT, ite_false, iff_false]
          exact fun h => hk (h1 s k h).1
      refine mem_filter.2 ⟨mem_placements.2 ⟨fun s j hs => ?_, fun j hj => ?_⟩, hfib⟩
      · by_cases hsT : s ∈ T
        · simp only [hsT, ite_true, Option.some.injEq] at hs
          subst hs
          exact ⟨mem_insert_self _ _, mem_inter.1 (hTU hsT)⟩
        · simp only [hsT, ite_false] at hs
          obtain ⟨a, b, c⟩ := h1 s j hs
          exact ⟨mem_insert_of_mem a, (mem_sdiff.1 b).1, c⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rw [hfib, hTc]
        · rw [← h2 j hj]
          congr 1
          ext s
          simp only [mem_filter, mem_univ, true_and]
          by_cases hsT : s ∈ T
          · have : k ≠ j := fun h => hk (h ▸ hj)
            simp [hsT, this, hyT s hsT j]
          · simp [hsT]
    · intro x hx
      obtain ⟨-, hxT⟩ := mem_filter.1 hx
      funext s
      by_cases hsT : s ∈ T
      · have : x s = some k := by simpa [← hxT] using hsT
        simp [hsT, this]
      · simp [hsT]
    · intro y hy
      obtain ⟨h1, -⟩ := mem_placements.1 hy
      funext s
      by_cases hsT : s ∈ T
      · simp only [hsT, ite_true]
        rcases h : y s with _ | j
        · rfl
        · exact absurd hsT (mem_sdiff.1 (h1 s j h).2.1).2
      · simp [hsT]
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_placements.1 (mem_coe.1 hx)
    refine mem_coe.2 (mem_powersetCard.2 ⟨fun s hs => ?_, h2 k (mem_insert_self _ _)⟩)
    exact mem_inter.2 (h1 s k (by simpa using hs)).2

/-- When every kind may stand anywhere, the men can be placed in
`u (u - 1) ... (u - n + 1) / ∏ (m k)!` ways, where `u` is the number of squares and `n` the number
of men. -/
theorem card_placements_free (allowed : M → Finset α) (m : M → ℕ) (K : Finset M)
    (hK : ∀ k ∈ K, allowed k = univ) (U : Finset α) :
    #(placements allowed m U K) * ∏ k ∈ K, (m k)! = (#U).descFactorial (∑ k ∈ K, m k) := by
  induction K using Finset.induction_on generalizing U with
  | empty =>
    have : placements allowed m U ∅ = {fun _ => none} := by
      ext x
      simp only [mem_placements, notMem_empty, false_and, imp_false, mem_singleton]
      constructor
      · intro h
        funext s
        exact Option.eq_none_iff_forall_ne_some.2 (h.1 s)
      · rintro rfl
        simp
    simp [this]
  | insert k K hk ih =>
    have hK' := fun j hj => hK j (mem_insert_of_mem hj)
    rw [card_placements_insert _ _ _ hk, prod_insert hk, sum_insert hk,
      hK k (mem_insert_self _ _), inter_univ]
    calc _ = ∑ T ∈ powersetCard (m k) U,
          (m k)! * (#(placements allowed m (U \ T) K) * ∏ j ∈ K, (m j)!) := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = ∑ T ∈ powersetCard (m k) U, (m k)! * (#U - m k).descFactorial (∑ j ∈ K, m j) := by
          refine sum_congr rfl fun T hT => ?_
          obtain ⟨hT, hc⟩ := mem_powersetCard.1 hT
          rw [ih hK', card_sdiff_of_subset hT, hc]
      _ = _ := by
          rw [sum_const, card_powersetCard, smul_eq_mul, ← mul_assoc, mul_comm (choose _ _),
            ← Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
            ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right (m k) _),
            Nat.add_sub_cancel_left]

end Placing

/-! ## The formula -/

/-- The squares where a pawn may stand. -/
def pawnSquares (r f : ℕ) : Finset (Square r f) := {s | s.1.val ≠ 0 ∧ s.1.val + 1 ≠ r}

/-- There are `(r - 2) f` pawn squares. With fewer than two ranks there are none, and the
subtraction of natural numbers also gives 0. -/
theorem card_pawnSquares (r f : ℕ) : #(pawnSquares r f) = (r - 2) * f := by
  have h : pawnSquares r f = ({i : Fin r | i.val ≠ 0 ∧ i.val + 1 ≠ r} : Finset _) ×ˢ univ := by
    ext s; simp [pawnSquares]
  rw [h, card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  match r with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    have : ({i : Fin (n + 2) | i.val ≠ 0 ∧ i.val + 1 ≠ n + 2} : Finset _) =
        (univ.erase 0).erase (Fin.last (n + 1)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff,
        Fin.val_last, Fin.val_zero]
      omega
    rw [this, card_erase_of_mem (by simp [Fin.ext_iff]), card_erase_of_mem (mem_univ _)]
    simp

/-- The squares where a man may stand: pawns are confined to `pawnSquares`. -/
def allowed (r f : ℕ) (k : Man τ) : Finset (Square r f) :=
  if k.2 = .pawn then pawnSquares r f else univ

/-- The number of men of each colour and kind when White has material `W` and Black has `B`. -/
def numbers (W B : Material τ) (k : Man τ) : ℕ :=
  match k.2 with
  | .king => 1
  | .pawn => (cond k.1 W B).1
  | .piece t => (cond k.1 W B).2 t

/-- The material of one side in an arrangement. -/
def material (x : Arrangement r f τ) (b : Bool) : Material τ :=
  (count x b .pawn, fun t => count x b (.piece t))

omit [DecidableEq τ] in
@[to_additive]
theorem prod_kind {R : Type} [CommMonoid R] (g : Kind τ → R) :
    ∏ k, g k = g .king * (g .pawn * ∏ t, g (.piece t)) := by
  rw [← Equiv.prod_comp (Kind.equivOption τ), Fintype.prod_option, Fintype.prod_option]
  rfl

/-- The men that are not pawns. -/
def nonPawns (τ : Type) [Fintype τ] [DecidableEq τ] : Finset (Man τ) := {k | k.2 ≠ .pawn}

@[to_additive]
theorem prod_nonPawns {R : Type} [CommMonoid R] (g : Man τ → R) :
    ∏ k ∈ nonPawns τ, g k = (g (true, .king) * ∏ t, g (true, .piece t)) *
      (g (false, .king) * ∏ t, g (false, .piece t)) := by
  rw [nonPawns, prod_filter, Fintype.prod_prod_type, Fintype.prod_bool, prod_kind, prod_kind]
  simp

/-- The number of ways to place exactly the materials `W` and `B` is the term of the README. -/
theorem card_placements_term (W B : Material τ) :
    #(placements (allowed r f) (numbers W B) univ univ) = term r f W B := by
  have huniv : (univ : Finset (Man τ)) =
      insert (true, .pawn) (insert (false, .pawn) (nonPawns τ)) := by
    ext ⟨b, k⟩
    cases b <;> cases k <;> simp [nonPawns]
  have hfree : ∀ U : Finset (Square r f),
      #(placements (allowed r f) (numbers W B) U (nonPawns τ)) =
        (#U).choose (men W B) * ((men W B)! / (symmetry W * symmetry B)) := fun U => by
    have h := card_placements_free (allowed r f) (numbers W B) (nonPawns τ)
      (fun k hk => ite_eq_right (mem_filter.1 hk).2) U
    have hs : ∑ k ∈ nonPawns τ, numbers W B k = men W B := by
      rw [sum_nonPawns]; simp only [numbers, men, cond]; ring
    have hp : ∏ k ∈ nonPawns τ, (numbers W B k)! = symmetry W * symmetry B := by
      rw [prod_nonPawns]; simp [numbers, symmetry]
    have hpos : 0 < symmetry W * symmetry B :=
      Nat.mul_pos (prod_pos fun _ _ => factorial_pos _) (prod_pos fun _ _ => factorial_pos _)
    rw [hs, hp, Nat.descFactorial_eq_factorial_mul_choose] at h
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [h, mul_assoc, Nat.div_mul_cancel (symmetry_dvd W B), mul_comm]
  have hW : numbers W B (true, .pawn) = W.1 := rfl
  have hB : numbers W B (false, .pawn) = B.1 := rfl
  have hA : ∀ b, allowed (τ := τ) r f (b, .pawn) = pawnSquares r f := fun b => ite_eq_left rfl
  have hu : #(univ : Finset (Square r f)) = r * f := by simp
  rw [huniv, card_placements_insert _ _ _ (by simp [nonPawns]), hW, hA, univ_inter]
  have hin : ∀ T ∈ powersetCard W.1 (pawnSquares r f),
      #(placements (allowed r f) (numbers W B) (univ \ T) (insert (false, .pawn) (nonPawns τ))) =
        ((r - 2) * f - W.1).choose B.1 * ((r * f - W.1 - B.1).choose (men W B) *
          ((men W B)! / (symmetry W * symmetry B))) := fun T hT => by
    obtain ⟨hT, hTc⟩ := mem_powersetCard.1 hT
    rw [card_placements_insert _ _ _ (by simp [nonPawns]), hB, hA]
    have hE : (univ \ T) ∩ pawnSquares r f = pawnSquares r f \ T := by ext; simp [and_comm]
    rw [hE, sum_congr rfl (g := fun _ => (r * f - W.1 - B.1).choose (men W B) *
          ((men W B)! / (symmetry W * symmetry B))), sum_const, card_powersetCard,
      card_sdiff_of_subset hT, hTc, card_pawnSquares, smul_eq_mul]
    intro T' hT'
    obtain ⟨hT', hTc'⟩ := mem_powersetCard.1 hT'
    rw [hfree, card_sdiff_of_subset, card_sdiff_of_subset (subset_univ _), hu, hTc, hTc']
    exact hT'.trans (sdiff_subset_sdiff (subset_univ _) le_rfl)
  rw [sum_congr rfl hin, sum_const, card_powersetCard, card_pawnSquares, smul_eq_mul, term,
    ← mul_assoc, ← mul_assoc]
  congr 2
  rw [Nat.choose_mul (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable (r f) (P : ℕ) (army : τ → ℕ) (promotable : τ → Prop) [DecidablePred promotable]

/-- The formula of the README, for every board and every army: the number of arrangements that
satisfy the three rules is the sum of the terms over the feasible materials of both sides. -/
theorem card_valid :
    #{x : Arrangement r f τ | Valid P army promotable x} =
      ∑ W ∈ feasible P army promotable, ∑ B ∈ feasible P army promotable, term r f W B := by
  rw [← sum_product', card_eq_sum_card_fiberwise (f := fun x => (material x true, material x false))
    (t := feasible P army promotable ×ˢ feasible P army promotable)]
  · refine sum_congr rfl fun ⟨W, B⟩ hWB => ?_
    obtain ⟨hW, hB⟩ := mem_product.1 hWB
    rw [← card_placements_term]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_placements, Prod.mk.injEq, forall_const]
    constructor
    · rintro ⟨hx, rfl, rfl⟩
      refine ⟨fun s k hs => ?_, fun ⟨b, k⟩ => ?_⟩
      · unfold allowed
        split_ifs with hk
        · obtain ⟨b, k⟩ := k
          obtain rfl : k = .pawn := hk
          simpa [pawnSquares] using hx.pawn_rank s b hs
        · exact mem_univ _
      · cases k with
        | king => exact hx.one_king b
        | pawn => cases b <;> rfl
        | piece t => cases b <;> rfl
    · rintro ⟨h1, h2⟩
      have hmW : material x true = W :=
        Prod.ext (h2 (true, .pawn)) (funext fun t => h2 (true, .piece t))
      have hmB : material x false = B :=
        Prod.ext (h2 (false, .pawn)) (funext fun t => h2 (false, .piece t))
      have hm : ∀ b, material x b ∈ feasible P army promotable := by
        rintro (_ | _)
        · rwa [hmB]
        · rwa [hmW]
      refine ⟨⟨fun b => h2 (b, .king), fun s b hs => ?_, fun b => (mem_feasible.1 (hm b)).1,
        fun b => (mem_feasible.1 (hm b)).2⟩, hmW, hmB⟩
      simpa [allowed, pawnSquares] using h1 s _ hs
  · intro x hx
    have hx : Valid P army promotable x := by simpa using hx
    exact mem_coe.2 (mem_product.2 ⟨mem_feasible.2 ⟨hx.budget true, hx.no_promotion true⟩,
      mem_feasible.2 ⟨hx.budget false, hx.no_promotion false⟩⟩)

/-! ## The grouped sum -/

/-- The common denominator `D`: the product of the factorials of the largest number of pieces of
each type that one side can have. -/
def denominator : ℕ := ∏ t, (army t + if promotable t then P else 0)!

/-- The weight of a group: the sum of `D / ∏ c!` over the feasible materials with `p` pawns and
`n` pieces besides the king. -/
def sideWeight (p n : ℕ) : ℕ :=
  ∑ W ∈ feasible P army promotable with W.1 = p ∧ ∑ t, W.2 t = n,
    denominator P army promotable / symmetry W

variable {P army promotable} in
/-- The division in each weight is exact. -/
theorem symmetry_dvd_denominator {W : Material τ} (hW : W ∈ feasible P army promotable) :
    symmetry W ∣ denominator P army promotable := by
  obtain ⟨h1, h2⟩ := mem_feasible.1 hW
  refine prod_dvd_prod_of_dvd _ _ fun t _ => factorial_dvd_factorial ?_
  have := single_le_sum (f := fun t => W.2 t - army t) (fun _ _ => Nat.zero_le _) (mem_univ t)
  split_ifs with h
  · omega
  · exact h2 t h

/-- A sum over the feasible materials, grouped by the number of pawns and the number of pieces. -/
theorem sum_feasible_grouped (g : ℕ → ℕ → Material τ → ℕ) :
    ∑ W ∈ feasible P army promotable, g W.1 (∑ t, W.2 t) W =
      ∑ q ∈ range (P + 1) ×ˢ range (∑ t, army t + P + 1),
        ∑ W ∈ feasible P army promotable with W.1 = q.1 ∧ ∑ t, W.2 t = q.2, g q.1 q.2 W := by
  rw [← sum_fiberwise_of_maps_to (g := fun W : Material τ => (W.1, ∑ t, W.2 t))
    (t := range (P + 1) ×ˢ range (∑ t, army t + P + 1))]
  · refine sum_congr rfl fun q _ => ?_
    simp only [Prod.ext_iff]
    refine sum_congr rfl fun W hW => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hW
    rw [h1, h2]
  · intro W hW
    have h1 := (mem_feasible.1 hW).1
    have h2 : ∑ t, W.2 t ≤ ∑ t, army t + ∑ t, (W.2 t - army t) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun t _ => by omega
    simp only [mem_product, mem_range]
    omega

/-- The grouped form of the formula, as the app computes it. The pairs of materials are grouped by
the pawns `q.1`, `q'.1` and the pieces `q.2`, `q'.2` of each side, and both sides of the equation
are multiplied by `D ^ 2`. -/
theorem card_valid_grouped :
    #{x : Arrangement r f τ | Valid P army promotable x} * denominator P army promotable ^ 2 =
      ∑ q ∈ range (P + 1) ×ˢ range (∑ t, army t + P + 1),
        ∑ q' ∈ range (P + 1) ×ˢ range (∑ t, army t + P + 1),
          ((r - 2) * f).choose (q.1 + q'.1) * (q.1 + q'.1).choose q.1 *
            (r * f - q.1 - q'.1).descFactorial (2 + (q.2 + q'.2)) *
              (sideWeight P army promotable q.1 q.2 * sideWeight P army promotable q'.1 q'.2) := by
  set D := denominator P army promotable
  let c (p n p' n' : ℕ) : ℕ := ((r - 2) * f).choose (p + p') * (p + p').choose p *
    (r * f - p - p').descFactorial (2 + (n + n'))
  have hterm : ∀ W ∈ feasible P army promotable, ∀ B ∈ feasible P army promotable,
      term r f W B * D ^ 2 = c W.1 (∑ t, W.2 t) B.1 (∑ t, B.2 t) *
        ((D / symmetry W) * (D / symmetry B)) := fun W hW B hB => by
    obtain ⟨a, ha⟩ := symmetry_dvd_denominator hW
    obtain ⟨b, hb⟩ := symmetry_dvd_denominator hB
    obtain ⟨d, hd⟩ := symmetry_dvd W B
    have hsW : 0 < symmetry W := prod_pos fun _ _ => factorial_pos _
    have hsB : 0 < symmetry B := prod_pos fun _ _ => factorial_pos _
    have e1 : D / symmetry W = a := by rw [show D = _ from ha, Nat.mul_div_cancel_left _ hsW]
    have e2 : D / symmetry B = b := by rw [show D = _ from hb, Nat.mul_div_cancel_left _ hsB]
    have e3 : D ^ 2 = (symmetry W * a) * (symmetry B * b) := by
      rw [sq]; exact congrArg₂ (· * ·) ha hb
    rw [e1, e2, e3, term, hd, Nat.mul_div_cancel_left _ (Nat.mul_pos hsW hsB)]
    simp only [c]
    rw [show 2 + (∑ t, W.2 t + ∑ t, B.2 t) = men W B from rfl,
      Nat.descFactorial_eq_factorial_mul_choose, hd]
    ring
  rw [card_valid, sum_mul]
  calc _ = ∑ W ∈ feasible P army promotable, ∑ B ∈ feasible P army promotable,
        c W.1 (∑ t, W.2 t) B.1 (∑ t, B.2 t) * ((D / symmetry W) * (D / symmetry B)) :=
        sum_congr rfl fun W hW => by rw [sum_mul]; exact sum_congr rfl (hterm W hW)
    _ = ∑ W ∈ feasible P army promotable,
        ∑ q' ∈ range (P + 1) ×ˢ range (∑ t, army t + P + 1),
          c W.1 (∑ t, W.2 t) q'.1 q'.2 *
            ((D / symmetry W) * sideWeight P army promotable q'.1 q'.2) := by
        refine sum_congr rfl fun W _ => ?_
        rw [sum_feasible_grouped P army promotable
          (fun p n B => c W.1 (∑ t, W.2 t) p n * ((D / symmetry W) * (D / symmetry B)))]
        exact sum_congr rfl fun q' _ => by rw [← mul_sum, ← mul_sum]; rfl
    _ = _ := by
        rw [sum_feasible_grouped P army promotable (fun p n W =>
          ∑ q' ∈ range (P + 1) ×ˢ range (∑ t, army t + P + 1), c p n q'.1 q'.2 *
            ((D / symmetry W) * sideWeight P army promotable q'.1 q'.2))]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun q' _ => ?_
        rw [← mul_sum, ← sum_mul]
        rfl

end ChessUpperBound
