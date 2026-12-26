import ChessUpperBound.Combinations
import ChessUpperBound.HierarchicalSelection

/-!
# The chess count as a case of constrained hierarchical selection

Keeping some copies of each kind is the same as putting every piece into one of two different
containers, "on the board" and "off the board", which both accept every kind. So the count of
combinations is a special case of the count in *Constrained Hierarchical Selection*, where there can
be many containers, containers of one type are identical, and each type accepts only some objects.
-/

namespace ChessUpperBound

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem add_sub_of_le {v c : ι → ℕ} (h : v ≤ c) : v + (c - v) = c :=
  funext fun i => Nat.add_sub_cancel' (h i)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_sub_left (v w : ι → ℕ) : v + w - v = w :=
  funext fun i => Nat.add_sub_cancel_left (n := v i) (m := w i)

/-- With two different containers that accept every kind, the general count is the number of
combinations. -/
theorem fillCount_two_containers (c : ι → ℕ) :
    fillCount (fun _ : Fin 2 => univ) (fun _ => 1) c = #(combinations c) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, fillCount]
  symm
  refine Nat.card_eq_of_bijective (fun v : combinations c =>
    (⟨![{v.1}, {c - v.1}], fun j => by fin_cases j <;> rfl, fun _ _ _ i _ => mem_univ i, by
      rw [Fin.sum_univ_two]
      simpa using add_sub_of_le (mem_combinations.1 v.2)⟩ :
      {P // IsFilling (fun _ : Fin 2 => univ) (fun _ => 1) c P})) ⟨fun v w h => ?_, ?_⟩
  · have h0 := congrFun (congrArg Subtype.val h) 0
    exact Subtype.ext (by simpa using h0)
  · rintro ⟨P, h1, h2, h3⟩
    obtain ⟨v, hv⟩ := Multiset.card_eq_one.1 (h1 0)
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.1 (h1 1)
    have h3' : v + w = c := by
      rw [Fin.sum_univ_two, hv, hw] at h3
      simpa using h3
    refine ⟨⟨v, mem_combinations.2 (h3' ▸ le_self_add)⟩, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j
    · exact hv.symm
    · change {c - v} = P 1
      rw [hw, ← h3', sum_sub_left]

/-- The same count inside the hierarchy of the paper. Add one more type with no objects, and take one
container of each of the last two types: both accept every kind that has objects, and they are
different. Then `T` is the number of combinations. -/
theorem T_eq_combinations {m : ℕ} (c : Fin (m + 1) → ℕ) :
    T (Fin.snoc c 0 : Fin (m + 2) → ℕ)
      (fun j => if j = (Fin.last m).castSucc ∨ j = Fin.last (m + 1) then 1 else 0) =
      #(combinations c) := by
  set n : Fin (m + 2) → ℕ := Fin.snoc c 0 with hn
  set p : Fin (m + 2) := (Fin.last m).castSucc with hp
  set q : Fin (m + 2) := Fin.last (m + 1) with hq
  have hpq : p ≠ q := (Fin.castSucc_lt_last _).ne
  have hnq : n q = 0 := by simp [hn, hq]
  have hcard : #(combinations c) = #(combinations n) := by
    rw [card_combinations, card_combinations, Fin.prod_univ_castSucc (fun i => n i + 1)]
    simp [hn]
  rw [hcard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, T, fillCount]
  symm
  have hsum : ∀ P : Fin (m + 2) → Multiset (Fin (m + 2) → ℕ),
      (∀ j, j ≠ p → j ≠ q → P j = 0) → ∑ j, (P j).sum = (P p).sum + (P q).sum := fun P h => by
    rw [← sum_pair (f := fun j => (P j).sum) hpq]
    symm
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    simp only [mem_insert, mem_singleton, not_or] at hj
    rw [h j hj.1 hj.2, Multiset.sum_zero]
  refine Nat.card_eq_of_bijective (fun v : combinations n =>
    (⟨fun j => if j = p then {v.1} else if j = q then {n - v.1} else 0, ?_, ?_, ?_⟩ :
      {P // IsFilling (fun j => Iic j) _ n P})) ⟨fun v w h => ?_, ?_⟩
  · intro j
    by_cases h1 : j = p
    · simp [h1]
    · by_cases h2 : j = q <;> simp [h1, h2, hpq.symm]
  · intro j w hw i hi
    rw [mem_Iic]
    by_cases h1 : j = p
    · have hw' : w = v.1 := by simpa [h1] using hw
      have hiq : i ≠ q := by
        intro hiq
        have h0 := mem_combinations.1 v.2 q
        rw [hnq] at h0
        exact hi (by rw [hw', hiq]; exact Nat.le_zero.1 h0)
      rw [h1, hp, Fin.le_castSucc_iff, Fin.succ_last]
      exact lt_of_le_of_ne (Fin.le_last i) hiq
    · by_cases h2 : j = q
      · rw [h2]; exact Fin.le_last i
      · simp [h1, h2] at hw
  · rw [hsum _ fun j h1 h2 => by simp [h1, h2]]
    simpa [hpq.symm] using add_sub_of_le (mem_combinations.1 v.2)
  · have h0 := congrFun (congrArg Subtype.val h) p
    exact Subtype.ext (by simpa using h0)
  · rintro ⟨P, h1, h2, h3⟩
    obtain ⟨v, hv⟩ := Multiset.card_eq_one.1 (by simpa using h1 p)
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.1 (by simpa using h1 q)
    have h0 : ∀ j, j ≠ p → j ≠ q → P j = 0 := fun j hj hj' =>
      Multiset.card_eq_zero.1 (by simpa [hj, hj'] using h1 j)
    have h3' : v + w = n := by
      rw [hsum P h0, hv, hw] at h3
      simpa using h3
    refine ⟨⟨v, mem_combinations.2 (h3' ▸ le_self_add)⟩, Subtype.ext (funext fun j => ?_)⟩
    change (if j = p then {v} else if j = q then {n - v} else 0) = P j
    split_ifs with hj hj'
    · rw [hj, hv]
    · rw [hj', hw, ← h3', sum_sub_left]
    · exact (h0 j hj hj').symm

/-- For chess the general count gives 2,916 as well. -/
theorem fillCount_chess :
    fillCount (fun _ : Fin 2 => univ) (fun _ => 1) chessKinds = 2916 := by
  rw [fillCount_two_containers, chess_2916]

end ChessUpperBound
