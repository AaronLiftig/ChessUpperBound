import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Constrained hierarchical selection (counting paper)

The objects of one type are identical, so the contents of a container are a vector of counts, and
the containers of one type are identical, so a filling of them is a multiset of such vectors.
`T` counts fillings in that sense. Theorem 1 of the paper is `theorem_one`; it is proved for
arbitrary constraints first (`fillCount_eq_coeff`).
-/

namespace ChessUpperBound

open Equiv MvPowerSeries
open scoped Nat Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The objects being counted (section 1) -/

/-- Section 1: a valid distribution. `P j` is the multiset of contents of the containers of type
`j`; there are `s j` of them, each holds only objects of the types in `A j`, and the contents of
all containers add up to `n`, the number of objects of each type. -/
def IsFilling (A : κ → Finset ι) (s : κ → ℕ) (n : ι → ℕ) (P : κ → Multiset (ι → ℕ)) : Prop :=
  (∀ j, (P j).card = s j) ∧ (∀ j, ∀ v ∈ P j, ∀ i, v i ≠ 0 → i ∈ A j) ∧ ∑ j, (P j).sum = n

/-- The number of valid distributions when a container of type `j` may hold the types in `A j`
(section 5, "Arbitrary constraints"). -/
noncomputable def fillCount (A : κ → Finset ι) (s : κ → ℕ) (n : ι → ℕ) : ℕ :=
  Nat.card {P // IsFilling A s n P}

/-- Section 2: `T n s` is the number of valid distributions under the hierarchical constraint, where
a container of type `j` holds objects of types at most `j`. -/
noncomputable def T {m : ℕ} (n s : Fin m → ℕ) : ℕ := fillCount (fun j => Finset.Iic j) s n

/-! ### Counting generating functions -/

/-- The generating function that lists the elements of `X` by weight: the coefficient at `e` is the
number of elements of weight `e`. -/
noncomputable def listing {X : Type} (w : X → ι →₀ ℕ) : MvPowerSeries ι ℚ :=
  fun e => (Nat.card {x // w x = e} : ℚ)

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of `listing`. -/
theorem coeff_listing {X : Type} (w : X → ι →₀ ℕ) (e : ι →₀ ℕ) :
    coeff e (listing w) = (Nat.card {x // w x = e} : ℚ) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A bijection that keeps weights keeps the generating function. -/
theorem listing_congr {X Y : Type} (f : X ≃ Y) (w : X → ι →₀ ℕ) (w' : Y → ι →₀ ℕ)
    (h : ∀ x, w' (f x) = w x) : listing w = listing w' := by
  ext e
  rw [coeff_listing, coeff_listing]
  congr 1
  exact Nat.card_congr (f.subtypeEquiv fun x => by rw [h])

omit [Fintype ι] in
/-- Choosing one element from each `X j` with total weight `e` is the same as first splitting `e`
among the `j` and then choosing elements of those weights. -/
theorem split_bijective {X : κ → Type} (w : ∀ j, X j → ι →₀ ℕ) (e : ι →₀ ℕ) :
    Function.Bijective (fun y : (Σ l : Finset.finsuppAntidiag (Finset.univ : Finset κ) e,
        ∀ j, {x // w j x = l.1 j}) =>
      (⟨fun j => (y.2 j).1, by
        refine Eq.trans ?_ (Finset.mem_finsuppAntidiag.1 y.1.2).1
        exact Finset.sum_congr rfl fun j _ => (y.2 j).2⟩ :
        {x : ∀ j, X j // ∑ j, w j (x j) = e})) := by
  constructor
  · rintro ⟨⟨l, hl⟩, x⟩ ⟨⟨l', hl'⟩, x'⟩ h
    have h' : ∀ j, (x j).1 = (x' j).1 := fun j => congrFun (congrArg Subtype.val h) j
    have : l = l' := by
      ext1 j
      rw [← (x j).2, ← (x' j).2, h' j]
    subst this
    congr
    funext j
    exact Subtype.ext (h' j)
  · rintro ⟨x, hx⟩
    refine ⟨⟨⟨Finsupp.equivFunOnFinite.symm fun j => w j (x j), ?_⟩, fun j => ⟨x j, rfl⟩⟩, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨hx, Finset.subset_univ _⟩

omit [Fintype ι] in
/-- If each weight is taken finitely often in every factor, the same holds for the product. -/
theorem finite_pi_weight {X : κ → Type} (w : ∀ j, X j → ι →₀ ℕ)
    (hw : ∀ j e, Finite {x // w j x = e}) (e : ι →₀ ℕ) :
    Finite {x : ∀ j, X j // ∑ j, w j (x j) = e} :=
  Finite.of_surjective _ (split_bijective w e).2

omit [Fintype ι] in
/-- Independent choices multiply generating functions: the first step of the proof of Theorem 1. -/
theorem prod_listing {X : κ → Type} (w : ∀ j, X j → ι →₀ ℕ)
    (hw : ∀ j e, Finite {x // w j x = e}) :
    ∏ j, listing (w j) = listing (fun x : ∀ j, X j => ∑ j, w j (x j)) := by
  ext e
  have : ∀ (l : Finset.finsuppAntidiag (Finset.univ : Finset κ) e) (j : κ),
      Finite {x // w j x = l.1 j} := fun l j => hw j _
  rw [coeff_prod, coeff_listing, ← Nat.card_eq_of_bijective _ (split_bijective w e),
    Nat.card_sigma, ← Finset.sum_coe_sort]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Nat.card_pi]
  push_cast
  rfl

/-! ### Burnside's lemma for identical containers -/

section Burnside

variable {C : Type} (w : C → ι →₀ ℕ) (s : ℕ)

/-- Fillings of `s` labeled containers with total contents `e`. -/
abbrev Labeled (e : ι →₀ ℕ) : Type := {f : Fin s → C // ∑ x, w (f x) = e}

/-- Permutations of the containers act on labeled fillings. -/
instance (e : ι →₀ ℕ) : MulAction (Perm (Fin s)) (Labeled w s e) where
  smul σ f := ⟨fun x => f.1 (σ⁻¹ x), by
    exact (Equiv.sum_comp σ⁻¹ fun x => w (f.1 x)).trans f.2⟩
  one_smul f := rfl
  mul_smul σ τ f := Subtype.ext <| funext fun x => by
    change f.1 ((σ * τ)⁻¹ x) = f.1 (τ⁻¹ (σ⁻¹ x))
    rw [mul_inv_rev]; rfl

omit [Fintype ι] [DecidableEq ι] in
/-- How a permutation of the containers acts. -/
theorem smul_labeled_apply (e : ι →₀ ℕ) (σ : Perm (Fin s)) (f : Labeled w s e) (x : Fin s) :
    (σ • f).1 x = f.1 (σ⁻¹ x) := rfl

/-- Two labelings of the same multiset differ by a permutation. -/
theorem exists_perm_of_map_eq {α : Type} [Fintype α] {f g : α → C}
    (h : (Finset.univ : Finset α).val.map f = Finset.univ.val.map g) :
    ∃ σ : Perm α, ∀ x, g (σ x) = f x := by
  classical
  have key : ∀ c, Nonempty ({x // f x = c} ≃ {x // g x = c}) := fun c => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simpa [Finset.card, Finset.filter, eq_comm] using this
  have k := fun c => (key c).some
  refine ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight k)).trans
    (Equiv.sigmaFiberEquiv g), fun x => ?_⟩
  exact (k (f x) ⟨x, rfl⟩).2

/-- Fillings of `s` identical containers with total contents `e`. -/
abbrev Unlabeled (e : ι →₀ ℕ) : Type := {M : Multiset C // M.card = s ∧ (M.map w).sum = e}

/-- The two models of identical containers agree: orbits of labeled fillings under permutations of
the containers correspond to multisets of contents. -/
noncomputable def orbitsEquivUnlabeled (e : ι →₀ ℕ) :
    MulAction.orbitRel.Quotient (Perm (Fin s)) (Labeled w s e) ≃ Unlabeled w s e :=
  Equiv.ofBijective
    (Quotient.lift (fun f => ⟨Finset.univ.val.map f.1, by simp, by
        rw [Multiset.map_map]; exact f.2⟩) (by
      rintro f g ⟨σ, rfl⟩
      apply Subtype.ext
      have := Multiset.map_univ_val_equiv σ⁻¹
      change Finset.univ.val.map (fun x => g.1 (σ⁻¹ x)) = Finset.univ.val.map g.1
      conv_rhs => rw [← this, Multiset.map_map]
      rfl)) (by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      have h' : Finset.univ.val.map f.1 = Finset.univ.val.map g.1 := congrArg Subtype.val h
      obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq h'
      refine Quotient.sound ⟨σ⁻¹, Subtype.ext (funext fun x => ?_)⟩
      change g.1 (σ⁻¹⁻¹ x) = f.1 x
      rw [inv_inv, hσ]
    · rintro ⟨M, rfl, hM⟩
      obtain ⟨l, rfl⟩ := Quot.exists_rep M
      have h : (Finset.univ : Finset (Fin l.length)).val.map l.get = (l : Multiset C) := by
        simp [Fin.univ_val_map]
      refine ⟨Quotient.mk _ ⟨l.get, ?_⟩, Subtype.ext h⟩
      rw [← hM]
      change _ = ((l : Multiset C).map w).sum
      rw [← h, Multiset.map_map]
      rfl)

omit [Fintype ι] in
/-- Burnside's lemma applied to each monomial: `s!` times the number of fillings of identical
containers is the sum over permutations of the number of labeled fillings that they fix. -/
theorem burnside (hw : ∀ e, Finite {c // w c = e}) (e : ι →₀ ℕ) :
    Nat.card (Unlabeled w s e) * s ! =
      ∑ σ : Perm (Fin s), Nat.card {f : {f : Fin s → C // ∀ x, f (σ x) = f x} //
        ∑ x, w (f.1 x) = e} := by
  classical
  have : Finite (Labeled w s e) := finite_pi_weight (fun _ : Fin s => w) (fun _ => hw) e
  have := Fintype.ofFinite (Labeled w s e)
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Perm (Fin s)) (Labeled w s e))
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin s)) (Labeled w s e)
  rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    Nat.card_congr (orbitsEquivUnlabeled w s e)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun f => ⟨⟨f.1.1, fun x => ?_⟩, f.1.2⟩,
    fun f => ⟨⟨f.1.1, f.2⟩, Subtype.ext (funext fun x => ?_)⟩, fun _ => rfl, fun _ => rfl⟩
  · have := congrFun (congrArg Subtype.val f.2) (σ x)
    rw [smul_labeled_apply] at this
    simpa using this.symm
  · change f.1.1 (σ⁻¹ x) = f.1.1 x
    rw [← f.1.2]; simp

end Burnside

/-! ### Fixed fillings and cycles -/

section Cycles

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The cycles of a permutation, fixed points included. -/
abbrev Cycles (σ : Perm α) : Type := Quotient (Perm.SameCycle.setoid σ)

/-- The cycles of a permutation are finite in number. -/
noncomputable instance (σ : Perm α) : Fintype (Cycles σ) := by
  classical
  exact Fintype.ofFinite _

/-- The length of a cycle. -/
noncomputable def cycleLength {α : Type} (σ : Perm α) (q : Cycles σ) : ℕ :=
  Nat.card {x // (Quotient.mk _ x : Cycles σ) = q}

omit [DecidableEq α] in
/-- Cycles are not empty. -/
theorem cycleLength_ne_zero (σ : Perm α) (q : Cycles σ) : cycleLength σ q ≠ 0 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have : Nonempty {y // (Quotient.mk _ y : Cycles σ) = Quotient.mk _ x} := ⟨⟨x, rfl⟩⟩
  exact Nat.card_pos.ne'

/-- The length of the cycle of a moved point. -/
theorem cycleLength_of_mem {σ c : Perm α} (hc : c ∈ σ.cycleFactorsFinset) {x : α}
    (hx : x ∈ c.supportFinset) : cycleLength σ (Quotient.mk _ x) = #c.supportFinset := by
  have h := Perm.cycle_is_cycleOf hx hc
  have hxs : x ∈ σ.supportFinset := Perm.mem_cycleFactorsFinset_supportFinset_le hc hx
  classical
  rw [cycleLength, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext y
  rw [h, Perm.mem_supportFinset_cycleOf_iff, Finset.mem_filter, Quotient.eq]
  exact ⟨fun hy => ⟨Perm.SameCycle.symm hy.2, hxs⟩, fun hy => ⟨Finset.mem_univ _, hy.1.symm⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- The length of the cycle of a fixed point. -/
theorem cycleLength_of_fixed {σ : Perm α} {x : α} (hx : σ x = x) :
    cycleLength σ (Quotient.mk _ x) = 1 := by
  rw [cycleLength, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨x, rfl⟩⟩⟩
  have key : ∀ y, (Quotient.mk _ y : Cycles σ) = Quotient.mk _ x → y = x := fun y hy => by
    have : σ.SameCycle x y := Perm.SameCycle.symm (Quotient.eq.1 hy)
    exact ((this.eq_of_left hx)).symm
  rw [key _ a.2, key _ b.2]

/-- A product over the cycles of `σ` is a product over the parts of its cycle type. -/
theorem prod_cycles {M : Type} [CommMonoid M] (σ : Perm α) (P : ℕ → M) :
    ∏ q : Cycles σ, P (cycleLength σ q) = (σ.partition.parts.map P).prod := by
  have hne : ∀ c : σ.cycleFactorsFinset, ∃ x, x ∈ c.1.supportFinset := fun c =>
    ((Perm.mem_cycleFactorsFinset_iff.1 c.2).1).nonempty_supportFinset
  choose r hr using hne
  let Φ : σ.cycleFactorsFinset ⊕ {x // σ x = x} → Cycles σ :=
    Sum.elim (fun c => Quotient.mk _ (r c)) fun x => Quotient.mk _ x.1
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro (c | x) (d | y) h
      · have h' : σ.SameCycle (r c) (r d) := Quotient.eq.1 h
        rw [Sum.inl.injEq]
        apply Subtype.ext
        rw [Perm.cycle_is_cycleOf (hr c) c.2, Perm.cycle_is_cycleOf (hr d) d.2, h'.cycleOf_eq]
      · have h' : σ.SameCycle (r c) y.1 := Quotient.eq.1 h
        have h1 := Perm.mem_cycleFactorsFinset_supportFinset_le c.2 (hr c)
        rw [h'.mem_supportFinset_iff, Perm.mem_supportFinset_iff] at h1
        exact absurd y.2 h1
      · have h' : σ.SameCycle x.1 (r d) := Quotient.eq.1 h
        have h1 := Perm.mem_cycleFactorsFinset_supportFinset_le d.2 (hr d)
        rw [← h'.mem_supportFinset_iff, Perm.mem_supportFinset_iff] at h1
        exact absurd x.2 h1
      · have h' : σ.SameCycle x.1 y.1 := Quotient.eq.1 h
        exact congrArg _ (Subtype.ext (h'.eq_of_left x.2))
    · intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      by_cases hx : σ x = x
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
      · have hc : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
          Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_supportFinset_iff.2 hx)
        refine ⟨Sum.inl ⟨_, hc⟩, Quotient.sound ?_⟩
        exact ((Perm.mem_supportFinset_cycleOf_iff.1 (hr ⟨_, hc⟩)).1).symm
  rw [← Fintype.prod_bijective Φ hΦ (fun j => P (cycleLength σ (Φ j))) _ fun _ => rfl,
    Fintype.prod_sum_type, Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, Perm.cycleType_def, Multiset.map_map]
  congr 1
  · change _ = ∏ c ∈ σ.cycleFactorsFinset, P (#c.supportFinset)
    rw [← Finset.prod_coe_sort σ.cycleFactorsFinset]
    exact Finset.prod_congr rfl fun c _ => congrArg P (cycleLength_of_mem c.2 (hr c))
  · rw [Finset.prod_congr rfl fun (x : {x // σ x = x}) _ =>
      (congrArg P (cycleLength_of_fixed x.2) : P (cycleLength σ (Φ (Sum.inr x))) = P 1),
      Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
    congr 1
    rw [← Finset.card_compl]
    congr 1
    ext x
    simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
/-- A filling fixed by `σ` is one that is constant on each cycle, so it is a choice of contents for
each cycle, and a cycle of length `k` counts its contents `k` times. -/
theorem listing_fixed {C : Type} (w : C → ι →₀ ℕ) (σ : Perm α) :
    listing (fun f : {f : α → C // ∀ x, f (σ x) = f x} => ∑ x, w (f.1 x)) =
      listing (fun g : Cycles σ → C => ∑ q, cycleLength σ q • w (g q)) := by
  classical
  have hconst : ∀ f : {f : α → C // ∀ x, f (σ x) = f x}, ∀ x y, σ.SameCycle x y →
      f.1 x = f.1 y := by
    rintro ⟨f, hf⟩ x y ⟨k, rfl⟩
    have hn : ∀ (n : ℕ) x, f ((σ ^ n) x) = f x := fun n => by
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hf, ih]
    cases k with
    | ofNat n => exact (hn n x).symm
    | negSucc n =>
      have := hn (n + 1) ((σ ^ (n + 1))⁻¹ x)
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
      rw [zpow_negSucc]; exact this
  refine listing_congr ⟨fun f => Quotient.lift f.1 (hconst f),
    fun g => ⟨fun x => g (Quotient.mk _ x), fun x => congrArg g (Quotient.sound ?_)⟩,
    fun f => rfl, fun g => funext fun q => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl⟩ _ _ fun f => ?_
  · exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ x)
  · change ∑ q, cycleLength σ q • w (Quotient.lift f.1 (hconst f) q) = _
    rw [← Finset.sum_fiberwise Finset.univ (fun x => (Quotient.mk _ x : Cycles σ))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cycleLength, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.sum_eq_card_nsmul fun x hx => ?_).symm
    rw [← (Finset.mem_filter.1 hx).2]
    rfl

end Cycles

omit [Fintype ι] [DecidableEq ι] in
/-- Repeating contents `k ≠ 0` times keeps the weights finite-to-one. -/
theorem finite_smul_weight {C : Type} (w : C → ι →₀ ℕ) (hw : ∀ e, Finite {c // w c = e}) {k : ℕ}
    (hk : k ≠ 0) (e : ι →₀ ℕ) : Finite {c // k • w c = e} := by
  by_cases h : ∃ c, k • w c = e
  · obtain ⟨c, rfl⟩ := h
    exact Finite.of_injective
      (fun d : {d // k • w d = k • w c} => (⟨d.1, nsmul_right_injective hk d.2⟩ : {d // w d = w c}))
      fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
  · have : IsEmpty {c // k • w c = e} := ⟨fun c => h ⟨c.1, c.2⟩⟩
    infer_instance

omit [Fintype ι] in
/-- The fillings that `σ` fixes are listed by a product over the cycle type of `σ`. -/
theorem listing_fixed_eq_prod {C : Type} (w : C → ι →₀ ℕ) (hw : ∀ e, Finite {c // w c = e})
    {s : ℕ} (σ : Perm (Fin s)) :
    listing (fun f : {f : Fin s → C // ∀ x, f (σ x) = f x} => ∑ x, w (f.1 x)) =
      (σ.partition.parts.map fun k => listing fun c => k • w c).prod := by
  classical
  rw [listing_fixed, ← prod_cycles σ fun k => listing fun c => k • w c]
  exact (prod_listing (fun q c => cycleLength σ q • w c)
    fun q => finite_smul_weight w hw (cycleLength_ne_zero σ q)).symm

/-! ### Permutations with a given cycle type -/

/-- Section 2: `z` of a partition with `c r` parts equal to `r` is the product of `r ^ c r * (c r)!`. -/
def zee {s : ℕ} (p : s.Partition) : ℕ :=
  ∏ r ∈ p.parts.toFinset, r ^ p.parts.count r * (p.parts.count r)!

/-- `z` is not zero. -/
theorem zee_ne_zero {s : ℕ} (p : s.Partition) : zee p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hr => Nat.mul_ne_zero
    (pow_ne_zero _ (p.parts_pos (Multiset.mem_toFinset.1 hr)).ne') (Nat.factorial_ne_zero _)

/-- The cycle type of a permutation of `s` things as a partition of `s`, fixed points included. -/
def cyclePartition {s : ℕ} (σ : Perm (Fin s)) : s.Partition where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := by rw [σ.partition.parts_sum, Fintype.card_fin]

/-- Section 2: `s! / z` permutations of `s` things have a given cycle type. -/
theorem card_cyclePartition {s : ℕ} (p : s.Partition) :
    #{σ : Perm (Fin s) | cyclePartition σ = p} * zee p = s ! := by
  classical
  set m := p.parts.filter (2 ≤ ·) with hm
  have hsplit : p.parts = m + Multiset.replicate (p.parts.count 1) 1 := by
    rw [← Multiset.filter_eq', hm]
    conv_lhs => rw [← Multiset.filter_add_not (2 ≤ ·) p.parts]
    congr 1
    refine Multiset.filter_congr fun x hx => ?_
    have := p.parts_pos hx
    omega
  have hsum : m.sum + p.parts.count 1 = s := by
    have := p.parts_sum
    rw [hsplit, Multiset.sum_add, Multiset.sum_replicate] at this
    simpa using this
  have hset : (Finset.univ.filter fun σ : Perm (Fin s) => cyclePartition σ = p) =
      Finset.univ.filter fun σ => σ.cycleType = m := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro h
      rw [hm, ← h]
      exact Perm.filter_parts_partition_eq_cycleType.symm
    · intro h
      apply Nat.Partition.ext
      change σ.partition.parts = _
      rw [Perm.parts_partition, h, hsplit, ← Perm.sum_cycleType, h, Fintype.card_fin]
      congr 2
      omega
  have h1m : 1 ∉ m := by simp [hm]
  have hz : zee p = (s - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)! := by
    have hprod : ∏ r ∈ p.parts.toFinset, r ^ p.parts.count r = m.prod := by
      rw [← Finset.prod_multiset_count]
      conv_lhs => rw [hsplit]
      simp
    rw [zee, Finset.prod_mul_distrib, hprod, show s - m.sum = p.parts.count 1 by omega]
    have hcount : ∀ n ∈ m.toFinset, p.parts.count n = m.count n := fun n hn => by
      have hn1 : n ≠ 1 := fun h => h1m (h ▸ Multiset.mem_toFinset.1 hn)
      conv_lhs => rw [hsplit]
      rw [Multiset.count_add, Multiset.count_replicate]
      simp [hn1.symm]
    have hins : ∏ n ∈ p.parts.toFinset, (p.parts.count n)! =
        ∏ n ∈ insert 1 m.toFinset, (p.parts.count n)! := by
      apply Finset.prod_subset
      · intro n hn
        rw [Multiset.mem_toFinset, hsplit, Multiset.mem_add] at hn
        rw [Finset.mem_insert, Multiset.mem_toFinset]
        exact hn.symm.imp_left fun h => Multiset.eq_of_mem_replicate h
      · intro n _ hn
        rw [Multiset.count_eq_zero_of_notMem fun h => hn (Multiset.mem_toFinset.2 h)]
        rfl
    rw [hins, Finset.prod_insert fun h => h1m (Multiset.mem_toFinset.1 h),
      Finset.prod_congr rfl fun n hn => by rw [hcount n hn]]
    ring
  have h := Perm.card_of_cycleType_mul_eq (Fin s) m
  rw [Fintype.card_fin, ite_eq_left ⟨by omega, fun a ha => (Multiset.mem_filter.1 ha).2⟩] at h
  rw [hset, hz, h]

/-! ### Theorem 1 (section 2) -/

/-- Section 2: `F` lists the possible contents of one container that may hold the types in `A`. -/
noncomputable def F (A : Finset ι) : MvPowerSeries ι ℚ := ∏ i ∈ A, (1 - X i)⁻¹

/-- Section 2: `H A s` is the sum over the partitions of `s` of `1 / z` times the product over the
parts `k` of `F (x ^ k)`. -/
noncomputable def H (A : Finset ι) (s : ℕ) : MvPowerSeries ι ℚ :=
  ∑ p : s.Partition, C ((zee p : ℚ)⁻¹) *
    (p.parts.map fun k => subst (fun i => (X i : MvPowerSeries ι ℚ) ^ k) (F A)).prod

/-- The possible contents of a container that may hold the types in `A`. -/
abbrev Contents (A : Finset ι) : Type := {v : ι → ℕ // ∀ i, v i ≠ 0 → i ∈ A}

/-- The exponent vector of the monomial that records the contents of a container. -/
noncomputable def weight {A : Finset ι} (v : Contents A) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm v.1

omit [DecidableEq ι] in
/-- Different contents have different monomials, so each monomial is taken finitely often. -/
theorem finite_weight (A : Finset ι) (e : ι →₀ ℕ) : Finite {v : Contents A // weight v = e} := by
  have : Subsingleton {v : Contents A // weight v = e} := ⟨fun a b =>
    Subtype.ext (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective (a.2.trans b.2.symm)))⟩
  infer_instance

omit [Fintype ι] in
/-- The geometric series `1 / (1 - x ^ u)` lists the powers of the monomial `x ^ u`. -/
theorem inv_one_sub_monomial {u : ι →₀ ℕ} (hu : u ≠ 0) :
    (1 - monomial u 1 : MvPowerSeries ι ℚ)⁻¹ = listing fun a : ℕ => a • u := by
  have hc : constantCoeff (monomial u (1 : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right hu.symm]
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by simp [hc]), mul_comm, sub_mul, one_mul,
    sub_eq_iff_eq_add]
  ext e
  rw [map_add, coeff_listing, coeff_monomial_mul, coeff_listing, coeff_one, one_mul]
  by_cases h0 : e = 0
  · subst h0
    have h1 : ¬ u ≤ 0 := fun h => hu (le_antisymm h zero_le)
    have : Nat.card {a : ℕ // a • u = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      have key : ∀ a : ℕ, a • u = 0 → a = 0 := fun a ha => (smul_eq_zero.1 ha).resolve_right hu
      exact ⟨⟨fun a b => Subtype.ext ((key _ a.2).trans (key _ b.2).symm)⟩, ⟨⟨0, zero_smul _ _⟩⟩⟩
    rw [this]; simp [h1]
  · rw [ite_eq_right h0, zero_add]
    split_ifs with h1
    · congr 1
      symm
      refine Nat.card_eq_of_bijective (fun a => (⟨a.1 + 1, by
        rw [add_smul, one_smul, a.2, tsub_add_cancel_of_le h1]⟩ : {a : ℕ // a • u = e}))
        ⟨fun a b h => Subtype.ext (Nat.succ_injective (congrArg Subtype.val h)), ?_⟩
      rintro ⟨a, ha⟩
      cases a with
      | zero => exact absurd (by rw [← ha, zero_smul]) h0
      | succ a =>
        refine ⟨⟨a, ?_⟩, rfl⟩
        rw [← ha, add_smul, one_smul, add_tsub_cancel_right]
    · have : IsEmpty {a : ℕ // a • u = e} := ⟨fun ⟨a, ha⟩ => by
        cases a with
        | zero => exact h0 (by rw [← ha, zero_smul])
        | succ a => exact h1 (by rw [← ha, add_smul, one_smul]; exact le_add_self)⟩
      simp

omit [Fintype ι] in
/-- The geometric series `1 / (1 - x i)` lists the powers of `x i`. -/
theorem inv_one_sub_X (i : ι) :
    (1 - X i : MvPowerSeries ι ℚ)⁻¹ = listing fun a : ℕ => Finsupp.single i a := by
  have h := inv_one_sub_monomial (ι := ι) (u := Finsupp.single i 1) (by simp)
  rw [show (X i : MvPowerSeries ι ℚ) = monomial (Finsupp.single i 1) 1 from rfl, h]
  simp

/-- Contents as a free choice of a number for each allowed type. -/
def contentsEquiv (A : Finset ι) : (A → ℕ) ≃ Contents A where
  toFun a := ⟨fun i => if h : i ∈ A then a ⟨i, h⟩ else 0, fun i hi => by
    by_contra h; exact hi (dite_eq_right h)⟩
  invFun v i := v.1 i.1
  left_inv a := funext fun i => dite_eq_left i.2
  right_inv v := Subtype.ext <| funext fun i => by
    change (if h : i ∈ A then v.1 i else 0) = v.1 i
    split_ifs with h
    · rfl
    · exact (not_not.1 (mt (v.2 i) h)).symm

/-- `F A` lists the possible contents of one container. -/
theorem F_eq_listing (A : Finset ι) : F A = listing (weight (A := A)) := by
  have hfin : ∀ (i : A) (e : ι →₀ ℕ), Finite {a : ℕ // Finsupp.single i.1 a = e} := fun i e => by
    have : Subsingleton {a : ℕ // Finsupp.single i.1 a = e} :=
      ⟨fun a b => Subtype.ext (Finsupp.single_injective i.1 (a.2.trans b.2.symm))⟩
    infer_instance
  rw [F, ← Finset.prod_coe_sort A, Finset.prod_congr rfl fun i _ => inv_one_sub_X i.1,
    prod_listing (fun (i : A) (a : ℕ) => Finsupp.single i.1 a) hfin]
  refine listing_congr (contentsEquiv A) _ _ fun a => ?_
  ext j
  rw [sum_apply]
  change (if h : j ∈ A then a ⟨j, h⟩ else 0) = _
  by_cases h : j ∈ A
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨j, h⟩ : A)]
    · simp
    · intro b _ hb
      exact Finsupp.single_eq_of_ne fun h' => hb (Subtype.ext h'.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro b _
    exact Finsupp.single_eq_of_ne fun h' => h (h' ▸ b.2)

omit [Fintype ι] [DecidableEq ι] in
/-- Replacing each `x i` by its `k`th power multiplies every weight by `k`. This is the sentence of
the proof about a cycle of length `k` whose containers all have the same contents. -/
theorem subst_listing [Finite ι] {C : Type} (w : C → ι →₀ ℕ) {k : ℕ} (hk : k ≠ 0) :
    subst (fun i => (X i : MvPowerSeries ι ℚ) ^ k) (listing w) = listing fun c => k • w c := by
  have h : subst (fun i => (X i : MvPowerSeries ι ℚ) ^ k) (listing w) =
      expand k hk (listing w) := by rw [expand, substAlgHom_apply]
  rw [h]
  ext e
  by_cases he : ∀ i, k ∣ e i
  · choose q hq using he
    obtain ⟨m, rfl⟩ : ∃ m : ι →₀ ℕ, e = k • m :=
      ⟨Finsupp.equivFunOnFinite.symm q, by ext i; simp [hq i]⟩
    rw [coeff_expand_smul, coeff_listing, coeff_listing]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => (nsmul_right_inj hk).symm)
  · push Not at he
    obtain ⟨i, hi⟩ := he
    rw [coeff_expand_of_not_dvd k hk _ hi, coeff_listing]
    have : IsEmpty {c // k • w c = e} := ⟨fun c => hi ⟨w c.1 i, by
      simpa using (DFunLike.congr_fun c.2 i).symm⟩⟩
    simp

/-- Multisets of `s` contents: the fillings of `s` identical containers. -/
abbrev Fillings (A : Finset ι) (s : ℕ) : Type := {M : Multiset (Contents A) // M.card = s}

/-- The total contents of a filling, as an exponent vector. -/
noncomputable def total {A : Finset ι} {s : ℕ} (M : Fillings A s) : ι →₀ ℕ := (M.1.map weight).sum

/-- `Unlabeled` and `Fillings` with a given total are the same. -/
def fillingsEquiv (A : Finset ι) (s : ℕ) (e : ι →₀ ℕ) :
    {M : Fillings A s // total M = e} ≃ Unlabeled (weight (A := A)) s e where
  toFun M := ⟨M.1.1, M.1.2, M.2⟩
  invFun M := ⟨⟨M.1, M.2.1⟩, M.2.2⟩

/-- The heart of the proof of Theorem 1: `H A s` counts the ways to fill `s` identical containers
that may hold the types in `A`. -/
theorem H_eq_listing (A : Finset ι) (s : ℕ) :
    H A s = listing (total (A := A) (s := s)) := by
  classical
  have hw := finite_weight A
  set Q : s.Partition → MvPowerSeries ι ℚ := fun p =>
    (p.parts.map fun k => listing fun c : Contents A => k • weight c).prod with hQ
  have hH : H A s = ∑ p : s.Partition, C ((zee p : ℚ)⁻¹) * Q p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hQ, F_eq_listing]
    congr 2
    exact Multiset.map_congr rfl fun k hk => subst_listing _ (p.parts_pos hk).ne'
  ext e
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  rw [← mul_left_inj' hs, coeff_listing, Nat.card_congr (fillingsEquiv A s e), ← Nat.cast_mul,
    burnside weight s hw e]
  push_cast
  have h1 : ∀ σ : Perm (Fin s), (Nat.card {f : {f : Fin s → Contents A // ∀ x, f (σ x) = f x} //
      ∑ x, weight (f.1 x) = e} : ℚ) = coeff e (Q (cyclePartition σ)) := fun σ => by
    rw [← coeff_listing (fun f : {f : Fin s → Contents A // ∀ x, f (σ x) = f x} =>
      ∑ x, weight (f.1 x)), listing_fixed_eq_prod weight hw σ]
    rfl
  rw [Finset.sum_congr rfl fun σ _ => h1 σ,
    ← Finset.sum_fiberwise Finset.univ (cyclePartition (s := s)), hH, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const,
    nsmul_eq_mul, coeff_C_mul, ← card_cyclePartition p]
  have hz : (zee p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (zee_ne_zero p)
  push_cast
  field_simp

omit [DecidableEq ι] in
/-- A filling of `s` identical containers has only finitely many possibilities for each total. -/
theorem finite_fillings (A : Finset ι) (s : ℕ) (e : ι →₀ ℕ) :
    Finite {M : Fillings A s // total M = e} := by
  classical
  have : Finite (Labeled (weight (A := A)) s e) :=
    finite_pi_weight (fun _ : Fin s => weight) (fun _ => finite_weight A) e
  have : Finite (Unlabeled (weight (A := A)) s e) :=
    Finite.of_equiv _ (orbitsEquivUnlabeled weight s e)
  exact Finite.of_equiv _ (fillingsEquiv A s e).symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- The total of a filling, read as a vector, is the sum of the contents. -/
theorem total_eq_iff {A : κ → Finset ι} {s : κ → ℕ} (x : ∀ j, Fillings (A j) (s j)) (n : ι → ℕ) :
    ∑ j, total (x j) = Finsupp.equivFunOnFinite.symm n ↔
      ∑ j, ((x j).1.map Subtype.val).sum = n := by
  have h : ∀ j, (total (x j) : ι → ℕ) = ((x j).1.map Subtype.val).sum := fun j => by
    have := map_multiset_sum (FunLike.coeAddMonoidHom (ι →₀ ℕ) ι fun _ => ℕ) ((x j).1.map weight)
    rw [Multiset.map_map] at this
    exact this
  rw [← DFunLike.coe_fn_eq, FunLike.coe_sum, Finset.sum_congr rfl fun j _ => h j]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- `fillCount` counts independent choices of a filling for each container type. -/
theorem fillCount_eq_card (A : κ → Finset ι) (s : κ → ℕ) (n : ι → ℕ) :
    fillCount A s n = Nat.card {x : ∀ j, Fillings (A j) (s j) //
      ∑ j, total (x j) = Finsupp.equivFunOnFinite.symm n} := by
  symm
  refine Nat.card_eq_of_bijective (fun x => (⟨fun j => (x.1 j).1.map Subtype.val, fun j => by
      rw [Multiset.card_map, (x.1 j).2], fun j v hv => by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hv
      exact c.2, (total_eq_iff x.1 n).1 x.2⟩ : {P // IsFilling A s n P})) ⟨fun x y h => ?_, ?_⟩
  · refine Subtype.ext (funext fun j => Subtype.ext ?_)
    exact Multiset.map_injective Subtype.val_injective (congrFun (congrArg Subtype.val h) j)
  · rintro ⟨P, h1, h2, h3⟩
    have : ∀ j, ∃ M : Multiset (Contents (A j)), M.map Subtype.val = P j := fun j =>
      ⟨(P j).pmap (fun v hv => ⟨v, hv⟩) (h2 j), by 
        rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']⟩
    choose M hM using this
    refine ⟨⟨fun j => ⟨M j, by rw [← h1 j, ← hM j, Multiset.card_map]⟩, ?_⟩, ?_⟩
    · rw [total_eq_iff, ← h3]
      exact Finset.sum_congr rfl fun j _ => by rw [hM j]
    · exact Subtype.ext (funext hM)

/-- Theorem 1 for arbitrary constraints (section 5): if a container of type `j` may hold the types
in any set `A j`, the number of distributions is the coefficient of `x ^ n` in the product of the
`H (A j) (s j)`. -/
theorem fillCount_eq_coeff (A : κ → Finset ι) (s : κ → ℕ) (n : ι → ℕ) :
    (fillCount A s n : ℚ) = coeff (Finsupp.equivFunOnFinite.symm n) (∏ j, H (A j) (s j)) := by
  rw [Finset.prod_congr rfl fun j _ => H_eq_listing (A j) (s j),
    prod_listing _ fun j => finite_fillings (A j) (s j), coeff_listing, fillCount_eq_card]

/-- Theorem 1: `T n s` is the coefficient of `x ^ n` in the product over `j` of the series `H`
for containers that hold the types `1, ..., j`. -/
theorem theorem_one {m : ℕ} (n s : Fin m → ℕ) :
    (T n s : ℚ) =
      coeff (Finsupp.equivFunOnFinite.symm n) (∏ j : Fin m, H (Finset.Iic j) (s j)) :=
  fillCount_eq_coeff _ s n

omit [Fintype ι] [DecidableEq ι] in
/-- Section 2: `H` with no containers is 1. -/
theorem H_zero (A : Finset ι) : H A 0 = 1 := by
  have hp : ∀ p : (0 : ℕ).Partition, p.parts = 0 := fun p =>
    Multiset.eq_zero_of_forall_notMem fun a ha => by
      have := p.parts_pos ha
      have h := Multiset.le_sum_of_mem ha
      rw [p.parts_sum] at h
      omega
  rw [H, Fintype.sum_unique, zee, hp]
  simp

/-- Proof of Theorem 1: if the `s` containers were labeled, the fillings would be listed by
`F ^ s`. -/
theorem F_pow_eq_listing (A : Finset ι) (s : ℕ) :
    F A ^ s = listing fun f : Fin s → Contents A => ∑ x, weight (f x) := by
  rw [← prod_listing (fun _ : Fin s => weight (A := A)) fun _ => finite_weight A, F_eq_listing]
  simp

/-! ### The multiset generating function (section 2) -/

/-- The series `∑ s, H A s * t ^ s`, with the extra variable `t` written `X none`. -/
noncomputable def multisetSeries (A : Finset ι) : MvPowerSeries (Option ι) ℚ :=
  fun d => coeff d.some (H A (d none))

/-- The exponent vector of `t * x ^ v`. -/
noncomputable def weightT {A : Finset ι} (v : Contents A) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun o => o.elim 1 v.1

omit [DecidableEq ι] in
/-- `weightT` is the exponent vector of `t * x ^ v`. -/
theorem monomial_weightT {A : Finset ι} (v : Contents A) :
    (monomial (weightT v) 1 : MvPowerSeries (Option ι) ℚ) =
      X none * ∏ i, X (some i) ^ v.1 i := by
  classical
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option]
  simp [weightT]

/-- Once the finite set `V` includes every content vector at most `e`, the coefficient of
`t ^ s * x ^ e` in the product over `V` of `1 / (1 - t * x ^ v)` is the coefficient of `x ^ e` in
`H A s`. -/
theorem coeff_prod_multiset (A : Finset ι) (d : Option ι →₀ ℕ) (V : Finset (Contents A))
    (hV : ∀ v : Contents A, weight v ≤ d.some → v ∈ V) :
    coeff d (∏ v ∈ V, (1 - X none * ∏ i, X (some i) ^ v.1 i : MvPowerSeries (Option ι) ℚ)⁻¹) =
      coeff d.some (H A (d none)) := by
  classical
  have hne : ∀ v : Contents A, weightT v ≠ 0 := fun v h => by
    have := DFunLike.congr_fun h none
    simp [weightT] at this
  have hfin : ∀ (v : V) (e : Option ι →₀ ℕ), Finite {a : ℕ // a • weightT v.1 = e} := fun v e => by
    have : Subsingleton {a : ℕ // a • weightT v.1 = e} :=
      ⟨fun a b => Subtype.ext (by
        have h := DFunLike.congr_fun (a.2.trans b.2.symm) none
        simpa [weightT] using h)⟩
    infer_instance
  rw [← Finset.prod_coe_sort V, Finset.prod_congr rfl fun v _ => by
    rw [← monomial_weightT, inv_one_sub_monomial (hne v.1)],
    prod_listing (fun (v : V) (a : ℕ) => a • weightT v.1) hfin, H_eq_listing, coeff_listing,
    coeff_listing]
  congr 1
  have hcount : ∀ (a : V → ℕ) (v : V),
      (∑ u : V, a u • ({u.1} : Multiset (Contents A))).count v.1 = a v := fun a v => by
    rw [Multiset.count_sum', Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right, mul_zero]
      exact fun h => hb (Subtype.ext h.symm)
    · simp
  have hcard : ∀ a : V → ℕ, (∑ u : V, a u • ({u.1} : Multiset (Contents A))).card =
      (∑ v : V, a v • weightT v.1) none := fun a => by
    rw [Multiset.card_sum, sum_apply]
    exact Finset.sum_congr rfl fun v _ => by simp [weightT]
  have htot : ∀ a : V → ℕ, ((∑ u : V, a u • ({u.1} : Multiset (Contents A))).map weight).sum =
      (∑ v : V, a v • weightT v.1).some := fun a => by
    rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
    ext i
    rw [Finsupp.some_apply, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ((a v • ({v.1} : Multiset (Contents A))).map weight).sum i = _
    rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]
    rfl
  refine Nat.card_eq_of_bijective (fun a => (⟨⟨∑ u : V, a.1 u • {u.1}, by rw [hcard, a.2]⟩, by
    rw [total, htot, a.2]⟩ : {M : Fillings A (d none) // total M = d.some})) ⟨fun a b h => ?_, ?_⟩
  · refine Subtype.ext (funext fun v => ?_)
    rw [← hcount a.1 v, ← hcount b.1 v]
    exact congrArg (fun z => z.1.1.count v.1) h
  · rintro ⟨⟨M, hM⟩, hM'⟩
    have hMV : ∑ u : V, M.count u.1 • ({u.1} : Multiset (Contents A)) = M := by
      ext v
      by_cases hv : v ∈ V
      · exact hcount (fun u => M.count u.1) ⟨v, hv⟩
      · have h0 : v ∉ M := fun h => hv (hV v (by
          rw [← hM']
          exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ h)))
        rw [Multiset.count_eq_zero_of_notMem h0, Multiset.count_sum', Finset.sum_eq_zero]
        intro u _
        rw [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right, mul_zero]
        rintro rfl
        exact hv u.2
    refine ⟨⟨fun u => M.count u.1, ?_⟩, Subtype.ext (Subtype.ext hMV)⟩
    ext o
    cases o with
    | none => rw [← hcard, hMV, hM]
    | some i =>
      rw [← Finsupp.some_apply, ← Finsupp.some_apply, ← htot, hMV]
      exact DFunLike.congr_fun hM' i

open scoped MvPowerSeries.WithPiTopology in
/-- The multiset form of section 2: `∑ s, H A s * t ^ s` is the product over all content vectors `v`
of `1 / (1 - t * x ^ v)`. The infinite product converges coefficient by coefficient. -/
theorem multiset_form (A : Finset ι) :
    HasProd (fun v : Contents A =>
      (1 - X none * ∏ i, X (some i) ^ v.1 i : MvPowerSeries (Option ι) ℚ)⁻¹)
      (multisetSeries A) := by
  rw [HasProd, SummationFilter.unconditional_filter, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  have hfin : {v : Contents A | weight v ≤ d.some}.Finite :=
    (Set.finite_Iic d.some).preimage fun a _ b _ h =>
      Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with V hV
  exact coeff_prod_multiset A d V fun v hv => hV (hfin.mem_toFinset.2 hv)

/-! ### A finite search that computes the count -/

/-- The content vectors with entries at most `n` that use only the types in `A`. -/
def box (A : Finset ι) (n : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => if i ∈ A then Finset.range (n i + 1) else {0}

/-- Contents that fit in `n` and respect the constraint are in the box. -/
theorem mem_box {A : Finset ι} {n v : ι → ℕ} (hv : ∀ i, v i ≠ 0 → i ∈ A) (hn : v ≤ n) :
    v ∈ box A n := by
  rw [box, Fintype.mem_piFinset]
  intro i
  split_ifs with h
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le (hn i))
  · exact Finset.mem_singleton.2 (not_not.1 (mt (hv i) h))

/-- The count equals the size of an explicit finite set, so small cases can be evaluated. -/
theorem fillCount_eq_search (A : κ → Finset ι) (s : κ → ℕ) (n : ι → ℕ) :
    fillCount A s n = #{x ∈ Fintype.piFinset fun j => (box (A j) n).sym (s j) |
      ∑ j, (x j : Multiset (ι → ℕ)).sum = n} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, fillCount]
  symm
  refine Nat.card_eq_of_bijective (fun x => (⟨fun j => (x.1 j : Multiset (ι → ℕ)),
    fun j => (x.1 j).2, fun j v hv i hi => ?_, (Finset.mem_filter.1 x.2).2⟩ :
      {P // IsFilling A s n P})) ⟨fun x y h => ?_, ?_⟩
  · have h1 := Fintype.mem_piFinset.1 (Finset.mem_filter.1 x.2).1 j
    have h2 := Fintype.mem_piFinset.1 (Finset.mem_sym_iff.1 h1 v hv) i
    by_contra h
    rw [ite_eq_right h, Finset.mem_singleton] at h2
    exact hi h2
  · exact Subtype.ext (funext fun j => Subtype.ext (congrFun (congrArg Subtype.val h) j))
  · rintro ⟨P, h1, h2, h3⟩
    refine ⟨⟨fun j => ⟨P j, h1 j⟩, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j =>
      Finset.mem_sym_iff.2 fun v hv => mem_box (h2 j v hv) ?_, h3⟩⟩, rfl⟩
    calc v ≤ (P j).sum := Multiset.le_sum_of_mem hv
      _ ≤ ∑ j, (P j).sum := Finset.single_le_sum (f := fun j => (P j).sum)
          (fun _ _ => zero_le) (Finset.mem_univ j)
      _ = n := h3

/-! ### Examples 1 to 3 -/

/-- Example 1: two objects of type 1, one of type 2, two containers of type 1 and one of type 2. -/
theorem example_one : T ![2, 1] ![2, 1] = 4 := by
  rw [T, fillCount_eq_search]; decide +kernel

/-- Example 2: two objects and two containers of each of two types. -/
theorem example_two : T ![2, 2] ![2, 2] = 12 := by
  rw [T, fillCount_eq_search]; decide +kernel

/-- Example 3: three types, with one object and one container of each. -/
theorem example_three : T ![1, 1, 1] ![1, 1, 1] = 6 := by
  rw [T, fillCount_eq_search]; decide +kernel

/-- The hierarchical constraint of section 1 for two types. -/
abbrev hierarchy₂ : Fin 2 → Finset (Fin 2) := fun j => Finset.Iic j

-- The three placements listed in the example of section 1.
example : IsFilling hierarchy₂ ![2, 1] ![2, 1] ![{![1, 0], ![1, 0]}, {![0, 1]}] := by
  unfold IsFilling; decide +kernel
example : IsFilling hierarchy₂ ![2, 1] ![2, 1] ![{![1, 0], ![0, 0]}, {![1, 1]}] := by
  unfold IsFilling; decide +kernel
example : IsFilling hierarchy₂ ![2, 1] ![2, 1] ![{![0, 0], ![0, 0]}, {![2, 1]}] := by
  unfold IsFilling; decide +kernel

-- Not valid: an object of type 2 in a container of type 1; an object left out.
example : ¬ IsFilling hierarchy₂ ![2, 1] ![2, 1] ![{![2, 0], ![0, 1]}, {![0, 0]}] := by
  unfold IsFilling; decide +kernel
example : ¬ IsFilling hierarchy₂ ![2, 1] ![2, 1] ![{![1, 0], ![0, 0]}, {![0, 1]}] := by
  unfold IsFilling; decide +kernel

/-! ### Partitions with a bounded number of parts -/

/-- `p_s(n)`: the number of partitions of `n` into at most `s` parts. -/
def pAtMost (s n : ℕ) : ℕ := #{p : n.Partition | p.parts.card ≤ s}

/-- Adding empty containers: multisets of `s` elements with sum `e` correspond to multisets of at
most `s` nonzero elements with sum `e`. -/
theorem pad_bijective {α : Type} [AddCommMonoid α] [DecidableEq α] (s : ℕ) (e : α) :
    Function.Bijective (fun N : {N : Multiset α // N.card ≤ s ∧ 0 ∉ N ∧ N.sum = e} =>
      (⟨N.1 + Multiset.replicate (s - N.1.card) 0, by
        rw [Multiset.card_add, Multiset.card_replicate]
        have := N.2.1
        omega, by simp [N.2.2.2]⟩ : {M : Multiset α // M.card = s ∧ M.sum = e})) := by
  have hf : ∀ (N : Multiset α) k, 0 ∉ N →
      (N + Multiset.replicate k 0).filter (· ≠ 0) = N := fun N k h => by
    have h1 : N.filter (· ≠ 0) = N :=
      Multiset.filter_eq_self.2 fun a ha h0 => h (by rwa [h0] at ha)
    have h2 : (Multiset.replicate k (0 : α)).filter (· ≠ 0) = 0 :=
      Multiset.filter_eq_nil.2 fun a ha h0 => h0 (Multiset.eq_of_mem_replicate ha)
    rw [Multiset.filter_add, h1, h2, add_zero]
  constructor
  · intro N N' h
    have h' := congrArg (fun z => z.1.filter (· ≠ 0)) h
    simp only [hf _ _ N.2.2.1, hf _ _ N'.2.2.1] at h'
    exact Subtype.ext h'
  · rintro ⟨M, rfl, rfl⟩
    have h1 : M.filter (· ≠ 0) + Multiset.replicate (M.count 0) 0 = M := by
      rw [← Multiset.filter_eq']
      conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) M]
      simp
    have h2 : (M.filter (· ≠ 0)).card + M.count 0 = M.card := by
      conv_rhs => rw [← h1]
      simp
    refine ⟨⟨M.filter (· ≠ 0), by omega, by simp, ?_⟩, Subtype.ext ?_⟩
    · conv_rhs => rw [← h1]
      simp
    · change M.filter (· ≠ 0) + Multiset.replicate (M.card - (M.filter (· ≠ 0)).card) 0 = M
      rw [show M.card - (M.filter (· ≠ 0)).card = M.count 0 by omega, h1]

/-- Partitions of `n` into at most `s` parts as multisets of positive numbers. -/
def partitionsEquiv (s n : ℕ) : {p : n.Partition // p.parts.card ≤ s} ≃
    {N : Multiset ℕ // N.card ≤ s ∧ 0 ∉ N ∧ N.sum = n} where
  toFun p := ⟨p.1.parts, p.2, fun h => lt_irrefl 0 (p.1.parts_pos h), p.1.parts_sum⟩
  invFun N := ⟨⟨N.1, fun {i} hi => Nat.pos_of_ne_zero fun h => N.2.2.1 (h ▸ hi), N.2.2.2⟩, N.2.1⟩

/-- Fillings of `s` identical containers with `n` identical objects are finite in number. -/
theorem finite_numbers (s n : ℕ) : Finite {M : Multiset ℕ // M.card = s ∧ M.sum = n} :=
  Finite.of_surjective _ ((pad_bijective s n).2.comp (partitionsEquiv s n).surjective)

/-- `p_s(n)` counts multisets of `s` natural numbers with sum `n`. -/
theorem card_numbers (s n : ℕ) :
    Nat.card {M : Multiset ℕ // M.card = s ∧ M.sum = n} = pAtMost s n := by
  rw [← Nat.card_eq_of_bijective _ (pad_bijective s n), ← Nat.card_congr (partitionsEquiv s n),
    Nat.card_eq_fintype_card, Fintype.card_subtype, pAtMost]

/-- Section 3, the case `m = 1`: the count is the number of partitions of `n` into at most `s`
parts. -/
theorem case_one (n s : ℕ) : T ![n] ![s] = pAtMost s n := by
  rw [← card_numbers]
  have hinj : Function.Injective fun a : ℕ => ![a] := fun a b h => by simpa using congrFun h 0
  have hsum : ∀ M : Multiset ℕ, (M.map fun a => ![a]).sum = ![M.sum] := fun M => by
    induction M using Multiset.induction_on with
    | empty => ext i; fin_cases i; rfl
    | cons a M ih => rw [Multiset.map_cons, Multiset.sum_cons, ih]; ext i; fin_cases i; simp
  symm
  refine Nat.card_eq_of_bijective (fun M => (⟨fun _ => M.1.map fun a => ![a], fun j => by
      rw [Multiset.card_map, M.2.1]; fin_cases j; rfl, fun j _ _ i _ => by
      fin_cases i; fin_cases j; simp, by
      rw [Fin.sum_univ_one, hsum, M.2.2]⟩ :
      {P // IsFilling (fun j : Fin 1 => Finset.Iic j) ![s] ![n] P})) ⟨fun M N h => ?_, ?_⟩
  · exact Subtype.ext (Multiset.map_injective hinj (congrFun (congrArg Subtype.val h) 0))
  · rintro ⟨P, h1, h2, h3⟩
    have hP : ((P 0).map fun v => v 0).map (fun a => ![a]) = P 0 := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (P 0)]
      refine Multiset.map_congr rfl fun v _ => ?_
      ext i; fin_cases i; rfl
    refine ⟨⟨(P 0).map fun v => v 0, by rw [Multiset.card_map, h1]; rfl, ?_⟩,
      Subtype.ext (funext fun j => ?_)⟩
    · rw [Fin.sum_univ_one, ← hP, hsum] at h3
      simpa using congrFun h3 0
    · fin_cases j; exact hP

/-- A multiset of `s + 1` numbers either contains 0 or comes from adding 1 to every member. -/
theorem numbers_succ (s n : ℕ) :
    pAtMost (s + 1) n =
      pAtMost s n + if s + 1 ≤ n then pAtMost (s + 1) (n - (s + 1)) else 0 := by
  have h2 : Nat.card {M : Multiset ℕ // M.card = s + 1 ∧ M.sum + (s + 1) = n} =
      if s + 1 ≤ n then pAtMost (s + 1) (n - (s + 1)) else 0 := by
    split_ifs with h
    · rw [← card_numbers]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun M => by omega)
    · rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun M => h (by have := M.2.2; omega)⟩
  have f1 := finite_numbers s n
  have f2 : Finite {M : Multiset ℕ // M.card = s + 1 ∧ M.sum + (s + 1) = n} :=
    have := finite_numbers (s + 1) (n - (s + 1))
    Finite.of_injective (fun M => (⟨M.1, M.2.1, by have := M.2.2; omega⟩ :
      {M : Multiset ℕ // M.card = s + 1 ∧ M.sum = n - (s + 1)}))
      fun a b h => Subtype.ext (congrArg (fun z => z.1) h)
  rw [← h2, ← card_numbers s n, ← card_numbers (s + 1) n, ← Nat.card_sum]
  symm
  have hadd : ∀ M : Multiset ℕ, (M.map (· + 1)).sum = M.sum + M.card := fun M => by
    rw [Multiset.sum_map_add]; simp
  refine Nat.card_eq_of_bijective (Sum.elim
    (fun M => (⟨0 ::ₘ M.1, by rw [Multiset.card_cons, M.2.1], by
      rw [Multiset.sum_cons, M.2.2, zero_add]⟩ : {M : Multiset ℕ // M.card = s + 1 ∧ M.sum = n}))
    fun M => ⟨M.1.map (· + 1), by rw [Multiset.card_map, M.2.1], by
      rw [hadd, M.2.1, M.2.2]⟩) ⟨?_, ?_⟩
  · have h0 : ∀ M : Multiset ℕ, 0 ∉ M.map (· + 1) := fun M h => by simp at h
    rintro (M | M) (N | N) h
    · exact congrArg _ (Subtype.ext ((Multiset.cons_inj_right 0).1 (congrArg Subtype.val h)))
    · have h' : 0 ::ₘ M.1 = N.1.map (· + 1) := congrArg Subtype.val h
      exact absurd (h' ▸ Multiset.mem_cons_self 0 M.1) (h0 N.1)
    · have h' : M.1.map (· + 1) = 0 ::ₘ N.1 := congrArg Subtype.val h
      exact absurd (h'.symm ▸ Multiset.mem_cons_self 0 N.1) (h0 M.1)
    · exact congrArg _ (Subtype.ext
        (Multiset.map_injective (add_left_injective 1) (congrArg Subtype.val h)))
  · rintro ⟨M, h1, h3⟩
    by_cases h : 0 ∈ M
    · obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem h
      refine ⟨Sum.inl ⟨N, by simpa using h1, by simpa using h3⟩, rfl⟩
    · have hM : (M.map (· - 1)).map (· + 1) = M := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id M]
        refine Multiset.map_congr rfl fun a ha => ?_
        have : a ≠ 0 := fun h' => h (h' ▸ ha)
        change a - 1 + 1 = a
        omega
      refine ⟨Sum.inr ⟨M.map (· - 1), by rw [Multiset.card_map, h1], ?_⟩, Subtype.ext hM⟩
      have := hadd (M.map (· - 1))
      rw [hM, h3, Multiset.card_map, h1] at this
      exact this.symm

/-- Only 0 is a sum of no numbers. -/
theorem pAtMost_zero (n : ℕ) : pAtMost 0 n = if n = 0 then 1 else 0 := by
  rw [← card_numbers]
  split_ifs with h
  · subst h
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((Multiset.card_eq_zero.1 a.2.1).trans
      (Multiset.card_eq_zero.1 b.2.1).symm)⟩, ⟨⟨0, rfl, rfl⟩⟩⟩
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun a => h (by rw [← a.2.2, Multiset.card_eq_zero.1 a.2.1]; rfl)⟩

/-- Section 3: the classical generating function of partitions into at most `s` parts. -/
theorem classical_series (s : ℕ) :
    (PowerSeries.mk fun n => (pAtMost s n : ℚ)) =
      ∏ k ∈ Finset.Icc 1 s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ k)⁻¹ := by
  induction s with
  | zero =>
    ext n
    rw [PowerSeries.coeff_mk, Finset.Icc_eq_empty (by simp), Finset.prod_empty,
      PowerSeries.coeff_one, pAtMost_zero]
    split_ifs <;> simp
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
      mul_sub, mul_one, sub_eq_iff_eq_add]
    ext n
    rw [map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      numbers_succ s n]
    split_ifs <;> simp

/-! ### Two types (section 3) -/

/-- Section 3: `V a b s` is the number of ways to put `a` objects of one type and `b` of another into
`s` identical containers. -/
noncomputable def V (a b s : ℕ) : ℕ :=
  Nat.card {M : Multiset (Fin 2 → ℕ) // M.card = s ∧ M.sum = ![a, b]}

/-- Section 3: `V a b s` counts the partitions of the vector `(a, b)` into at most `s` parts. -/
theorem V_eq_vector_partitions (a b s : ℕ) :
    V a b s = Nat.card {N : Multiset (Fin 2 → ℕ) // N.card ≤ s ∧ 0 ∉ N ∧ N.sum = ![a, b]} :=
  (Nat.card_eq_of_bijective _ (pad_bijective s ![a, b])).symm

/-- `V` as the size of an explicit finite set. -/
theorem V_eq_search (a b s : ℕ) :
    V a b s = #{x ∈ (box (Finset.univ : Finset (Fin 2)) ![a, b]).sym s | x.1.sum = ![a, b]} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, V]
  refine Nat.card_congr ⟨fun M => ⟨⟨M.1, M.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_sym_iff.2
    fun v hv => mem_box (fun _ _ => Finset.mem_univ _) ?_, M.2.2⟩⟩,
    fun x => ⟨x.1.1, x.1.2, (Finset.mem_filter.1 x.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← M.2.2]
  exact Multiset.le_sum_of_mem hv

/-- The multisets counted by `V` are finite in number. -/
theorem finite_V (a b s : ℕ) :
    Finite {M : Multiset (Fin 2 → ℕ) // M.card = s ∧ M.sum = ![a, b]} := by
  refine Finite.of_injective (β := (box Finset.univ ![a, b]).sym s) (fun M => ⟨⟨M.1, M.2.1⟩,
    Finset.mem_sym_iff.2 fun v hv => mem_box (fun _ _ => Finset.mem_univ _) ?_⟩)
    fun M N h => Subtype.ext (congrArg (fun z => z.1.1) h)
  rw [← M.2.2]
  exact Multiset.le_sum_of_mem hv

/-- Section 3, the case `m = 2`: `d` is the number of type-1 objects in type-1 containers. -/
theorem case_two (n₁ n₂ s₁ s₂ : ℕ) :
    T ![n₁, n₂] ![s₁, s₂] = ∑ d ∈ Finset.range (n₁ + 1), pAtMost s₁ d * V (n₁ - d) n₂ s₂ := by
  have hsum : ∀ M : Multiset ℕ, (M.map fun a => ![a, 0]).sum = ![M.sum, 0] := fun M => by
    induction M using Multiset.induction_on with
    | empty => ext i; fin_cases i <;> rfl
    | cons a M ih => rw [Multiset.map_cons, Multiset.sum_cons, ih]; ext i; fin_cases i <;> simp
  have hinj : Function.Injective fun a : ℕ => ![a, 0] := fun a b h => by simpa using congrFun h 0
  have f1 := finite_numbers
  have f2 := finite_V
  rw [Finset.sum_range, Finset.sum_congr rfl fun (d : Fin (n₁ + 1)) _ => by
    rw [← card_numbers, V, ← Nat.card_prod], ← Nat.card_sigma]
  symm
  refine Nat.card_eq_of_bijective (fun x => (⟨![x.2.1.1.map fun a => ![a, 0], x.2.2.1],
      fun j => ?_, fun j v hv i hi => ?_, ?_⟩ :
      {P // IsFilling (fun j : Fin 2 => Finset.Iic j) ![s₁, s₂] ![n₁, n₂] P})) ⟨?_, ?_⟩
  · fin_cases j
    · exact (Multiset.card_map _ _).trans x.2.1.2.1
    · exact x.2.2.2.1
  · fin_cases j
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hv
      fin_cases i
      · simp
      · exact absurd rfl hi
    · fin_cases i <;> simp
  · rw [Fin.sum_univ_two]
    change (x.2.1.1.map fun a => ![a, 0]).sum + x.2.2.1.sum = _
    rw [hsum, x.2.1.2.2, x.2.2.2.2]
    have := x.1.2
    ext i; fin_cases i <;> simp; omega
  · rintro ⟨d, ⟨M, hM⟩, N, hN⟩ ⟨d', ⟨M', hM'⟩, N', hN'⟩ h
    have h0 : M = M' := Multiset.map_injective hinj (congrFun (congrArg Subtype.val h) 0)
    have h1 : N = N' := congrFun (congrArg Subtype.val h) 1
    subst h0 h1
    have : d = d' := Fin.ext (hM.2.symm.trans hM'.2)
    subst this
    rfl
  · rintro ⟨P, h1, h2, h3⟩
    have hP : ((P 0).map fun v => v 0).map (fun a => ![a, 0]) = P 0 := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (P 0)]
      refine Multiset.map_congr rfl fun v hv => ?_
      have hv1 : v 1 = 0 := by
        by_contra h
        have := h2 0 v hv 1 h
        simp at this
      ext i; fin_cases i
      · rfl
      · exact hv1.symm
    set d := ((P 0).map fun v => v 0).sum with hd
    rw [Fin.sum_univ_two, ← hP, hsum] at h3
    have h30 : d + (P 1).sum 0 = n₁ := congrFun h3 0
    have h31 : 0 + (P 1).sum 1 = n₂ := congrFun h3 1
    refine ⟨⟨⟨d, by omega⟩, ⟨(P 0).map fun v => v 0, by rw [Multiset.card_map, h1]; rfl, rfl⟩,
      ⟨P 1, h1 1, ?_⟩⟩, Subtype.ext (funext fun j => ?_)⟩
    · ext i; fin_cases i
      · change (P 1).sum 0 = n₁ - d; omega
      · change (P 1).sum 1 = n₂; omega
    · fin_cases j
      · exact hP
      · rfl

/-- Example 1: with one container there is one way. -/
theorem V_one (a b : ℕ) : V a b 1 = 1 := by
  rw [V, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨{![a, b]}, by simp, by simp⟩⟩⟩
  rintro ⟨M, h1, h2⟩ ⟨N, h3, h4⟩
  obtain ⟨u, rfl⟩ := Multiset.card_eq_one.1 h1
  obtain ⟨v, rfl⟩ := Multiset.card_eq_one.1 h3
  rw [Multiset.sum_singleton] at h2 h4
  subst h2 h4
  rfl

/-- The table of Example 2: `p_2(d)` and `V (2 - d) 2 2` for `d = 0, 1, 2`. The values of `p_2` are
also the ones used in Example 1. -/
theorem example_two_table :
    (pAtMost 2 0 = 1 ∧ pAtMost 2 1 = 1 ∧ pAtMost 2 2 = 2) ∧
      V 2 2 2 = 5 ∧ V 1 2 2 = 3 ∧ V 0 2 2 = 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [numbers_succ 1, numbers_succ 0, pAtMost_zero]
  · simp [numbers_succ 1, numbers_succ 0, pAtMost_zero]
  · simp [numbers_succ 1, numbers_succ 0, pAtMost_zero]
  · simp only [V_eq_search]; decide +kernel

/-- Example 2: the five partitions of the vector `(2, 2)` into at most two parts, padded with a zero
vector to exactly two parts. -/
theorem example_two_list :
    ({x ∈ (box (Finset.univ : Finset (Fin 2)) ![2, 2]).sym 2 | x.1.sum = ![2, 2]}).image
        (fun x => x.1) =
      {{![2, 2], ![0, 0]}, {![2, 1], ![0, 1]}, {![2, 0], ![0, 2]}, {![1, 2], ![1, 0]},
        {![1, 1], ![1, 1]}} := by
  decide +kernel

/-! ### The size of `N` (section 4) -/

/-- Section 4: `N = ∏ (n_i + 1)` is at least `2^m` when every type has an object, so it grows
exponentially with the number `m` of types. -/
theorem two_pow_le_contents {m : ℕ} (n : Fin m → ℕ) (hn : ∀ i, 1 ≤ n i) :
    2 ^ m ≤ ∏ i, (n i + 1) := by
  calc 2 ^ m = ∏ _i : Fin m, 2 := by simp
    _ ≤ ∏ i, (n i + 1) := Finset.prod_le_prod fun i _ => by have := hn i; omega

end ChessUpperBound
