# Lean proofs

The counting formulas of the [README](../README.md), stated and proved in Lean 4 with Mathlib.

| File | What it proves |
|---|---|
| `Combinations.lean` | The nested sum counts the piece combinations (`card_combinations_eq_nestedSum`) and equals both closed forms (`nestedSum_closed`, `closed_form_cumulative`); the generating polynomial counts them by number of pieces (`coeff_generating`); the chess numbers 2,916, 54 and 486 |
| `HierarchicalSelection.lean` | The formula for `T` in Constrained Hierarchical Selection (`theorem_one`), also when each container type accepts an arbitrary set of object types (`fillCount_eq_coeff`), with its examples and special cases |
| `Relation.lean` | The piece combinations are the case of two different containers that accept every kind (`fillCount_two_containers`, `T_eq_combinations`) |
| `Positions.lean` | For every board and army, the number of arrangements that satisfy the three rules of Part 2 is the sum in the README (`card_valid`), and the same sum grouped by pawns and pieces (`card_valid_grouped`) |
| `StandardChess.lean` | Standard chess has 8,694 materials per side (`card_chessMaterials`) and exactly 23937533792747905898433845980097921846050276105440 such arrangements (`card_chessArrangements`) |

Section numbers in `HierarchicalSelection.lean` refer to my paper *Constrained Hierarchical Selection: A
Combinatorial Counting Formula*.

The proofs do not define the rules of chess. That every legal position satisfies the three rules is argued in
the README. The app's JavaScript is tested, not proved.

To check the proofs, install [elan](https://github.com/leanprover/elan) and run, in this folder:

    lake exe cache get
    lake build

The first command downloads a prebuilt Mathlib, several gigabytes on disk.
