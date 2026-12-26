# Spec: Lean proofs of the counting formulas

Status: verified, 2026-12-26

## Goal

The formulas of the README are stated and proved in Lean 4 with Mathlib, in `lean/`. Acceptance: `lake build` succeeds, and every theorem depends only on Lean's three standard axioms.

## Requirements

| # | Requirement | Verified by |
|---|---|---|
| L1 | Part 1: the nested sum counts the piece combinations and equals both closed forms; the generating polynomial counts them by size; the chess numbers | build, axiom report |
| L2 | The formula for Constrained Hierarchical Selection, and the piece combinations as one case of it | build, axiom report |
| L3 | Part 2 and Other games: for every board with r ranks and f files and every army, the number of arrangements that satisfy the three rules equals the sum in the README | build, axiom report; review compares the definitions with the README |
| L4 | For standard chess that number is exactly 23937533792747905898433845980097921846050276105440, with 8,694 materials per side | the same, and it matches `npm test` |
| L5 | No `sorry`, `admit`, custom axiom or `native_decide` | search and axiom report |
| L6 | The README says what is proved, what is only tested, and how the two counts are related | review |

## Not included

Whether each legal chess position satisfies the three rules is argued in the README, not in Lean: that needs the rules of chess. The app's JavaScript is tested, not proved.

## Traceability

| # | Status | Evidence |
|---|---|---|
| L1 | verified | `lake build`: "Build completed successfully (6777 jobs)"; axiom reports list only `propext`, `Classical.choice`, `Quot.sound`: `card_combinations_eq_nestedSum`, `nestedSum_closed`, `closed_form_cumulative`, `coeff_generating`, `chess_2916` |
| L2 | verified | the same build and axioms: `theorem_one`, `fillCount_two_containers`, `T_eq_combinations`; direct enumeration gives the same values in 7 cases of the product and 1,001 cases of the general formula |
| L3 | verified | the same build and axioms: `card_valid`, `symmetry_dvd`, `mem_feasible`; definitions compared with the README; direct enumeration agrees on 4 small boards |
| L4 | verified | the same build and axioms: `card_chessArrangements`, `card_chessMaterials`; `npm test`: 25 pass, 0 fail, with the same number |
| L5 | verified | search for `sorry`, `admit`, `axiom`, `native_decide` in `lean/ChessUpperBound`: no matches; axiom reports as above |
| L6 | verified | independent review of the README; its findings on the wording were corrected |
