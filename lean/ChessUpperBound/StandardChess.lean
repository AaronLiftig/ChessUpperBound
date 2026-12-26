import ChessUpperBound.Positions

/-!
# The upper bound for standard chess

The general formula of `ChessUpperBound.Positions` for the 8 × 8 board, 8 pawns, one queen, two
rooks, two bishops and two knights a side, where pawns promote to all four types. The value comes
from the grouped sum `card_valid_grouped`, which the Lean kernel evaluates.
-/

namespace ChessUpperBound

open Finset Nat

/-- The piece types of standard chess besides the king and the pawns. -/
inductive Piece
  | queen
  | rook
  | bishop
  | knight
  deriving DecidableEq, Fintype

/-- The starting army of standard chess. -/
def army : Piece → ℕ
  | .queen => 1
  | .rook => 2
  | .bishop => 2
  | .knight => 2

/-- The materials one side can have in standard chess. -/
abbrev chessMaterials : Finset (Material Piece) := feasible 8 army fun _ => True

/-- The arrangements of standard chess that satisfy the three rules. -/
abbrev chessArrangements : Finset (Arrangement 8 8 Piece) := {x | Valid 8 army (fun _ => True) x}

/-- The numbers of queens, rooks, bishops and knights as a function on the types. -/
def pieces (q r b n : ℕ) : Piece → ℕ
  | .queen => q
  | .rook => r
  | .bishop => b
  | .knight => n

theorem sum_piece (g : Piece → ℕ) :
    ∑ t, g t = g .queen + g .rook + g .bishop + g .knight := by
  rw [show (univ : Finset Piece) = {.queen, .rook, .bishop, .knight} from rfl]
  simp [add_assoc]

theorem prod_piece (g : Piece → ℕ) :
    ∏ t, g t = g .queen * g .rook * g .bishop * g .knight := by
  rw [show (univ : Finset Piece) = {.queen, .rook, .bishop, .knight} from rfl]
  simp [mul_assoc]

/-- A sum over the materials of one side, written with one variable for each kind of man. -/
theorem sum_chessMaterials (g : Material Piece → ℕ) :
    ∑ W ∈ chessMaterials, g W =
      ∑ p ∈ range 9, ∑ q ∈ range 10, ∑ r ∈ range 11, ∑ b ∈ range 11, ∑ n ∈ range 11,
        if p + ((q - 1) + (r - 2) + (b - 2) + (n - 2)) ≤ 8 then g (p, pieces q r b n) else 0 := by
  rw [chessMaterials, feasible, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  simp only [← sum_product']
  refine sum_nbij' (fun c => (c .queen, c .rook, c .bishop, c .knight))
    (fun c => pieces c.1 c.2.1 c.2.2.1 c.2.2.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have h := Fintype.mem_piFinset.1 hc
    simp only [mem_product]
    exact ⟨h .queen, h .rook, h .bishop, h .knight⟩
  · intro c hc
    simp only [mem_product] at hc
    refine Fintype.mem_piFinset.2 fun t => ?_
    cases t
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  · intro c _
    funext t
    cases t <;> rfl
  · intro c _
    rfl
  · intro c _
    have hc : pieces (c .queen) (c .rook) (c .bishop) (c .knight) = c := by
      funext t
      cases t <;> rfl
    simp only [hc, sum_piece, army, not_true_eq_false, false_imp_iff, implies_true, and_true]

/-- Each side can have 8,694 materials. -/
theorem card_chessMaterials : #chessMaterials = 8694 := by
  have h : ∀ e, (∑ p ∈ range 9, if p + e ≤ 8 then 1 else 0) = 9 - e := fun e => by
    rw [← card_filter, show ({p ∈ range 9 | p + e ≤ 8} : Finset ℕ) = range (9 - e) by
      ext p; simp only [mem_filter, mem_range]; omega, card_range]
  rw [card_eq_sum_ones, sum_chessMaterials, sum_comm]
  rw [sum_congr rfl fun q _ => sum_comm]
  rw [sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_comm]
  rw [sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun b _ => sum_comm]
  simp only [h]
  decide +kernel

/-- The common denominator for standard chess. -/
theorem denominator_chess : denominator 8 army (fun _ => True) = 17340121312772751360000000 := by
  rw [denominator, prod_piece]
  decide +kernel

/-- The weight of a group with the number of knights eliminated, which leaves three sums. The outer
condition only skips cases where every term is 0. -/
theorem sideWeight_chess {p : ℕ} (hp : p < 9) (n : ℕ) : sideWeight 8 army (fun _ => True) p n =
    ∑ q ∈ range 10, ∑ r ∈ range 11, if q + r ≤ n ∧ p + ((q - 1) + (r - 2)) ≤ 8 then
      ∑ b ∈ range 11,
        if q + r + b ≤ n ∧ p + ((q - 1) + (r - 2) + (b - 2) + (n - (q + r + b) - 2)) ≤ 8 then
          17340121312772751360000000 / (q ! * r ! * b ! * (n - (q + r + b))!) else 0
      else 0 := by
  rw [sideWeight, sum_filter, sum_chessMaterials, sum_eq_single_of_mem p (mem_range.2 hp)]
  · refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
    simp only [sum_piece, symmetry, prod_piece, pieces, true_and, denominator_chess]
    by_cases h0 : q + r ≤ n ∧ p + ((q - 1) + (r - 2)) ≤ 8
    · rw [ite_eq_left h0]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : q + r + b ≤ n ∧
          p + ((q - 1) + (r - 2) + (b - 2) + (n - (q + r + b) - 2)) ≤ 8
      · rw [ite_eq_left h, sum_eq_single_of_mem (n - (q + r + b)) (mem_range.2 (by omega))]
        · rw [ite_eq_left h.2, ite_eq_left (by omega)]
        · intro k _ hk
          rw [ite_eq_right (c := q + r + b + k = n) (by omega), ite_self]
      · rw [ite_eq_right h]
        refine sum_eq_zero fun k _ => ?_
        split_ifs with h1 h2
        · refine absurd ⟨by omega, ?_⟩ h
          rwa [show n - (q + r + b) = k by omega]
        · rfl
        · rfl
    · rw [ite_eq_right h0]
      refine sum_eq_zero fun b _ => sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · exact absurd ⟨by omega, by omega⟩ h0
      · rfl
      · rfl
  · intro p' _ hp'
    simp [hp']

/-- The weights for standard chess: row `p`, entry `n` is the weight for `p` pawns and `n` pieces.
Entries that are not listed are 0. -/
def weightTable : List (List ℕ) :=
  [[17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147969035202327478272000000,
    98646023468218318848000000, 56369156267553325056000000, 28184578133776662528000000,
    12526479170567405568000000, 5010586889754378240000000, 1822017260856567398400000,
    606882742820418355200000, 185844355736430182400000, 50036581045075968000000,
    10723290684515942400000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147969035202327478272000000,
    98646023468218318848000000, 56369156267553325056000000, 28184578133776662528000000,
    12526431385841565696000000, 5010429200159106662400000, 1819193183559430963200000,
    601074509394581913600000, 170524572632167219200000, 36937593074221056000000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147969035202327478272000000,
    98646023468218318848000000, 56369156267553325056000000, 28184148071244103680000000,
    12524997844066369536000000, 4994344861441405747200000, 1786967164453021286400000,
    532866591730748620800000, 115533910135642521600000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147969035202327478272000000,
    98646023468218318848000000, 56365715767292854272000000, 28172536382865014784000000,
    12440275525152276480000000, 4831609199121137664000000, 1507082468263723008000000,
    323024746677534720000000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147969035202327478272000000,
    98621939966395023360000000, 56283143761041555456000000, 27762256726803873792000000,
    11700567969151057920000000, 3786127182470578176000000, 789738163955564544000000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184961294002909347840000000, 147824534191387705344000000,
    98116186428105818112000000, 54476881124294393856000000, 24781923376171057152000000,
    8208460204773212160000000, 1633664207013543936000000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    184961294002909347840000000, 184238788948210483200000000, 145223515994471792640000000,
    91035636892056944640000000, 44072808336630743040000000, 14630727357652008960000000,
    2709393955120742400000000],
   [17340121312772751360000000, 69360485251091005440000000, 138720970502182010880000000,
    182071273784113889280000000, 173401213127727513600000000, 121380849189409259520000000,
    60690424594704629760000000, 19507636476869345280000000, 3251272746144890880000000],
   [17340121312772751360000000, 69360485251091005440000000, 130050909845795635200000000,
    147391031158568386560000000, 108375758204829696000000000, 52020363938318254080000000,
    15172606148676157440000000, 2167515164096593920000000]]

/-- The entry of `weightTable` for `p` pawns and `n` pieces. -/
def chessWeight (p n : ℕ) : ℕ := (weightTable.getD p []).getD n 0

/-- The table has the correct weights. -/
theorem sideWeight_eq_chessWeight :
    ∀ p < 9, ∀ n < 16, sideWeight 8 army (fun _ => True) p n = chessWeight p n := by
  intro p hp n hn
  rw [sideWeight_chess hp]
  revert p n
  decide +kernel

/-- The kernel evaluates the grouped sum. -/
theorem grouped_value :
    ∑ q ∈ range 9 ×ˢ range 16, ∑ q' ∈ range 9 ×ˢ range 16,
      ((8 - 2) * 8).choose (q.1 + q'.1) * (q.1 + q'.1).choose q.1 *
        (8 * 8 - q.1 - q'.1).descFactorial (2 + (q.2 + q'.2)) *
          (chessWeight q.1 q.2 * chessWeight q'.1 q'.2) =
      23937533792747905898433845980097921846050276105440 * 17340121312772751360000000 ^ 2 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The number of arrangements of men on the 8 × 8 board that satisfy the three rules. This is an
upper bound on the number of legal chess positions, about 2.394 × 10^49. -/
theorem card_chessArrangements :
    #chessArrangements = 23937533792747905898433845980097921846050276105440 := by
  have h := card_valid_grouped 8 8 8 army (fun _ => True)
  rw [denominator_chess, sum_piece,
    show army .queen + army .rook + army .bishop + army .knight + 8 + 1 = 16 from rfl] at h
  have hw : ∀ q ∈ range (8 + 1) ×ˢ range 16,
      sideWeight 8 army (fun _ => True) q.1 q.2 = chessWeight q.1 q.2 := fun q hq =>
    sideWeight_eq_chessWeight q.1 (mem_range.1 (mem_product.1 hq).1) q.2
      (mem_range.1 (mem_product.1 hq).2)
  rw [sum_congr rfl fun q hq => sum_congr rfl fun q' hq' => by rw [hw q hq, hw q' hq'],
    grouped_value] at h
  obtain ⟨d, hd⟩ : ∃ d, d = 17340121312772751360000000 ^ 2 := ⟨_, rfl⟩
  have hpos : 0 < d := by rw [hd]; norm_num
  rw [← hd] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

/-! ## Small cases

These values are known without the formula. -/

/-- Only the two kings on the 8 × 8 board: 64 squares for one and 63 for the other. -/
example : #{x : Arrangement 8 8 Empty | Valid 0 (fun _ => 0) (fun _ => True) x} = 64 * 63 := by
  rw [card_valid]
  decide +kernel

/-- Only the two kings on a 2 × 2 board, checked by listing every arrangement. -/
example : #{x : Arrangement 2 2 Empty | Valid 0 (fun _ => 0) (fun _ => True) x} = 4 * 3 := by
  decide +kernel

/-- One pawn and one rook a side on a board with 3 ranks and 1 file, by listing every arrangement
and by the formula. -/
example : #{x : Arrangement 3 1 Unit | Valid 1 (fun _ => 1) (fun _ => True) x} = 22 := by
  decide +kernel

example : #{x : Arrangement 3 1 Unit | Valid 1 (fun _ => 1) (fun _ => True) x} = 22 := by
  rw [card_valid]
  decide +kernel

/-- One pawn and one rook a side on a board with 3 ranks and 2 files. The brute-force enumeration
in `tests/counting.test.js` gives the same number. -/
example : #{x : Arrangement 3 2 Unit | Valid 1 (fun _ => 1) (fun _ => True) x} = 3578 := by
  rw [card_valid]
  decide +kernel

end ChessUpperBound
