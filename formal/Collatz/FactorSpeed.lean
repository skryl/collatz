import Collatz.FactorFast
import Collatz.FactorPade

/-!
# Additional factorial quotient certificates

Each row checks a grid of H positions by kernel reduction on natural
numbers. The lists give the factorial indices in the numerator and the
denominator, omitting the initial entry A from the denominator. Each
occurrence in a list counts once, including repeated entries.
-/

namespace Collatz.Barrier.Strong.Factor

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8388608

private def p1 : List ℕ :=
  [1, 3, 8, 20, 21, 30, 45, 48, 70, 112, 168, 280, 420, 630, 1008, 2520]

private def q1 : List ℕ :=
  [15, 24, 40, 56, 90, 140, 210, 336, 504, 840, 1260]

private theorem certificate1 : Certificate 5040 1869 1 926 5384 13 p1 q1 := by
  constructor
  all_goals first
    | apply Fast.grid_of (m := 32) <;> decide +kernel
    | decide +kernel

/-- Common divisor for the range 0m ≤ d ≤ 600m of the binary discrepancy. -/
theorem row1 : HasFactor 5040 1869 1 926 5384 13 := certificate1.hasFactor

private def p2 : List ℕ :=
  [1, 1, 2, 2, 2, 2, 3, 5, 5, 7, 8, 12, 12, 12, 12, 16, 18, 18, 20, 30, 30, 30, 42, 42, 45,
   63, 70, 70, 105, 112, 120, 168, 180, 252, 420, 630, 1008, 2520]

private def q2 : List ℕ :=
  [6, 6, 6, 10, 10, 10, 14, 14, 15, 15, 24, 24, 35, 35, 36, 40, 56, 60, 60, 84, 90, 126,
   126, 210, 210, 336, 504, 840, 1260]

private theorem certificate2 : Certificate 5040 1833 1 1022 6095 31 p2 q2 := by
  constructor
  all_goals first
    | apply Fast.grid_of (m := 32) <;> decide +kernel
    | decide +kernel

/-- Common divisor for the range 600m ≤ d ≤ 832m of the binary discrepancy. -/
theorem row2 : HasFactor 5040 1833 1 1022 6095 31 := certificate2.hasFactor

private def p3 : List ℕ :=
  [1, 1, 1, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8, 12, 12, 20, 20, 20, 20, 20, 28, 28, 30, 30, 42,
   48, 48, 48, 50, 50, 50, 70, 70, 70, 80, 112, 120, 120, 120, 168, 168, 175, 200, 280,
   280, 300, 420, 420, 700, 700, 1050, 1680, 4200]

private def q3 : List ℕ :=
  [4, 10, 10, 10, 16, 16, 24, 24, 24, 24, 25, 25, 25, 40, 40, 40, 40, 56, 56, 60, 60, 60,
   84, 100, 100, 140, 140, 140, 140, 150, 210, 210, 240, 336, 350, 350, 560, 840, 840,
   1400, 2100]

private theorem certificate3 : Certificate 8400 3017 1 1603 12136 43 p3 q3 := by
  constructor
  all_goals first
    | apply Fast.grid_of (m := 32) <;> decide +kernel
    | decide +kernel

/-- Common divisor for the range 832m ≤ d ≤ 895m of the binary discrepancy. -/
theorem row3 : HasFactor 8400 3017 1 1603 12136 43 := certificate3.hasFactor

private def p4 : List ℕ :=
  [1, 1, 1, 1, 1, 2, 3, 3, 3, 5, 5, 5, 7, 8, 8, 8, 9, 12, 12, 12, 12, 12, 18, 18, 18, 18,
   21, 21, 28, 30, 30, 30, 30, 30, 42, 42, 42, 42, 45, 72, 72, 75, 75, 75, 75, 100, 105,
   105, 105, 120, 140, 168, 175, 180, 180, 180, 252, 252, 252, 300, 420, 420, 450, 630,
   630, 1050, 1050, 1575, 2520, 6300]

private def q4 : List ℕ :=
  [6, 6, 6, 6, 10, 10, 14, 14, 15, 15, 15, 15, 20, 24, 24, 25, 35, 35, 35, 36, 36, 36, 36,
   40, 60, 60, 60, 84, 84, 84, 84, 90, 90, 90, 126, 126, 150, 150, 150, 200, 210, 210, 210,
   225, 315, 350, 360, 504, 525, 525, 840, 1260, 1260, 2100, 3150]

private theorem certificate4 : Certificate 12600 4493 1 2579 18739 57 p4 q4 := by
  constructor
  all_goals first
    | apply Fast.grid_of (m := 32) <;> decide +kernel
    | decide +kernel

/-- Common divisor for the range 895m ≤ d ≤ 1000m of the binary discrepancy. -/
theorem row4 : HasFactor 12600 4493 1 2579 18739 57 := certificate4.hasFactor

end Collatz.Barrier.Strong.Factor
