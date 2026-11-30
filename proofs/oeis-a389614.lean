import OMAStatements.S_oeis_a389614
import Mathlib.Tactic

open OMA.S_oeis_a389614 in
/-- OEIS A389614: `a n` is defined as `2*n^2 + 1 - (m*n - 3*m*(m+1)/2)` with `m = n/3`;
    the stated identity is exactly the definition. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := by
  intro n
  rfl
