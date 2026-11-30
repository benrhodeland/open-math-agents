import OMAStatements.S_oeis_a121177
import Mathlib.Tactic

open OMA.S_oeis_a121177 in
/-- Weidmann's closed form for OEIS A121177: `a n = (5^n - 5) / 10` for `n >= 1`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  -- (-1)^(2n) = 1 because 2n is even.
  have hneg : ((-1 : ℚ)) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  -- (2n) / 2 = n in ℕ.
  have hdiv : (2 * n) / 2 = n := by
    omega
  -- For n >= 1, (n : ℤ) - 1 = (n - 1 : ℕ).
  have hz : ((n : ℕ) : ℤ) - 1 = (n - 1 : ℕ) := by
    omega
  calc
    a n = (1 / 2 : ℚ) * (3 - 2 * ((-1 : ℚ)) ^ (2 * n)) *
        (5 : ℚ) ^ ((((2 * n) / 2 : ℕ) : ℤ) - 1) - 1 / 2 := by
      simp only [a, m]
    _ = (1 / 2 : ℚ) * (5 : ℚ) ^ (((n : ℕ) : ℤ) - 1) - 1 / 2 := by
      rw [hneg, hdiv]
      ring_nf
    _ = (1 / 2 : ℚ) * (5 : ℚ) ^ (n - 1) - 1 / 2 := by
      rw [hz]
      simp
    _ = ((5 : ℚ) ^ (n - 1) - 1) / 2 := by
      ring
    _ = ((5 : ℚ) ^ n - 5) / 10 := by
      have hpow : (5 : ℚ) ^ n = 5 * (5 : ℚ) ^ (n - 1) := by
        have : n = 1 + (n - 1) := by omega
        conv =>
          lhs
          rw [this, pow_add, pow_one]
      rw [hpow]
      ring
