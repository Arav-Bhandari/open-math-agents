import OMAReductions.R_oeis_a007531_R1


theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  intro n k hk h
  have h720 : Nat.factorial k ≤ 720 := (Nat.factorial_le hk).trans (le_of_eq (by decide))
  have hn : n ≤ 9 := by
    by_contra hc
    have h10 : 10 ≤ n := by omega
    have h1 : 10 * 10 * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul h10 h10)
    have h2 : n ^ 3 = n * n * n := by ring
    omega
  interval_cases n <;> interval_cases k <;> revert h <;> decide
