import OMAReductions.R_oeis_a094709_R1

theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n h1 h2
  have e : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases e with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    simp [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two]
    norm_num
  · refine ⟨1, ?_⟩
    simp [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
    norm_num
  · refine ⟨1, ?_⟩
    simp [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    norm_num
