import OMAReductions.R_oeis_a171749_R1

open Polynomial

theorem OMA.solution : OMA.R_oeis_a171749_R1.H2 := by
  unfold OMA.R_oeis_a171749_R1.H2
  have hdeg : (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  have hprim : (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h2 := hr 0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h2
    norm_num at h1 h2
    have : r ∣ 1 := by
      have := dvd_sub h1 (dvd_mul_of_dvd_left h2 3)
      norm_num at this
      exact this
    exact isUnit_of_dvd_one this
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).map (Int.castRingHom ℚ) =
      C (4 : ℚ) * X ^ 2 + C 7 * X + C 2 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    norm_num
  rw [hmap]
  have hdq : (C (4 : ℚ) * X ^ 2 + C 7 * X + C 2 : ℚ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [mem_roots'] at hx
  have h := hx.2
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  have hsq : IsSquare (17 : ℚ) := ⟨8 * x + 7, by linear_combination (-16 : ℚ) * h⟩
  have : IsSquare (17 : ℕ) := by
    rw [← Rat.isSquare_natCast_iff]
    exact_mod_cast hsq
  obtain ⟨m, hm⟩ := this
  have : m ≤ 4 := by
    by_contra hc
    have : 5 * 5 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases m <;> omega
