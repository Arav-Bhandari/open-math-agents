import OMAReductions.R_oeis_a268000_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a268000_R1.H1 := by
  intro k hk h
  have key : ∀ q ∈ k.primeFactors, (q - 1) ∣ (k - 1) ∧ ((q : ℤ) ∣ ((k / q : ℕ) : ℤ) - 1) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqk := Nat.dvd_of_mem_primeFactors hq
    have h1 : (q : ℤ) ∣ (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)),
        ((k / p : ℕ) : ℤ)) - 1 := (Int.natCast_dvd_natCast.mpr hqk).trans h
    have hother : ∀ p ∈ k.primeFactors, p ≠ q → q ∣ k / p := by
      intro p hp hpq
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpk := Nat.dvd_of_mem_primeFactors hp
      have : q ∣ p * (k / p) := by
        rw [Nat.mul_div_cancel' hpk]
        exact hqk
      rcases hqp.dvd_mul.mp this with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp h2).symm hpq
      · exact h2
    have hq1 : ¬ (q : ℤ) ∣ 1 := by
      intro hc
      have : q ∣ 1 := by exact_mod_cast hc
      exact hqp.ne_one (Nat.dvd_one.mp this)
    have hmem : q ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) := by
      by_contra hc
      apply hq1
      have h2 : (q : ℤ) ∣ ∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)),
          ((k / p : ℕ) : ℤ) := by
        refine Finset.dvd_sum (fun p hp => ?_)
        have hpq : p ≠ q := by
          rintro rfl
          exact hc hp
        exact Int.natCast_dvd_natCast.mpr (hother p (Finset.mem_filter.mp hp).1 hpq)
      have := dvd_sub h2 h1
      rwa [sub_sub_cancel] at this
    refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
    rw [← Finset.add_sum_erase _ _ hmem] at h1
    have h2 : (q : ℤ) ∣ ∑ p ∈ (k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1))).erase q,
        ((k / p : ℕ) : ℤ) := by
      refine Finset.dvd_sum (fun p hp => ?_)
      rw [Finset.mem_erase] at hp
      exact Int.natCast_dvd_natCast.mpr (hother p (Finset.mem_filter.mp hp.2).1 hp.1)
    have := dvd_sub h1 h2
    have e : ∀ a b : ℤ, a + b - 1 - b = a - 1 := fun a b => by ring
    rwa [e] at this
  have hk0 : k ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqq
    have hqk : q ∣ k := dvd_trans (dvd_mul_right q q) hqq
    have hq : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqk, hk0⟩
    have h1 := (key q hq).2
    have h2 : q ∣ k / q := (Nat.dvd_div_iff_mul_dvd hqk).mpr hqq
    have h3 := dvd_sub (Int.natCast_dvd_natCast.mpr h2) h1
    rw [sub_sub_cancel] at h3
    have : q ∣ 1 := by exact_mod_cast h3
    exact hqp.ne_one (Nat.dvd_one.mp this)
  · intro p hp
    refine ⟨(key p hp).1, ?_⟩
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have h1 : 1 ≤ k / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hpk) (Nat.prime_of_mem_primeFactors hp).pos
    have h2 := (key p hp).2
    rw [← Nat.cast_one, ← Nat.cast_sub h1] at h2
    exact Int.natCast_dvd_natCast.mp h2
