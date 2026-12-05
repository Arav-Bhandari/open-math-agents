import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos430_erdos_430_R1_H1_R1.H2 := by
  intro n p r hn he hp hr hp3 hr3 hnp hnr hpn hrn
  by_contra hne
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hne
  have h : 2 * p * r ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left h2r hpr)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd h2p (even_iff_two_dvd.mp he) hpn) hrn
  have hle := Nat.le_of_dvd hn h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : p * p ≤ p * r := Nat.mul_le_mul_left p hlt.le
    rw [mul_assoc] at hle
    omega
  · have h1 : r * r ≤ p * r := Nat.mul_le_mul_right r hlt.le
    rw [mul_assoc] at hle
    omega
