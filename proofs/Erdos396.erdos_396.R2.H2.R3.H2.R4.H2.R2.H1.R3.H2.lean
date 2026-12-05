import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H2 := by
  intro k K B M T hK hM hT
  classical
  set S1 := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T with hS1
  set S2 := (range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1) with hS2
  set c := (T + 2 * K - 1) / (4 * K) with hc
  have hsub : S1 ⊆ S2 ∪ range c := by
    intro t ht
    rw [hS1, mem_filter, mem_range] at ht
    rw [mem_union, mem_range]
    by_cases htc : t < c
    · exact Or.inr htc
    refine Or.inl ?_
    rw [hS2, mem_filter, mem_range]
    refine ⟨ht.1, fun p hp _ i hi hd => ?_⟩
    have h1 := ht.2 i hi p hp hd
    have h2 : T + 2 * K - 1 < (t + 1) * (4 * K) :=
      (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
    have h3 : T ≤ 4 * K * t + 2 * K := by
      have : (t + 1) * (4 * K) = 4 * K * t + 4 * K := by ring
      omega
    have h4 : M * T ≤ M * (4 * K * t + 2 * K) := Nat.mul_le_mul_left _ h3
    have h5 : 2 * M * t + M ≤ 2 * (M * (t + 1) - 1) := by
      have : 2 * (M * (t + 1)) = 2 * M * t + 2 * M := by ring
      omega
    have h6 : M * (4 * K * t + 2 * K) = 2 * K * (2 * M * t + M) := by ring
    have h7 : 2 * K * p ^ 2 ≤ 2 * K * (2 * (M * (t + 1) - 1)) :=
      le_trans h1 (le_trans h4 (h6 ▸ Nat.mul_le_mul_left _ h5))
    exact Nat.le_of_mul_le_mul_left h7 (by omega)
  have hcard : S1.card ≤ S2.card + c := by
    refine le_trans (card_le_card hsub) (le_trans (card_union_le _ _) ?_)
    rw [card_range]
  have h8 : T ≤ K * S2.card + K * c := by
    rw [← mul_add]
    exact le_trans hT (Nat.mul_le_mul_left _ hcard)
  have h9 : 4 * (K * c) ≤ T + 2 * K - 1 := by
    have h := Nat.div_mul_le_self (T + 2 * K - 1) (4 * K)
    rw [← hc] at h
    have : c * (4 * K) = 4 * (K * c) := by ring
    omega
  have h10 : 2 * K * S2.card = 2 * (K * S2.card) := by ring
  rw [h10]
  rcases Nat.eq_zero_or_pos S2.card with h0 | h0
  · rw [h0] at h8 ⊢
    have h11 : T + 2 * K - 1 < 4 * K := by omega
    have h12 : c = 0 := Nat.div_eq_of_lt h11
    rw [h12] at h8
    omega
  · have : K ≤ K * S2.card := Nat.le_mul_of_pos_right _ h0
    omega
