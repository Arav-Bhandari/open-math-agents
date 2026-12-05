import OMAReductions.R_oeis_a317058_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1.H1 := by
  intro m k p hk hp hpm
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hunits : (∑ x : ZMod p, x ^ k) = ∑ u : (ZMod p)ˣ, ((u : ZMod p)) ^ k := by
    let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
    have hmap : Finset.univ.map φ = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨u, rfl⟩
        exact u.ne_zero
      · intro hx
        exact ⟨Units.mk0 x hx, rfl⟩
    rw [← Finset.sum_erase Finset.univ (f := fun x : ZMod p => x ^ k) (a := 0)
      (zero_pow (by omega)), ← hmap, Finset.sum_map]
    rfl
  have hfull : (∑ x : ZMod p, x ^ k) = if (p - 1) ∣ k then -1 else 0 := by
    rw [hunits]
    have := FiniteField.sum_pow_units (ZMod p) k
    rw [ZMod.card] at this
    exact this
  have hblock : (∑ i ∈ Finset.range p, (i : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have hsum : ∀ c : ℕ, (∑ i ∈ Finset.range (p * c), (i : ZMod p) ^ k) =
      (c : ZMod p) * ∑ x : ZMod p, x ^ k := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have : (∑ i ∈ Finset.range p, ((p * c + i : ℕ) : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
        rw [← hblock]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [this, Nat.cast_succ]
      ring
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := hsum (m / p)
  rw [Nat.mul_div_cancel' hpm] at h
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [h, hfull]
  split
  · rw [Nat.cast_mul, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rw [mul_zero, Nat.cast_zero]
