import OMAReductions.R_mo_342609_R1_H1_R1_H1_R1

theorem key_sol (s : Finset ℕ) : (∀ p ∈ s, p.Prime ∧ 5 ≤ p) → s.card ≤ 3 →
    (s.card = 0 → ∏ p ∈ s, p ≤ ∏ p ∈ s, (p - 1)) ∧
    (s.card = 1 → 4 * ∏ p ∈ s, p ≤ 5 * ∏ p ∈ s, (p - 1)) ∧
    (s.card = 2 → (∃ y ∈ s, 7 ≤ y) ∧ 24 * ∏ p ∈ s, p ≤ 35 * ∏ p ∈ s, (p - 1)) ∧
    (s.card = 3 → 240 * ∏ p ∈ s, p ≤ 385 * ∏ p ∈ s, (p - 1)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s hx ih =>
    intro hp hc
    have hxs : x ∉ s := fun h => lt_irrefl x (hx x h)
    rw [Finset.card_insert_of_notMem hxs] at hc ⊢
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    have ih' := ih (fun p h => hp p (Finset.mem_insert_of_mem h)) (by omega)
    have hxp := hp x (Finset.mem_insert_self _ _)
    have step : ∀ c d A B u v : ℕ, d ≤ x → 1 ≤ d → u * A ≤ v * B →
        u * (d - 1) * c = c * u * (d - 1) → (u * (d - 1)) * (x * A) ≤ (v * d) * ((x - 1) * B) := by
      intro c d A B u v hd hd1 h _
      have h1 : (d - 1) * x ≤ d * (x - 1) := by
        rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
        have : d * x = d * x := rfl
        omega
      calc (u * (d - 1)) * (x * A) = ((d - 1) * x) * (u * A) := by ring
        _ ≤ (d * (x - 1)) * (v * B) := Nat.mul_le_mul h1 h
        _ = (v * d) * ((x - 1) * B) := by ring
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro h
      have hs : s = ∅ := Finset.card_eq_zero.1 (by omega)
      subst hs
      simp only [Finset.prod_empty, mul_one]
      omega
    · intro h
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
      have hy5 := (hp y (by simp [hy])).2
      have hyx := hx y (by simp [hy])
      have x7 : 7 ≤ x := by
        by_contra hh
        have : x = 6 := by omega
        rw [this] at hxp
        exact absurd hxp.1 (by norm_num)
      refine ⟨⟨x, Finset.mem_insert_self _ _, x7⟩, ?_⟩
      have h2 := ih'.2.1 (by omega)
      have := step 1 7 _ _ 4 5 x7 (by omega) h2 (by ring)
      norm_num at this ⊢
      omega
    · intro h
      obtain ⟨⟨y, hy, hy7⟩, h2⟩ := ih'.2.2.1 (by omega)
      have hyx := hx y hy
      have x11 : 11 ≤ x := by
        by_contra hh
        have : x = 8 ∨ x = 9 ∨ x = 10 := by omega
        rcases this with e | e | e <;> rw [e] at hxp <;> exact absurd hxp.1 (by norm_num)
      have := step 1 11 _ _ 24 35 x11 (by omega) h2 (by ring)
      norm_num at this ⊢
      omega

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R1.H1 := by
  intro s hp hc a b
  have k := key_sol s hp hc
  have h : 240 * a ≤ 385 * b := by
    have e : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases e with e | e | e | e
    · have := k.1 e
      change a ≤ b at this
      omega
    · have := k.2.1 e
      change 4 * a ≤ 5 * b at this
      omega
    · have := (k.2.2.1 e).2
      change 24 * a ≤ 35 * b at this
      omega
    · exact k.2.2.2 e
  have h1 : 48 * a ≤ 77 * b := by omega
  have h2 : (48 * a) * (125 * a) ≤ (77 * b) * (77 * a + 77 * b) :=
    Nat.mul_le_mul h1 (by omega)
  have e1 : (48 * a) * (125 * a) = 6000 * (a * a) := by ring
  have e2 : (77 * b) * (77 * a + 77 * b) = 5929 * (b * (a + b)) := by ring
  omega
