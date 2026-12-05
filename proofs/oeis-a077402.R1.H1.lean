import OMAReductions.R_oeis_a077402_R1

namespace Fin4

def dg (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % b :: dg b f (n / b)

theorem dg_eq (b : ℕ) (hb : 1 < b) : ∀ f n : ℕ, n < b ^ f → dg b f n = Nat.digits b n := by
  intro f
  induction f with
  | zero =>
    intro n h
    rw [pow_zero] at h
    have : n = 0 := by omega
    subst this
    rw [Nat.digits_zero]
    rfl
  | succ f ih =>
    intro n h
    unfold dg
    split
    · rename_i h0
      rw [h0, Nat.digits_zero]
    · rename_i h0
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h0), ih]
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact h

def rev (n : ℕ) : ℕ := n + Nat.ofDigits 3 (dg 3 200 n).reverse

def ok : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, n => decide (n < 3 ^ 200) && decide ((dg 3 200 n).reverse ≠ dg 3 200 n) &&
      ok f (k + 1) (rev n)

theorem ok_spec : ∀ f k n : ℕ, ok f k n = true → ∀ j, j < f →
    ¬ OMA.S_oeis_a077402.isPalBase3 (Nat.iterate OMA.S_oeis_a077402.revAdd3 j n) := by
  intro f
  induction f with
  | zero => intro k n _ j hj; omega
  | succ f ih =>
    intro k n h j hj
    unfold ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlt, hne⟩, hrec⟩ := h
    have hd : dg 3 200 n = Nat.digits 3 n := dg_eq 3 (by omega) 200 n hlt
    cases j with
    | zero =>
      rw [Function.iterate_zero_apply]
      unfold OMA.S_oeis_a077402.isPalBase3
      rw [← hd]
      exact hne
    | succ j =>
      rw [Function.iterate_succ_apply]
      have : OMA.S_oeis_a077402.revAdd3 n = rev n := by
        unfold OMA.S_oeis_a077402.revAdd3 rev
        rw [hd]
      rw [this]
      exact ih (k + 1) (rev n) hrec j (by omega)

set_option maxRecDepth 100000 in
theorem table : ok 51 0 103 = true := by decide +kernel

end Fin4

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  exact Fin4.ok_spec _ _ _ Fin4.table k (by omega)
