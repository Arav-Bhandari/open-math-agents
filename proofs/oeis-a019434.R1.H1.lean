import OMAReductions.R_oeis_a019434_R1


theorem OMA.solution : OMA.R_oeis_a019434_R1.H1 := by
  intro k h1 h2 h3
  have key : ∀ k d : ℕ, 7 ≤ k → 2 ≤ d → d < 2 ^ 128 →
      (fun r => r * r % d)^[k] (2 % d) + 1 = d → ¬ (2 ^ (2 ^ k) + 1).Prime := by
    intro k d hk hd hlt hrem
    refine OMA.R_oeis_a019434_R1.not_prime_of_iter k d 128 hd hlt ?_ hrem
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hk
  interval_cases k
  · exact key _ 4485296422913 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 64658705994591851009055774868504577 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 167772161 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact absurd rfl h3
  · exact key _ 25991531462657 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 76861124116481 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 151413703311361 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 1766730974551267606529 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 2405286912458753 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 640126220763137 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 46931635677864055013377 (by omega) (by omega) (by norm_num) (by decide +kernel)
  · exact key _ 25409026523137 (by omega) (by omega) (by norm_num) (by decide +kernel)
