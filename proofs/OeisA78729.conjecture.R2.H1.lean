import OMAReductions.R_OeisA78729_conjecture_R2

def force_sol (x : ℕ) (k : ℕ → ℕ) : ℕ :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq_sol (x : ℕ) (k : ℕ → ℕ) : force_sol x k = k x := by
  cases x <;> rfl

def pm_sol (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else
      force_sol (e / 2) fun e2 => force_sol (pm_sol m a f e2) fun h =>
        if e % 2 = 0 then h * h % m else h * h % m * a % m

theorem pm_spec_sol (m a f : ℕ) : ∀ e, e < 2 ^ f → pm_sol m a f e = a ^ e % m := by
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm_sol]
  | succ f ih =>
    intro e he
    unfold pm_sol
    by_cases h0 : e = 0
    · subst h0
      simp
    rw [if_neg h0]
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    simp only [force_eq_sol]
    rw [ih _ h2]
    have hh : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m = a ^ (e / 2 + e / 2) % m := by
      rw [pow_add, ← Nat.mul_mod]
    rw [hh]
    split_ifs with h
    · rw [show e / 2 + e / 2 = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

def prodf_sol (l : List (ℕ × ℕ)) : ℕ := (l.map fun q => q.1 ^ q.2).prod

theorem mem_of_dvd_sol (q : ℕ) (hq : q.Prime) (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1.Prime)
    (h : q ∣ prodf_sol l) : ∃ x ∈ l, x.1 = q := by
  induction l with
  | nil =>
    simp [prodf_sol] at h
    exact absurd h hq.ne_one
  | cons y t ih =>
    have e : prodf_sol (y :: t) = y.1 ^ y.2 * prodf_sol t := by simp [prodf_sol]
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · have := hq.dvd_of_dvd_pow h
      exact ⟨y, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq (hl y List.mem_cons_self)).1 this).symm⟩
    · obtain ⟨x, hx, e⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

def cert_sol (N a : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (1 < N) && decide (N < 2 ^ 729) && decide (prodf_sol l = N - 1) &&
    decide (pm_sol N a 729 (N - 1) = 1) && l.all (fun q => decide (pm_sol N a 729 ((N - 1) / q.1) ≠ 1))

theorem cert_prime_sol (N a : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1.Prime)
    (h : cert_sol N a l = true) : N.Prime := by
  unfold cert_sol at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have cast : ∀ e, e < 2 ^ 729 → ((a : ZMod N) ^ e = 1 ↔ pm_sol N a 729 e = 1) := by
    intro e he
    rw [pm_spec_sol N a _ e he, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt h1]
  refine lucas_primality N (a : ZMod N) ?_ ?_
  · exact (cast _ (by omega)).2 h4
  · intro q hq hd
    rw [← h3] at hd
    obtain ⟨x, hx, rfl⟩ := mem_of_dvd_sol q hq l hl hd
    intro hc
    exact h5 x hx ((cast _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).1 hc)

def primes_sol : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

theorem primes_ok_sol : ∀ p ∈ primes_sol, p.Prime := by
  unfold primes_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

theorem use_sol (n k a N : ℕ) (l : List (ℕ × ℕ)) (hk : 0 < k)
    (hN : 1 + ∏ i ∈ Finset.range n, (k + i + 1) = N)
    (hm : l.all (fun x => decide (x.1 ∈ primes_sol)) = true)
    (h : cert_sol N a l = true) :
    ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range n, (k + i + 1)).Prime := by
  refine ⟨k, hk, hN ▸ cert_prime_sol _ a l (fun x hx => primes_ok_sol _ ?_) h⟩
  rw [List.all_eq_true] at hm
  exact of_decide_eq_true (hm x hx)

set_option maxRecDepth 100000 in
theorem c1_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 1, (k + i + 1)).Prime :=
  use_sol 1 1 2 3 [(2, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c2_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 2, (k + i + 1)).Prime :=
  use_sol 2 1 3 7 [(2, 1), (3, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c3_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 3, (k + i + 1)).Prime :=
  use_sol 3 2 2 61 [(2, 2), (3, 1), (5, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c5_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 5, (k + i + 1)).Prime :=
  use_sol 5 2 17 2521 [(2, 3), (3, 2), (5, 1), (7, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c6_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 6, (k + i + 1)).Prime :=
  use_sol 6 2 13 20161 [(2, 6), (3, 2), (5, 1), (7, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c7_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 7, (k + i + 1)).Prime :=
  use_sol 7 3 11 604801 [(2, 7), (3, 3), (5, 2), (7, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c8_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 8, (k + i + 1)).Prime :=
  use_sol 8 3 31 6652801 [(2, 7), (3, 3), (5, 2), (7, 1), (11, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c9_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 9, (k + i + 1)).Prime :=
  use_sol 9 5 31 726485761 [(2, 8), (3, 4), (5, 1), (7, 2), (11, 1), (13, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c10_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 10, (k + i + 1)).Prime :=
  use_sol 10 1 26 39916801 [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c11_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 11, (k + i + 1)).Prime :=
  use_sol 11 2 41 3113510401 [(2, 9), (3, 5), (5, 2), (7, 1), (11, 1), (13, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c12_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 12, (k + i + 1)).Prime :=
  use_sol 12 9 23 140792940288001 [(2, 11), (3, 5), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c13_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 13, (k + i + 1)).Prime :=
  use_sol 13 4 23 14820309504001 [(2, 12), (3, 5), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c14_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 14, (k + i + 1)).Prime :=
  use_sol 14 2 46 10461394944001 [(2, 14), (3, 6), (5, 3), (7, 2), (11, 1), (13, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c15_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 15, (k + i + 1)).Prime :=
  use_sol 15 8 41 641171050071552001 [(2, 12), (3, 7), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c16_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 16, (k + i + 1)).Prime :=
  use_sol 16 5 23 425757851430912001 [(2, 15), (3, 8), (5, 3), (7, 3), (11, 1), (13, 1), (17, 1), (19, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c17_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 17, (k + i + 1)).Prime :=
  use_sol 17 5 71 9366672731480064001 [(2, 16), (3, 8), (5, 3), (7, 3), (11, 2), (13, 1), (17, 1), (19, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c18_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 18, (k + i + 1)).Prime :=
  use_sol 18 3 23 8515157028618240001 [(2, 17), (3, 8), (5, 4), (7, 3), (11, 1), (13, 1), (17, 1), (19, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c19_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 19, (k + i + 1)).Prime :=
  use_sol 19 4 37 1077167364120207360001 [(2, 16), (3, 8), (5, 4), (7, 3), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c20_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 20, (k + i + 1)).Prime :=
  use_sol 20 7 43 2160489970321101619200001 [(2, 19), (3, 11), (5, 5), (7, 2), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c21_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 21, (k + i + 1)).Prime :=
  use_sol 21 5 31 3360762176055046963200001 [(2, 20), (3, 9), (5, 5), (7, 3), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c22_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 22, (k + i + 1)).Prime :=
  use_sol 22 6 61 423456034182935917363200001 [(2, 21), (3, 11), (5, 5), (7, 4), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c23_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 23, (k + i + 1)).Prime :=
  use_sol 23 18 73 5225019367931443328379715584000001 [(2, 22), (3, 10), (5, 6), (7, 3), (11, 2), (13, 2), (17, 1), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c24_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 24, (k + i + 1)).Prime :=
  use_sol 24 24 137 20007974164906320568399715106816000001 [(2, 24), (3, 12), (5, 6), (7, 3), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c25_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 25, (k + i + 1)).Prime :=
  use_sol 25 10 41 2847538570983836235027185664000001 [(2, 24), (3, 11), (5, 6), (7, 4), (11, 3), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c26_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 26, (k + i + 1)).Prime :=
  use_sol 26 1 37 10888869450418352160768000001 [(2, 23), (3, 13), (5, 6), (7, 3), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c27_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 27, (k + i + 1)).Prime :=
  use_sol 27 11 61 13102819300810714079285093597184000001 [(2, 27), (3, 13), (5, 6), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c28_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 28, (k + i + 1)).Prime :=
  use_sol 28 2 61 132626429906095529318154240000001 [(2, 25), (3, 14), (5, 7), (7, 4), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c29_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 29, (k + i + 1)).Prime :=
  use_sol 29 8 47 341362923889542287855059017400320000001 [(2, 27), (3, 15), (5, 7), (7, 4), (11, 3), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c30_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 30, (k + i + 1)).Prime :=
  use_sol 30 22 71 71759895859162404648138410532134505676800000001 [(2, 30), (3, 14), (5, 8), (7, 5), (11, 2), (13, 3), (17, 2), (19, 1), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c31_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 31, (k + i + 1)).Prime :=
  use_sol 31 6 82 19116323737814368119883304974417920000001 [(2, 30), (3, 15), (5, 7), (7, 5), (11, 3), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c32_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 32, (k + i + 1)).Prime :=
  use_sol 32 6 73 726420302036945988555565589027880960000001 [(2, 31), (3, 15), (5, 7), (7, 5), (11, 3), (13, 2), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c33_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 33, (k + i + 1)).Prime :=
  use_sol 33 38 113 1626083768016345311410958056316023971044083000934400000001 [(2, 32), (3, 15), (5, 8), (7, 6), (11, 3), (13, 3), (17, 2), (19, 1), (23, 2), (29, 1), (31, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c34_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 34, (k + i + 1)).Prime :=
  use_sol 34 4 67 21792609061108379656666967670836428800000001 [(2, 32), (3, 16), (5, 8), (7, 5), (11, 3), (13, 2), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c35_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 35, (k + i + 1)).Prime :=
  use_sol 35 6 137 46461842518283065428013975074223266201600000001 [(2, 34), (3, 16), (5, 8), (7, 5), (11, 3), (13, 3), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c36_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 36, (k + i + 1)).Prime :=
  use_sol 36 1 67 13763753091226345046315979581580902400000001 [(2, 34), (3, 17), (5, 8), (7, 5), (11, 3), (13, 2), (17, 2), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c37_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 37, (k + i + 1)).Prime :=
  use_sol 37 13 53 4884212559834933913118229533786810033519984640000000001 [(2, 37), (3, 17), (5, 10), (7, 7), (11, 3), (13, 2), (17, 2), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c38_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 38, (k + i + 1)).Prime :=
  use_sol 38 4 71 58541921573036662439297608593521315414016000000001 [(2, 36), (3, 18), (5, 9), (7, 6), (11, 3), (13, 3), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c39_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 39, (k + i + 1)).Prime :=
  use_sol 39 77 61 233712385998145182978823706321393409703184842286571004899020677054464000000001 [(2, 39), (3, 20), (5, 9), (7, 6), (11, 3), (13, 3), (17, 2), (19, 2), (23, 2), (29, 2), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c40_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 40, (k + i + 1)).Prime :=
  use_sol 40 1 43 33452526613163807108170062053440751665152000000001 [(2, 38), (3, 18), (5, 9), (7, 5), (11, 3), (13, 3), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c41_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 41, (k + i + 1)).Prime :=
  use_sol 41 2 67 30207631531686917818677566034256998753632256000000001 [(2, 38), (3, 19), (5, 9), (7, 6), (11, 3), (13, 3), (17, 2), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c42_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 42, (k + i + 1)).Prime :=
  use_sol 42 14 101 8155683921054688576575880939769153788328647337390899200000000001 [(2, 42), (3, 21), (5, 11), (7, 7), (11, 4), (13, 3), (17, 3), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c43_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 43, (k + i + 1)).Prime :=
  use_sol 43 18 137 79280004137076368270050118243766081621526155753753359155200000000001 [(2, 40), (3, 20), (5, 11), (7, 7), (11, 4), (13, 3), (17, 2), (19, 3), (23, 2), (29, 2), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c44_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 44, (k + i + 1)).Prime :=
  use_sol 44 11 97 318071672921132854486459356650996997744817246158245068800000000001 [(2, 42), (3, 22), (5, 11), (7, 7), (11, 4), (13, 4), (17, 3), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c45_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 45, (k + i + 1)).Prime :=
  use_sol 45 16 103 24259681265945368690635336182592420976187003660648527901491200000000001 [(2, 41), (3, 22), (5, 11), (7, 7), (11, 4), (13, 3), (17, 3), (19, 3), (23, 2), (29, 2), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c46_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 46, (k + i + 1)).Prime :=
  use_sol 46 5 53 12925989610728185668535358470577526758860497666808217600000000001 [(2, 44), (3, 22), (5, 11), (7, 8), (11, 4), (13, 3), (17, 3), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c47_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 47, (k + i + 1)).Prime :=
  use_sol 47 2 53 304140932017133780436126081660647688443776415689605120000000001 [(2, 45), (3, 22), (5, 10), (7, 8), (11, 4), (13, 3), (17, 2), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c48_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 48, (k + i + 1)).Prime :=
  use_sol 48 13 97 81512529053576438800534729573510534479988332299779053749010432000000000001 [(2, 46), (3, 23), (5, 12), (7, 8), (11, 4), (13, 3), (17, 3), (19, 3), (23, 2), (29, 2), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c49_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 49, (k + i + 1)).Prime :=
  use_sol 49 7 59 141071148373980843621834453861850188439781345016104852914176000000000001 [(2, 49), (3, 24), (5, 12), (7, 8), (11, 5), (13, 4), (17, 3), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c50_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 50, (k + i + 1)).Prime :=
  use_sol 50 20 71 4923573423718507525892570413923319470803578288313732111773416409792512000000000001 [(2, 49), (3, 24), (5, 12), (7, 9), (11, 5), (13, 4), (17, 3), (19, 2), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c51_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 51, (k + i + 1)).Prime :=
  use_sol 51 22 83 3976968476124627195849536486550321789689602015843647823686485805499416576000000000001 [(2, 51), (3, 25), (5, 12), (7, 8), (11, 4), (13, 4), (17, 3), (19, 2), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c52_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 52, (k + i + 1)).Prime :=
  use_sol 52 16 71 118532736585918851989811198287992461297109748108720656305799764002209792000000000001 [(2, 51), (3, 25), (5, 12), (7, 8), (11, 5), (13, 4), (17, 4), (19, 3), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c53_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 53, (k + i + 1)).Prime :=
  use_sol 53 13 71 87416592389966493126814228763752122466700779992383978311564356243947520000000000001 [(2, 54), (3, 26), (5, 13), (7, 9), (11, 5), (13, 4), (17, 3), (19, 3), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c54_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 54, (k + i + 1)).Prime :=
  use_sol 54 39 113 56710422311340965267351141952743783778089442829005784155173404345912769093965593968640000000000001 [(2, 53), (3, 27), (5, 13), (7, 9), (11, 5), (13, 4), (17, 3), (19, 2), (23, 3), (29, 2), (31, 2), (37, 1), (41, 2), (43, 2), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c55_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 55, (k + i + 1)).Prime :=
  use_sol 55 15 113 9160209883359808881772609403696057409040641333841932319312205762090772725760000000000001 [(2, 56), (3, 26), (5, 13), (7, 9), (11, 5), (13, 4), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c56_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 56, (k + i + 1)).Prime :=
  use_sol 56 5 79 4229835115643539990007140101471876893550037741566966692495049495674880000000000001 [(2, 53), (3, 27), (5, 13), (7, 9), (11, 5), (13, 4), (17, 3), (19, 3), (23, 2), (29, 2), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c57_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 57, (k + i + 1)).Prime :=
  use_sol 57 7 67 25175978608310350020522497883960611270409824637806585753730534598256885760000000000001 [(2, 59), (3, 28), (5, 13), (7, 9), (11, 5), (13, 4), (17, 3), (19, 3), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c58_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 58, (k + i + 1)).Prime :=
  use_sol 58 12 179 25007372981572278247239223672090236726680950841388475231722321730507809541324800000000000001 [(2, 57), (3, 27), (5, 14), (7, 10), (11, 5), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c59_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 59, (k + i + 1)).Prime :=
  use_sol 59 14 113 51275557251490200588965629302505198795142255555966954027874775462109793040623206400000000000001 [(2, 59), (3, 29), (5, 14), (7, 9), (11, 5), (13, 4), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c60_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 60, (k + i + 1)).Prime :=
  use_sol 60 4 127 5286955507745173504309724555631728366786063173939383008283412265633946009600000000000001 [(2, 60), (3, 29), (5, 14), (7, 10), (11, 5), (13, 4), (17, 3), (19, 3), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c61_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 61, (k + i + 1)).Prime :=
  use_sol 61 14 107 284579342745770613268759242628903853313039518335616594854705003814709351375458795520000000000000001 [(2, 60), (3, 30), (5, 16), (7, 9), (11, 5), (13, 4), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c62_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 62, (k + i + 1)).Prime :=
  use_sol 62 81 158 6648761305836104000974920441549793371156875645080896737980332557165214686907123151513262849661660687741241786368000000000000001 [(2, 60), (3, 28), (5, 15), (7, 10), (11, 7), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c63_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 63, (k + i + 1)).Prime :=
  use_sol 63 45 163 11073543108194252963451468285653672422301640085394678608562980079594448195795603910524193376034418065408000000000000001 [(2, 63), (3, 32), (5, 15), (7, 11), (11, 5), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c64_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 64, (k + i + 1)).Prime :=
  use_sol 64 50 163 83630957418414700949003447002804793829737710910981190504197900479207702463386486153987805924748959896987238400000000000001 [(2, 63), (3, 33), (5, 14), (7, 10), (11, 6), (13, 5), (17, 4), (19, 4), (23, 2), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1), (47, 1), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c65_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 65, (k + i + 1)).Prime :=
  use_sol 65 38 113 189339817930886217351626101625534887397016140165807619693054022820997296650559113592660626116589199032320000000000000001 [(2, 63), (3, 32), (5, 16), (7, 11), (11, 6), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c66_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 66, (k + i + 1)).Prime :=
  use_sol 66 42 109 942801460231658697308258009840553670034761636870502936733052123976671319390037716942029824035570354088837120000000000000001 [(2, 65), (3, 34), (5, 16), (7, 11), (11, 6), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c67_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 67, (k + i + 1)).Prime :=
  use_sol 67 5 163 510287153140717390512700586543955606173150764872477741531858458033153208226847410618368000000000000001 [(2, 67), (3, 33), (5, 15), (7, 11), (11, 6), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c68_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 68, (k + i + 1)).Prime :=
  use_sol 68 10 173 3120668314100060028510119366934536548922990955546806655106085434763237247915068553308279930880000000000000001 [(2, 66), (3, 32), (5, 16), (7, 11), (11, 7), (13, 6), (17, 4), (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c69_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 69, (k + i + 1)).Prime :=
  use_sol 69 60 163 5978262140149394546171386218414282848124124984996934642011751855631810256392090704363086931267051856125988476170744627200000000000000001 [(2, 71), (3, 34), (5, 17), (7, 11), (11, 7), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 3), (37, 2), (41, 2), (43, 2), (47, 1), (53, 1), (59, 1), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c70_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 70, (k + i + 1)).Prime :=
  use_sol 70 56 137 33363965605106093315353002181565290430381428390621912472044962187797768201517088795803125523352051271081262481431068672000000000000000001 [(2, 67), (3, 35), (5, 18), (7, 11), (11, 7), (13, 5), (17, 4), (19, 4), (23, 3), (29, 3), (31, 3), (37, 2), (41, 2), (43, 1), (47, 1), (53, 1), (59, 2), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c71_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 71, (k + i + 1)).Prime :=
  use_sol 71 15 163 18526856514536142060226971737539830493400686242119094400448449026050009913280222891689702856438736486400000000000000001 [(2, 71), (3, 35), (5, 17), (7, 11), (11, 6), (13, 5), (17, 5), (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c72_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 72, (k + i + 1)).Prime :=
  use_sol 72 1 149 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000001 [(2, 70), (3, 34), (5, 16), (7, 11), (11, 6), (13, 5), (17, 4), (19, 3), (23, 3), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c73_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 73, (k + i + 1)).Prime :=
  use_sol 73 45 167 3916100048854820061443836500272111386040032782754150224085140830403872809413082676219777857594510035485952815706945041203200000000000000001 [(2, 72), (3, 36), (5, 17), (7, 12), (11, 6), (13, 6), (17, 4), (19, 4), (23, 4), (29, 3), (31, 2), (37, 2), (41, 1), (43, 1), (47, 2), (53, 2), (59, 2), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c74_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 74, (k + i + 1)).Prime :=
  use_sol 74 25 131 60166947119686238821716603907831056774864922445910797203372392432220340380873698250882245755059810060955712183336960000000000000001 [(2, 73), (3, 38), (5, 16), (7, 13), (11, 7), (13, 6), (17, 4), (19, 4), (23, 3), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c75_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 75, (k + i + 1)).Prime :=
  use_sol 75 53 131 90206084409476885876045816064053538080818172746353412257090022413627475267083893821668215206985852449355765522019218991863562240000000000000000001 [(2, 78), (3, 38), (5, 19), (7, 12), (11, 8), (13, 5), (17, 4), (19, 4), (23, 3), (29, 3), (31, 3), (37, 2), (41, 2), (43, 1), (47, 1), (53, 1), (59, 2), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c76_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 76, (k + i + 1)).Prime :=
  use_sol 76 1 89 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000001 [(2, 73), (3, 35), (5, 18), (7, 12), (11, 7), (13, 5), (17, 4), (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c77_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 77, (k + i + 1)).Prime :=
  use_sol 77 23 109 3610016827181174329302996234469863406491895346754647832202343545933220422852421895052934745303588603657342731000217600000000000000000001 [(2, 78), (3, 39), (5, 20), (7, 13), (11, 7), (13, 6), (17, 4), (19, 4), (23, 3), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c78_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 78, (k + i + 1)).Prime :=
  use_sol 78 12 97 3101693114348180668518691239488189053826897365864098923557284284029500930882205563710000407871046901817482936320000000000000000001 [(2, 76), (3, 39), (5, 19), (7, 12), (11, 7), (13, 6), (17, 5), (19, 4), (23, 3), (29, 3), (31, 2), (37, 2), (41, 2), (43, 2), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c79_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 79, (k + i + 1)).Prime :=
  use_sol 79 3 127 79227388950214029140356367831567491107302215677998888102860155679457332455816524768834521968079861186560000000000000000001 [(2, 78), (3, 39), (5, 19), (7, 12), (11, 7), (13, 6), (17, 4), (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 2), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c80_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 80, (k + i + 1)).Prime :=
  use_sol 80 61 271 3739593678360560239828986230541369723803593461618416871750099881442544242350242208033452888086625137413649422075179046029786817871208670822400000000000000000001 [(2, 81), (3, 40), (5, 20), (7, 13), (11, 8), (13, 6), (17, 5), (19, 4), (23, 4), (29, 2), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 2), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c81_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 81, (k + i + 1)).Prime :=
  use_sol 81 30 157 6646309307799663230570502324238720864042780877698956404378440650540383293204523849025456375404721778336241272257867730122115645440000000000000000001 [(2, 79), (3, 40), (5, 19), (7, 13), (11, 8), (13, 6), (17, 5), (19, 4), (23, 3), (29, 2), (31, 3), (37, 3), (41, 2), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c82_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 82, (k + i + 1)).Prime :=
  use_sol 82 68 163 23037508369061533921605121868960646937104005103699748934319874607183878480534375213147424474928541884024943656252946073747362707863078490467205120000000000000000000001 [(2, 80), (3, 41), (5, 22), (7, 14), (11, 8), (13, 6), (17, 4), (19, 4), (23, 4), (29, 3), (31, 2), (37, 3), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 2), (73, 2), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c83_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 83, (k + i + 1)).Prime :=
  use_sol 83 26 113 358018882713021662572549614144004216764800805805090713045682881627634799312569977557823355219589976089050991776367302494342170542080000000000000000001 [(2, 81), (3, 43), (5, 19), (7, 14), (11, 7), (13, 6), (17, 5), (19, 4), (23, 3), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c84_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 84, (k + i + 1)).Prime :=
  use_sol 84 154 317 2295268334328177559477434215260488937371843872600555909034837299158262583077320235245729410538611101167225444791156434641365754809486238603843086031562195532524185109869363200000000000000000001 [(2, 82), (3, 41), (5, 20), (7, 13), (11, 7), (13, 8), (17, 5), (19, 4), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 1), (67, 1), (71, 1), (73, 1), (79, 2), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c85_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 85, (k + i + 1)).Prime :=
  use_sol 85 20 181 444488415318771222298318542508907601827205474930967710415227911721745216128481274347342971252993259849225982271911032164137828352000000000000000000001 [(2, 83), (3, 42), (5, 21), (7, 15), (11, 8), (13, 7), (17, 5), (19, 4), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c86_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 86, (k + i + 1)).Prime :=
  use_sol 86 15 139 7208176584706414786017755090297018614929609750294152564079232111565696452739694196180105796485114210720404278814731344174645248000000000000000000001 [(2, 86), (3, 42), (5, 21), (7, 14), (11, 8), (13, 6), (17, 5), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c87_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 87, (k + i + 1)).Prime :=
  use_sol 87 124 214 14825154410274173850226888049999010644582855963448705396313323695110215455612697118356044813883654489175064455455497913125372114123062110267364793085373301457785534703206400000000000000000000001 [(2, 87), (3, 43), (5, 23), (7, 15), (11, 8), (13, 8), (17, 5), (19, 5), (23, 4), (29, 3), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 2), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c88_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 88, (k + i + 1)).Prime :=
  use_sol 88 18 131 17903993369040104834176270892258798201599836530219379375525380284151897305655225730710974882070568506726822565912576375571471726018560000000000000000000001 [(2, 86), (3, 42), (5, 22), (7, 15), (11, 8), (13, 7), (17, 5), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c89_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 89, (k + i + 1)).Prime :=
  use_sol 89 2 101 67600076383920148127583284379747571073793433238453338895870867298576835385779997382842641977375224713875584168384004096000000000000000000001 [(2, 85), (3, 44), (5, 21), (7, 14), (11, 8), (13, 7), (17, 5), (19, 4), (23, 3), (29, 3), (31, 2), (37, 2), (41, 2), (43, 2), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c90_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 90, (k + i + 1)).Prime :=
  use_sol 90 77 229 10356691635772924651249729971127177777118056607031214650793574578168380765140537785462595727958015762255799562973685654838353424264106827247544876254561875246962442240000000000000000000001 [(2, 89), (3, 46), (5, 22), (7, 14), (11, 9), (13, 7), (17, 5), (19, 4), (23, 4), (29, 3), (31, 3), (37, 2), (41, 3), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 2), (83, 2), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c91_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 91, (k + i + 1)).Prime :=
  use_sol 91 205 193 141814864398387777570926276740661649422728748856844847654035730457789254868495367076534251992033981592251417114217216137162390674116902808842687596706049953292222144001351632531475290675319899422720000000000000000000001 [(2, 93), (3, 45), (5, 22), (7, 15), (11, 9), (13, 7), (17, 6), (19, 5), (23, 4), (29, 3), (31, 3), (37, 3), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 1), (67, 1), (71, 2), (73, 2), (79, 1), (83, 1), (89, 1), (97, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (293, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c92_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 92, (k + i + 1)).Prime :=
  use_sol 92 13 197 173661979455776171568930893213064207159970640819909029233397877292015233337570536672526376742921469017700470654421457795354380847389081600000000000000000000001 [(2, 91), (3, 45), (5, 23), (7, 16), (11, 8), (13, 7), (17, 6), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c93_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 93, (k + i + 1)).Prime :=
  use_sol 93 105 101 18324009346849650805979297570843478023276237364176991739768705077269087913134424920549462682627433131303207155056337195231467982475490028257598688540405199678025887808738992985210880000000000000000000001 [(2, 93), (3, 47), (5, 22), (7, 15), (11, 10), (13, 8), (17, 5), (19, 5), (23, 4), (29, 3), (31, 3), (37, 3), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c94_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 94, (k + i + 1)).Prime :=
  use_sol 94 37 137 61549932164062134936770701368913761539470635923388241010466412939389990584716023509884954818121632461139185272856323490677071426115076502554782044587556864000000000000000000000001 [(2, 94), (3, 45), (5, 24), (7, 15), (11, 9), (13, 8), (17, 5), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 3), (43, 3), (47, 2), (53, 2), (59, 2), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c95_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 95, (k + i + 1)).Prime :=
  use_sol 95 5 163 777718462032867939014160323802222504089299735536513512238274699126813333276915963407845533134637652385447482673560197985426543424307200000000000000000000001 [(2, 94), (3, 47), (5, 23), (7, 16), (11, 9), (13, 7), (17, 5), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c96_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 96, (k + i + 1)).Prime :=
  use_sol 96 93 193 44044154230814458914442536273907101115376970896751166020123453451379431475123097600141060314585514982102755603473239045669304269775670120253860618682448021197863719197892660214890496000000000000000000000001 [(2, 95), (3, 48), (5, 24), (7, 16), (11, 10), (13, 8), (17, 6), (19, 5), (23, 4), (29, 3), (31, 3), (37, 3), (41, 2), (43, 2), (47, 3), (53, 2), (59, 2), (61, 2), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1), (179, 1), (181, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c97_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 97, (k + i + 1)).Prime :=
  use_sol 97 6 109 137540287728974727882593267424746852070696747529367951152851118815276064803355865044640890380393803462018772758301794573920669631132152627200000000000000000000001 [(2, 94), (3, 47), (5, 23), (7, 16), (11, 9), (13, 7), (17, 6), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c98_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 98, (k + i + 1)).Prime :=
  use_sol 98 23 131 31310124107642671043415200004668517988177653211712251668873645477822430035405078928276837564262795737666909487367365093787143370871097404033250419795820544000000000000000000000001 [(2, 97), (3, 49), (5, 24), (7, 16), (11, 10), (13, 8), (17, 6), (19, 5), (23, 4), (29, 4), (31, 3), (37, 3), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c99_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 99, (k + i + 1)).Prime :=
  use_sol 99 6 107 1501939942000404028477918480278235624612008483020698026589134217462814627652646046287478522953900333805244998520655596747213712371963106689024000000000000000000000001 [(2, 97), (3, 48), (5, 24), (7, 17), (11, 9), (13, 8), (17, 6), (19, 5), (23, 4), (29, 3), (31, 3), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c100_sol : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range 100, (k + i + 1)).Prime :=
  use_sol 100 54 191 133846825772622793043699213904110392438430962408124747559584605252657270433910412881402760404081290153339457122075507858647474281012185816422054190272197661387785370810145832960000000000000000000000001 [(2, 100), (3, 48), (5, 25), (7, 17), (11, 11), (13, 7), (17, 6), (19, 6), (23, 4), (29, 4), (31, 3), (37, 3), (41, 2), (43, 2), (47, 2), (53, 1), (59, 2), (61, 2), (67, 2), (71, 2), (73, 2), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1)] (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_OeisA78729_conjecture_R2.H1 := by
  intro n h1 h2 h4
  interval_cases n
  · exact c1_sol
  · exact c2_sol
  · exact c3_sol
  · exact absurd rfl h4
  · exact c5_sol
  · exact c6_sol
  · exact c7_sol
  · exact c8_sol
  · exact c9_sol
  · exact c10_sol
  · exact c11_sol
  · exact c12_sol
  · exact c13_sol
  · exact c14_sol
  · exact c15_sol
  · exact c16_sol
  · exact c17_sol
  · exact c18_sol
  · exact c19_sol
  · exact c20_sol
  · exact c21_sol
  · exact c22_sol
  · exact c23_sol
  · exact c24_sol
  · exact c25_sol
  · exact c26_sol
  · exact c27_sol
  · exact c28_sol
  · exact c29_sol
  · exact c30_sol
  · exact c31_sol
  · exact c32_sol
  · exact c33_sol
  · exact c34_sol
  · exact c35_sol
  · exact c36_sol
  · exact c37_sol
  · exact c38_sol
  · exact c39_sol
  · exact c40_sol
  · exact c41_sol
  · exact c42_sol
  · exact c43_sol
  · exact c44_sol
  · exact c45_sol
  · exact c46_sol
  · exact c47_sol
  · exact c48_sol
  · exact c49_sol
  · exact c50_sol
  · exact c51_sol
  · exact c52_sol
  · exact c53_sol
  · exact c54_sol
  · exact c55_sol
  · exact c56_sol
  · exact c57_sol
  · exact c58_sol
  · exact c59_sol
  · exact c60_sol
  · exact c61_sol
  · exact c62_sol
  · exact c63_sol
  · exact c64_sol
  · exact c65_sol
  · exact c66_sol
  · exact c67_sol
  · exact c68_sol
  · exact c69_sol
  · exact c70_sol
  · exact c71_sol
  · exact c72_sol
  · exact c73_sol
  · exact c74_sol
  · exact c75_sol
  · exact c76_sol
  · exact c77_sol
  · exact c78_sol
  · exact c79_sol
  · exact c80_sol
  · exact c81_sol
  · exact c82_sol
  · exact c83_sol
  · exact c84_sol
  · exact c85_sol
  · exact c86_sol
  · exact c87_sol
  · exact c88_sol
  · exact c89_sol
  · exact c90_sol
  · exact c91_sol
  · exact c92_sol
  · exact c93_sol
  · exact c94_sol
  · exact c95_sol
  · exact c96_sol
  · exact c97_sol
  · exact c98_sol
  · exact c99_sol
  · exact c100_sol
