import OMAReductions.R_Green69_green_69_R3

open MvPolynomial

noncomputable def ex_sol (m : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (![0, 1, 0, 2, 1, 0, 3, 2, 1, 0] m) + Finsupp.single 1 (![0, 0, 1, 0, 1, 2, 0, 1, 2, 3] m)

theorem ex_inj_sol : Function.Injective ex_sol := by
  intro a b h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [ex_sol] at h0 h1
  have key : ∀ a b : Fin 10, (![0, 1, 0, 2, 1, 0, 3, 2, 1, 0] a : ℕ) = ![0, 1, 0, 2, 1, 0, 3, 2, 1, 0] b →
      (![0, 0, 1, 0, 1, 2, 0, 1, 2, 3] a : ℕ) = ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3] b → a = b := by decide
  exact key a b h0 h1

theorem OMA.solution : OMA.R_Green69_green_69_R3.H1 := by
  intro S hS
  classical
  let F : (Fin 10 → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
    ∑ m, (monomial (ex_sol m)).comp (LinearMap.proj m)
  have hF : ∀ c, F c = ∑ m, monomial (ex_sol m) (c m) := by
    intro c
    simp [F]
  let E : (Fin 10 → ℝ) →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun a => (aeval ![a.1.1, a.1.2]).toLinearMap.comp F
  have hker : LinearMap.ker E ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe]
    omega
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨F c, ?_, ?_, ?_⟩
  · intro h
    apply hc0
    funext k
    have := congrArg (coeff (ex_sol k)) h
    rw [hF, coeff_sum] at this
    simp only [coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single k] at this
    · simpa using this
    · intro b _ hb
      exact if_neg (fun e => hb (ex_inj_sol e))
    · simp
  · rw [hF]
    refine totalDegree_finsetSum_le fun m _ => ?_
    refine le_trans (totalDegree_monomial_le _ _) ?_
    have : ∀ m : Fin 10, (![0, 1, 0, 2, 1, 0, 3, 2, 1, 0] m : ℕ) + ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3] m ≤ 3 := by
      decide
    have e : (ex_sol m).sum (fun _ e => e) =
        (![0, 1, 0, 2, 1, 0, 3, 2, 1, 0] m : ℕ) + ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3] m := by
      unfold ex_sol
      rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
    exact e ▸ this m
  · intro a ha
    have := congrFun (LinearMap.mem_ker.1 hc) ⟨a, ha⟩
    simpa [E, aeval_eq_eval] using this
