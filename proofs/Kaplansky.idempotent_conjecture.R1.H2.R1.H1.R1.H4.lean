import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H4 := by
  intro G _ hG K _ _ a ha
  have embed : ∀ (k : Type) [Field k] [CharZero k] [Countable k], Nonempty (k →+* ℂ) := by
    intro k _ _ _
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ k
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
    have htinf : Infinite t := by
      by_contra h
      rw [not_infinite_iff_finite] at h
      have halg := ht.isAlgebraic_field
      have hc : Countable (IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℂ))) := by
        rw [← Cardinal.mk_le_aleph0_iff]
        refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
        exact max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
      have : Countable ℂ := by
        rw [← Cardinal.mk_le_aleph0_iff]
        refine (Algebra.IsAlgebraic.cardinalMk_le_max
          (IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℂ))) ℂ).trans ?_
        exact max_le Cardinal.mk_le_aleph0 le_rfl
      exact absurd (Cardinal.mk_le_aleph0 (α := ℂ))
        (by rw [Cardinal.mk_complex]; exact not_le.mpr Cardinal.aleph0_lt_continuum)
    have hemb : Nonempty (s ↪ t) := by
      rw [← Cardinal.lift_mk_le']
      refine (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0).trans ?_
      exact Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk t)
    obtain ⟨e⟩ := hemb
    have hx : AlgebraicIndependent ℚ (fun i : s => ((e i : t) : ℂ)) :=
      ht.1.comp e e.injective
    have key : ∀ (F L M : Type) [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]
        (ι : Type) (x : ι → L) (y : ι → M), AlgebraicIndependent F x → AlgebraicIndependent F y →
        Nonempty (IntermediateField.adjoin F (Set.range x) →+*
          IntermediateField.adjoin F (Set.range y)) := by
      intro F L M _ _ _ _ _ ι x y h1 h2
      exact ⟨h2.aevalEquivField.toRingEquiv.toRingHom.comp
        h1.aevalEquivField.toRingEquiv.symm.toRingHom⟩
    obtain ⟨g⟩ := key ℚ k ℂ s _ _ hs.1 hx
    have f : IntermediateField.adjoin ℚ (Set.range ((↑) : s → k)) →+* ℂ :=
      (IntermediateField.adjoin ℚ (Set.range (fun i : s => ((e i : t) : ℂ)))).val.toRingHom.comp g
    have halg := hs.isAlgebraic_field
    let _ : Algebra (IntermediateField.adjoin ℚ (Set.range ((↑) : s → k))) ℂ :=
      f.toAlgebra
    exact ⟨(IsAlgClosed.lift (R := IntermediateField.adjoin ℚ (Set.range ((↑) : s → k)))
      (S := k) (M := ℂ)).toRingHom⟩
  classical
  let T : Set K := (a.coeff.support.image a.coeff : Finset K)
  let k := IntermediateField.adjoin ℚ T
  have hk : Countable k := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
    have : Countable T := (Finset.finite_toSet _).countable.to_subtype
    exact max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
  obtain ⟨φ⟩ := embed k
  have hmem : ∀ g, a.coeff g ∈ k := by
    intro g
    by_cases h : g ∈ a.coeff.support
    · apply IntermediateField.subset_adjoin
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h)
    · rw [Finsupp.notMem_support_iff.mp h]
      exact zero_mem k
  let b : MonoidAlgebra k G := ∑ g ∈ a.coeff.support, MonoidAlgebra.single g ⟨a.coeff g, hmem g⟩
  let ι : MonoidAlgebra k G →+* MonoidAlgebra K G := MonoidAlgebra.mapRingHom G (algebraMap k K)
  let ψ : MonoidAlgebra k G →+* MonoidAlgebra ℂ G := MonoidAlgebra.mapRingHom G φ
  have hι : Function.Injective ι := by
    simp only [ι, MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_injective _ (algebraMap k K).injective
  have hψ : Function.Injective ψ := by
    simp only [ψ, MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_injective _ φ.injective
  have hb : ι b = a := by
    simp only [b, ι, map_sum, MonoidAlgebra.mapRingHom_single]
    exact MonoidAlgebra.sum_coeff_single a
  have hbi : IsIdempotentElem b := by
    apply hι
    rw [map_mul, hb]
    exact ha
  rcases hG (ψ b) (hbi.map ψ) with h | h
  · left
    have : b = 0 := hψ (by rw [h, map_zero])
    rw [← hb, this, map_zero]
  · right
    have : b = 1 := hψ (by rw [h, map_one])
    rw [← hb, this, map_one]
