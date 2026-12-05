import OMAReductions.R_oeis_a212294_R1

open OMA.S_oeis_a212294

theorem tw_sol : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} : Finset ℕ), isTwinPrime p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inr (by norm_num)⟩

theorem mk_sol (s : Finset ℕ) {n : ℕ} (hs : s ⊆ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} : Finset ℕ)) (h : ∑ p ∈ s, p = n) : isSum n :=
  ⟨s, fun p hp => tw_sol p (hs hp), h⟩

theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact mk_sol {3, 7} (by decide)
      (by decide)
  · exact mk_sol {11} (by decide)
      (by decide)
  · exact mk_sol {5, 7} (by decide)
      (by decide)
  · exact mk_sol {13} (by decide)
      (by decide)
  · exact mk_sol {3, 11} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7} (by decide)
      (by decide)
  · exact mk_sol {5, 11} (by decide)
      (by decide)
  · exact mk_sol {17} (by decide)
      (by decide)
  · exact mk_sol {7, 11} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 11} (by decide)
      (by decide)
  · exact mk_sol {7, 13} (by decide)
      (by decide)
  · exact mk_sol {3, 7, 11} (by decide)
      (by decide)
  · exact mk_sol {5, 17} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11} (by decide)
      (by decide)
  · exact mk_sol {11, 13} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 13} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11} (by decide)
      (by decide)
  · exact mk_sol {3, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 13} (by decide)
      (by decide)
  · exact mk_sol {5, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {13, 17} (by decide)
      (by decide)
  · exact mk_sol {7, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {5, 11, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 7, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {7, 11, 17} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {7, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 7, 11, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11, 13} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11, 17} (by decide)
      (by decide)
  · exact mk_sol {11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {5, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 13, 19} (by decide)
      (by decide)
  · exact mk_sol {7, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {7, 11, 13, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 7, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {5, 11, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {7, 11, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11, 13, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11, 13, 17} (by decide)
      (by decide)
  · exact mk_sol {3, 7, 11, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11, 13, 19} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 11, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {11, 13, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {5, 7, 13, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 11, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 11, 13, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {3, 5, 7, 13, 17, 19} (by decide)
      (by decide)
  · exact mk_sol {5, 11, 13, 17, 19} (by decide)
      (by decide)
