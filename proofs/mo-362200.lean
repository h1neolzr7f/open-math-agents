import OMAStatements.S_mo_362200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  have h1 := h ℝ (fun _ => 1) 1 (MeasureTheory.Measure.dirac 0) (fun _ => -1)
    continuous_const
    ⟨1, one_pos, fun _ => le_rfl⟩
    one_pos
    le_rfl
    (MeasureTheory.integrable_dirac (by norm_num))
    (MeasureTheory.integrable_dirac (by norm_num))
    (differentiable_const (-1 : ℝ))
    ⟨0, le_rfl, fun x y => by simp⟩
  dsimp only [OMA.S_mo_362200.lipSeminorm, OMA.S_mo_362200.derivSeminorm] at h1
  have hset1 :
      {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |(-1 : ℝ) - -1| / OMA.S_mo_362200.weightedDistance (fun _ => 1) 1 x y} = {0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_self, abs_zero, zero_div]
    exact ⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨0, 1, zero_ne_one, hs⟩⟩
  have hset2 :
      {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ (fun _ : ℝ => (-1 : ℝ)) x‖ / (1 : ℝ) ^ (1 : ℝ)} = {0} := by
    ext s
    simp
  rw [hset1, hset2, csSup_singleton] at h1
  simp only [MeasureTheory.integral_dirac] at h1
  norm_num at h1
