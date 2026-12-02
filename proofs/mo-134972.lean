import OMAStatements.S_mo_134972

open Matrix Finset

namespace Sub1Mo134972

private lemma weights_isSymm {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) :
    (OMA.S_mo_134972.weights A).IsSymm := by
  ext x y
  cases x <;> cases y <;> simp only [transpose_apply, OMA.S_mo_134972.weights]
  rename_i i j
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, neg_inj]
    exact hA.apply i j

private lemma laplacian_weights_submatrix {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    (OMA.S_mo_134972.laplacian (OMA.S_mo_134972.weights A)).submatrix Option.some Option.some = A := by
  ext i j
  simp only [submatrix_apply, OMA.S_mo_134972.laplacian]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Fintype.sum_option, OMA.S_mo_134972.weights]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : V, A i k + (if i = k then (0 : ℝ) else -A i k) =
        if i = k then A i k else 0 := by
      intro k
      by_cases hik : i = k <;> simp [hik]
    simp_rw [hterm]
    simp
  · simp [hij, OMA.S_mo_134972.weights]

private lemma inv_entry_eq {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (_hdet : A.det ≠ 0) (i j : V) :
    A⁻¹ i j = A.det⁻¹ * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => σ i = j),
      Equiv.Perm.sign σ • ∏ k ∈ univ.erase i, A (σ k) k := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  congr 1
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ i = j
  · simp only [hσ, ↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase univ (fun k => A.updateRow j (Pi.single i 1) (σ k) k) (mem_univ i)]
    have hi : A.updateRow j (Pi.single i (1 : ℝ)) (σ i) i = 1 := by
      rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hσk : σ k ≠ j := by
      intro h
      exact hki (σ.injective (h.trans hσ.symm))
    rw [Matrix.updateRow_ne hσk]
  · simp only [hσ, ↓reduceIte]
    have hprod : ∏ k : V, A.updateRow j (Pi.single i (1 : ℝ)) (σ k) k = 0 := by
      refine Finset.prod_eq_zero (mem_univ (σ.symm j)) ?_
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm j ≠ i := by
        intro h
        apply hσ
        simpa [h] using (Equiv.apply_symm_apply σ j)
      simp [hne]
    rw [hprod, smul_zero]

end Sub1Mo134972

theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro V _ _ A hsymm _ _
  refine ⟨Sub1Mo134972.weights_isSymm A hsymm, Sub1Mo134972.laplacian_weights_submatrix A, ?_⟩
  intro hdet i j
  exact Sub1Mo134972.inv_entry_eq A hdet i j
