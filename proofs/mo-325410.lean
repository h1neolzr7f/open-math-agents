import OMAStatements.S_mo_325410

open Matrix Finset

namespace Sub1Mo325410

private lemma selected_eq_rows_conjTranspose_mul {m n : ℕ} (e : Fin n ↪ Fin m)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * OMA.S_mo_325410.selected e * A =
      (OMA.S_mo_325410.rows e A)ᴴ * OMA.S_mo_325410.rows e A := by
  classical
  ext i j
  have hsel : ∀ r : Fin m, (Aᴴ * OMA.S_mo_325410.selected e) i r =
      if r ∈ Finset.univ.image e then star (A r i) else 0 := by
    intro r
    unfold OMA.S_mo_325410.selected
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    by_cases hr : r ∈ Set.range e
    · have hmem : r ∈ Finset.univ.image e := by
        rcases hr with ⟨k, rfl⟩
        exact Finset.mem_image_of_mem e (Finset.mem_univ k)
      simp [hr, hmem]
    · have hmem : r ∉ Finset.univ.image e := by
        intro h
        rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
        exact hr ⟨k, rfl⟩
      simp [hr, hmem]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [hsel, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
  rfl

private lemma eval_charpoly_eq {m n : ℕ} (e : Fin n ↪ Fin m)
    (A : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ) (t : ℂ) (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Aᴴ * OMA.S_mo_325410.selected e * A + diagonal (fun i => (d i : ℂ))).charpoly.eval t =
      (∏ i, (t - (d i : ℂ))) *
        (1 - OMA.S_mo_325410.rows e A * diagonal (fun i => (t - (d i : ℂ))⁻¹) *
          (OMA.S_mo_325410.rows e A)ᴴ).det := by
  set U := OMA.S_mo_325410.rows e A
  set D : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => t - (d i : ℂ))
  set Dinv : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (t - (d i : ℂ))⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have hfun : (fun i => (t - (d i : ℂ)) * (t - (d i : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
      ext i
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
    rw [hfun, diagonal_one]
  have hmat : Matrix.scalar (Fin m) t - (Aᴴ * OMA.S_mo_325410.selected e * A +
      diagonal (fun i => (d i : ℂ))) = D * (1 - (Dinv * Uᴴ) * U) := by
    rw [selected_eq_rows_conjTranspose_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc D (Dinv * Uᴴ) U,
      ← Matrix.mul_assoc D Dinv Uᴴ, hDDinv, Matrix.one_mul]
    have hD : Matrix.scalar (Fin m) t - diagonal (fun i => (d i : ℂ)) = D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij, Matrix.scalar_apply]
    rw [← hD]
    abel
  rw [Matrix.eval_charpoly, hmat, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_sub_mul_comm (Dinv * Uᴴ) U, Matrix.mul_assoc]

end Sub1Mo325410

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  refine ⟨fun t ht => Sub1Mo325410.eval_charpoly_eq e A d t ht, ?_⟩
  intro p hp
  set C := Aᴴ * OMA.S_mo_325410.selected e * A + diagonal (fun i => (d i : ℂ))
  by_contra hne
  have hq : p - C.charpoly ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℂ := (p - C.charpoly).roots.toFinset ∪ Finset.univ.image (fun i => (d i : ℂ))
  obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset S
  have htd : ∀ i, t ≠ (d i : ℂ) := by
    intro i hi
    apply htS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
  have heval : (p - C.charpoly).eval t = 0 := by
    rw [Polynomial.eval_sub, hp t htd, Sub1Mo325410.eval_charpoly_eq e A d t htd, sub_self]
  have hmem : t ∈ (p - C.charpoly).roots :=
    (Polynomial.mem_roots hq).mpr heval
  apply htS
  exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hmem)
