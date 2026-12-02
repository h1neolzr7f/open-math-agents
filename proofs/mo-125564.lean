import OMAStatements.S_mo_125564

namespace OMA.S_mo_125564_Proof

private lemma two_cos_sub_eq (a b : ℂ) :
    2 * Complex.cos (a - b) =
      (Complex.exp (Complex.I * a) ^ 2 + Complex.exp (Complex.I * b) ^ 2) /
        (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) := by
  have hne : Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [eq_div_iff hne, Complex.cos]
  have h1 : Complex.exp ((a - b) * Complex.I) *
      (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) =
      Complex.exp (Complex.I * a) ^ 2 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (-(a - b) * Complex.I) *
      (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) =
      Complex.exp (Complex.I * b) ^ 2 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination h1 + h2

private lemma two_sin_sub_eq (a b : ℂ) :
    2 * Complex.sin (a - b) =
      (Complex.exp (Complex.I * a) ^ 2 - Complex.exp (Complex.I * b) ^ 2) /
        (Complex.I * Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) := by
  have hne : Complex.I * Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  rw [eq_div_iff hne, Complex.sin]
  have h1 : Complex.exp ((a - b) * Complex.I) *
      (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) =
      Complex.exp (Complex.I * a) ^ 2 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (-(a - b) * Complex.I) *
      (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b)) =
      Complex.exp (Complex.I * b) ^ 2 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination h1 - h2 +
    (Complex.exp (-(a - b) * Complex.I) - Complex.exp ((a - b) * Complex.I)) *
      Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) * hI

private lemma exp_sq_add_ne_zero {x y : ℝ} (h : Real.cos (x - y) ≠ 0) :
    Complex.exp (Complex.I * x) ^ 2 + Complex.exp (Complex.I * y) ^ 2 ≠ 0 := by
  intro h0
  have h1 := two_cos_sub_eq (x : ℂ) (y : ℂ)
  rw [h0, zero_div] at h1
  have h2 : (2 * Real.cos (x - y) : ℝ) = 0 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_cos, Complex.ofReal_sub] using h1
  exact h (by linarith)

private lemma prod_lt_fin2 (f : Fin 2 × Fin 2 → ℝ) :
    (∏ p with p.1 < p.2, f p) = f (0, 1) := by
  have hlt : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by decide
  rw [hlt, Finset.prod_singleton]

private lemma prod_lt_fin3 (f : Fin 3 × Fin 3 → ℝ) :
    (∏ p with p.1 < p.2, f p) = f (0, 1) * (f (0, 2) * f (1, 2)) := by
  have hlt : Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hlt, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]

private lemma cauchyTrig_two : OMA.S_mo_125564.CauchyTrig 2 := by
  intro μ ν h
  rw [Matrix.det_fin_two, prod_lt_fin2, prod_lt_fin2, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Matrix.of_apply]
  apply Complex.ofReal_injective
  push_cast
  simp only [two_cos_sub_eq, two_sin_sub_eq]
  have h00 := exp_sq_add_ne_zero (h 0 0)
  have h01 := exp_sq_add_ne_zero (h 0 1)
  have h10 := exp_sq_add_ne_zero (h 1 0)
  have h11 := exp_sq_add_ne_zero (h 1 1)
  have hu0 : Complex.exp (Complex.I * μ 0) ≠ 0 := Complex.exp_ne_zero _
  have hu1 : Complex.exp (Complex.I * μ 1) ≠ 0 := Complex.exp_ne_zero _
  have hv0 : Complex.exp (Complex.I * ν 0) ≠ 0 := Complex.exp_ne_zero _
  have hv1 : Complex.exp (Complex.I * ν 1) ≠ 0 := Complex.exp_ne_zero _
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  generalize Complex.exp (Complex.I * μ 0) = u0 at *
  generalize Complex.exp (Complex.I * μ 1) = u1 at *
  generalize Complex.exp (Complex.I * ν 0) = v0 at *
  generalize Complex.exp (Complex.I * ν 1) = v1 at *
  field_simp
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

private lemma cauchyTrig_three : OMA.S_mo_125564.CauchyTrig 3 := by
  intro μ ν h
  rw [Matrix.det_fin_three, prod_lt_fin3, prod_lt_fin3, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, Matrix.of_apply]
  apply Complex.ofReal_injective
  push_cast
  simp only [two_cos_sub_eq, two_sin_sub_eq]
  have h00 := exp_sq_add_ne_zero (h 0 0)
  have h01 := exp_sq_add_ne_zero (h 0 1)
  have h02 := exp_sq_add_ne_zero (h 0 2)
  have h10 := exp_sq_add_ne_zero (h 1 0)
  have h11 := exp_sq_add_ne_zero (h 1 1)
  have h12 := exp_sq_add_ne_zero (h 1 2)
  have h20 := exp_sq_add_ne_zero (h 2 0)
  have h21 := exp_sq_add_ne_zero (h 2 1)
  have h22 := exp_sq_add_ne_zero (h 2 2)
  have hu0 : Complex.exp (Complex.I * μ 0) ≠ 0 := Complex.exp_ne_zero _
  have hu1 : Complex.exp (Complex.I * μ 1) ≠ 0 := Complex.exp_ne_zero _
  have hu2 : Complex.exp (Complex.I * μ 2) ≠ 0 := Complex.exp_ne_zero _
  have hv0 : Complex.exp (Complex.I * ν 0) ≠ 0 := Complex.exp_ne_zero _
  have hv1 : Complex.exp (Complex.I * ν 1) ≠ 0 := Complex.exp_ne_zero _
  have hv2 : Complex.exp (Complex.I * ν 2) ≠ 0 := Complex.exp_ne_zero _
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  generalize Complex.exp (Complex.I * μ 0) = u0 at *
  generalize Complex.exp (Complex.I * μ 1) = u1 at *
  generalize Complex.exp (Complex.I * μ 2) = u2 at *
  generalize Complex.exp (Complex.I * ν 0) = v0 at *
  generalize Complex.exp (Complex.I * ν 1) = v1 at *
  generalize Complex.exp (Complex.I * ν 2) = v2 at *
  field_simp
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [hI6]
  ring

end OMA.S_mo_125564_Proof

theorem OMA.solution : type_of% @OMA.S_mo_125564.main :=
  ⟨OMA.S_mo_125564_Proof.cauchyTrig_two, OMA.S_mo_125564_Proof.cauchyTrig_three⟩
