import OMAStatements.S_mo_460068

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hHardy ψ φ hψ_diff hψ_supp hφ_diff hφ_supp
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    intro y
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ψ (x + y)) :=
      hψ_diff.comp (contDiff_id.add contDiff_const)
    have h2 : HasCompactSupport (fun x => ψ (x + y)) :=
      hψ_supp.comp_homeomorph (Homeomorph.addRight y)
    have h3 := hHardy (fun x => ψ (x + y)) h1 h2
    have hlhs : ∫ x, ψ (x + y) ^ 2 / ‖x‖ ^ 2 = ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
      have hsub := integral_add_right_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin 3) => ψ x ^ 2 / ‖x - y‖ ^ 2) y
      simpa only [add_sub_cancel_right] using hsub
    have hrhs : ∫ x, ‖fderiv ℝ (fun z => ψ (z + y)) x‖ ^ 2 = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
      have hfd : ∀ x, fderiv ℝ (fun z => ψ (z + y)) x = fderiv ℝ ψ (x + y) := fun x =>
        fderiv_comp_add_right y
      simp_rw [hfd]
      exact integral_add_right_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ ψ x‖ ^ 2) y
    rwa [hlhs, hrhs] at h3
  have hlhs_eq : (∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) =
      ∫ y, φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
    congr 1; ext y
    have : (fun x => ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) =
        fun x => φ y ^ 2 * (ψ x ^ 2 / ‖x - y‖ ^ 2) := by
      ext x; ring
    rw [this, integral_const_mul]
  have hrhs_eq : (K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) =
      ∫ y, φ y ^ 2 * (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2) := by
    rw [← integral_const_mul]
    congr 1; ext y
    have : (fun x => ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) =
        fun x => φ y ^ 2 * ‖fderiv ℝ ψ x‖ ^ 2 := by
      ext x; ring
    rw [this, integral_const_mul]
    ring
  rw [hlhs_eq, hrhs_eq]
  have hφ2_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) volume := by
    have hcont : Continuous (fun y => φ y ^ 2) := hφ_diff.continuous.pow 2
    have hsupp : HasCompactSupport (fun y => φ y ^ 2) :=
      hφ_supp.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hrhs_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      φ y ^ 2 * (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)) volume :=
    hφ2_int.mul_const _
  have hlhs_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) volume := by
    have hm_inner : StronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 3) => ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) := by
      have hprod : Measurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            ψ p.2 ^ 2 / ‖p.2 - p.1‖ ^ 2) :=
        ((hψ_diff.continuous.comp continuous_snd).pow 2).measurable.div
          (((continuous_snd.sub continuous_fst).norm).pow 2).measurable
      exact hprod.stronglyMeasurable.integral_prod_right'
    exact ((hφ_diff.continuous.pow 2).stronglyMeasurable.mul hm_inner).aestronglyMeasurable
  have hlhs_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) volume := by
    refine hrhs_int.mono' hlhs_meas (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 :=
      integral_nonneg fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    exact mul_le_mul_of_nonneg_left (hpoint y) (sq_nonneg _)
  exact integral_mono hlhs_int hrhs_int fun y =>
    mul_le_mul_of_nonneg_left (hpoint y) (sq_nonneg _)
