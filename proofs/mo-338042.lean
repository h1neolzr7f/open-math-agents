import OMAStatements.S_mo_338042

open Filter MeasureTheory Set
open scoped Topology

namespace Sub1Mo338042

private lemma periodic_deriv {u : ℝ → ℂ} {T : ℝ} (hu : Function.Periodic u T) :
    Function.Periodic (deriv u) T := by
  intro x
  have h1 : (fun y => u (y + T)) = u := funext hu
  have h2 := congrArg (fun f : ℝ → ℂ => deriv f x) h1
  simpa [deriv_comp_add_const] using h2

private lemma norm_coeff_deriv_eq {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (hdiff : ContDiff ℝ 1 u) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * ‖OMA.S_mo_338042.coeff u n‖ = ‖OMA.S_mo_338042.coeff (deriv u) n‖ := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  have hderiv : ∀ x, x ∈ Set.uIcc 0 (2 * Real.pi) → HasDerivAt u (deriv u x) x :=
    fun x _ => (hdiff.differentiable one_ne_zero x).hasDerivAt
  have hint : IntervalIntegrable (deriv u) volume 0 (2 * Real.pi) :=
    (hdiff.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi)
  have hfc := fourierCoeffOn_of_hasDerivAt hab hnz hderiv hint
  have hbd : u (2 * Real.pi) - u 0 = 0 := by
    have h0 : u (0 + 2 * Real.pi) = u 0 := hper 0
    rw [zero_add] at h0
    rw [h0, sub_self]
  simp only [hbd, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hfc
  unfold OMA.S_mo_338042.coeff
  rw [hfc]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hab)
  have hsimp : 1 / (-2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ)) *
      -(2 * (Real.pi : ℂ) * fourierCoeffOn hab (deriv u) (n : ℤ)) =
      (Complex.I * (n : ℂ))⁻¹ * fourierCoeffOn hab (deriv u) (n : ℤ) := by
    push_cast
    field_simp [hpi, Complex.I_ne_zero, Nat.cast_ne_zero.mpr hn]
  rw [hsimp, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn_pos]

private lemma norm_coeff_iteratedDeriv :
    ∀ (k : ℕ) (u : ℝ → ℂ), Function.Periodic u (2 * Real.pi) → ContDiff ℝ k u →
      ∀ n : ℕ, n ≠ 0 →
        (n : ℝ) ^ k * ‖OMA.S_mo_338042.coeff u n‖ =
          ‖OMA.S_mo_338042.coeff (iteratedDeriv k u) n‖ := by
  intro k
  induction k with
  | zero =>
    intro u _ _ n _
    simp
  | succ k ih =>
    intro u hper hcd n hn
    have hcd1 : ContDiff ℝ 1 u := hcd.of_le (by norm_cast; omega)
    have hcd_deriv : ContDiff ℝ k (deriv u) := by
      have h1 : ContDiff ℝ ((k : ℕ) + 1 : ℕ) u := hcd
      exact contDiff_succ_iff_deriv.mp h1 |>.2.2
    have hper_deriv : Function.Periodic (deriv u) (2 * Real.pi) := periodic_deriv hper
    calc (n : ℝ) ^ (k + 1) * ‖OMA.S_mo_338042.coeff u n‖
        = (n : ℝ) ^ k * ((n : ℝ) * ‖OMA.S_mo_338042.coeff u n‖) := by ring
      _ = (n : ℝ) ^ k * ‖OMA.S_mo_338042.coeff (deriv u) n‖ := by
          rw [norm_coeff_deriv_eq hper hcd1 hn]
      _ = ‖OMA.S_mo_338042.coeff (iteratedDeriv k (deriv u)) n‖ :=
          ih (deriv u) hper_deriv hcd_deriv n hn
      _ = ‖OMA.S_mo_338042.coeff (iteratedDeriv (k + 1) u) n‖ := by
          rw [iteratedDeriv_succ']

private lemma tendsto_norm_coeff_continuous {u : ℝ → ℂ} (hu : Continuous u) :
    Tendsto (fun n : ℕ => ‖OMA.S_mo_338042.coeff u n‖) atTop (𝓝 0) := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : MemLp u 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hu.continuousOn
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine MemLp.of_bound hu.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  have hsum_int : Summable (fun i : ℤ => ‖OMA.S_mo_338042.coeff u i‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hab hmem).summable
  have hsum_nat : Summable (fun n : ℕ => ‖OMA.S_mo_338042.coeff u n‖ ^ 2) :=
    hsum_int.comp_injective Int.ofNat_injective
  have hsq : Tendsto (fun n : ℕ => ‖OMA.S_mo_338042.coeff u n‖ ^ 2) atTop (𝓝 0) :=
    hsum_nat.tendsto_atTop_zero
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (‖OMA.S_mo_338042.coeff u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end Sub1Mo338042

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hg_per hf_cd hg_cd
  let h : ℝ → ℂ := fun x => (f (g x) : ℂ)
  have hper : Function.Periodic h (2 * Real.pi) := fun x => by
    simp only [h, hg_per x]
  have hcd : ContDiff ℝ k h := Complex.ofRealCLM.contDiff.comp (hf_cd.comp hg_cd)
  have hcont : Continuous (iteratedDeriv k h) := hcd.continuous_iteratedDeriv k le_rfl
  have htend := Sub1Mo338042.tendsto_norm_coeff_continuous hcont
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  exact (Sub1Mo338042.norm_coeff_iteratedDeriv k h hper hcd n hn).symm
