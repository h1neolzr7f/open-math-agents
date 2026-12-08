import OMAStatements.S_mo_413026

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

private lemma deriv_entropyDensity {t : ℝ} (ht : t ≠ 0) :
    deriv OMA.S_mo_413026.entropyDensity t = Real.log t + 1 := by
  have h : HasDerivAt OMA.S_mo_413026.entropyDensity (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht)
  rw [h.deriv, one_mul, mul_inv_cancel₀ ht]

private lemma entropyBregman_eq_mul_klFun {p q : ℝ≥0} (hq : q ≠ 0) :
    OMA.S_mo_413026.entropyBregman p q =
      (q : ℝ≥0∞) * ENNReal.ofReal (InformationTheory.klFun ((p : ℝ) / (q : ℝ))) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hq
  rw [OMA.S_mo_413026.entropyBregman, if_neg hq, deriv_entropyDensity hq']
  have h_eq : OMA.S_mo_413026.entropyDensity p - OMA.S_mo_413026.entropyDensity q -
      (Real.log (q : ℝ) + 1) * ((p : ℝ) - (q : ℝ)) =
      (q : ℝ) * InformationTheory.klFun ((p : ℝ) / (q : ℝ)) := by
    rw [OMA.S_mo_413026.entropyDensity, OMA.S_mo_413026.entropyDensity,
      InformationTheory.klFun_apply]
    by_cases hp : p = 0
    · subst hp
      simp
      ring
    · have hp' : (p : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hp
      rw [Real.log_div hp' hq']
      field_simp
      ring
  rw [h_eq, ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal]

theorem OMA.solution : type_of% @OMA.S_mo_413026.main := by
  intro α _ base p q hp hq hp_int hq_int
  let p' : α → ℝ≥0∞ := fun x ↦ (p x : ℝ≥0∞)
  let q' : α → ℝ≥0∞ := fun x ↦ (q x : ℝ≥0∞)
  have hp' : Measurable p' := hp.coe_nnreal_ennreal
  have hq' : Measurable q' := hq.coe_nnreal_ennreal
  let μ : Measure α := base.withDensity p'
  let ν : Measure α := base.withDensity q'
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, p', withDensity_apply _ MeasurableSet.univ, hp_int]
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, q', withDensity_apply _ MeasurableSet.univ, hq_int]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  change InformationTheory.klDiv μ ν = ∫⁻ x, OMA.S_mo_413026.entropyBregman (p x) (q x) ∂base
  by_cases h_ac : μ ≪ ν
  · have hZ_meas : MeasurableSet {x | q x = 0} := hq (measurableSet_singleton 0)
    have hνZ : ν {x | q x = 0} = 0 := by
      rw [withDensity_apply _ hZ_meas, setLIntegral_eq_zero_iff hZ_meas hq']
      exact Filter.Eventually.of_forall fun x (hx : q x = 0) ↦ by simp [q', hx]
    have hμZ : μ {x | q x = 0} = 0 := h_ac hνZ
    have h_ae : ∀ᵐ x ∂base, q x = 0 → p x = 0 := by
      rw [withDensity_apply _ hZ_meas, setLIntegral_eq_zero_iff hZ_meas hp'] at hμZ
      filter_upwards [hμZ] with x hx hqx
      exact ENNReal.coe_eq_zero.mp (hx hqx)
    let r : α → ℝ≥0∞ := fun x ↦ p' x / q' x
    have hr : Measurable r := hp'.div hq'
    have hμ_eq : μ = ν.withDensity r := by
      ext s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      rw [setLIntegral_withDensity_eq_lintegral_mul₀ hq'.aemeasurable hr.aemeasurable hs]
      refine setLIntegral_congr_fun_ae hs ?_
      filter_upwards [h_ae] with x hx _
      by_cases hqx : q x = 0
      · simp [p', q', r, hqx, hx hqx]
      · have hq0 : q' x ≠ 0 := by simp [q', hqx]
        have hqtop : q' x ≠ ∞ := ENNReal.coe_ne_top
        simp only [Pi.mul_apply, r]
        rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hq0 hqtop, mul_one]
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hrn : μ.rnDeriv ν =ᵐ[ν] r := by
      rw [hμ_eq]
      exact Measure.rnDeriv_withDensity ν hr
    have h1 : ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (μ.rnDeriv ν x).toReal) ∂ν =
        ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (r x).toReal) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with x hx
      rw [hx]
    rw [h1]
    have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (InformationTheory.klFun (r x).toReal)) :=
      ENNReal.measurable_ofReal.comp
        (InformationTheory.measurable_klFun.comp (ENNReal.measurable_toReal.comp hr))
    rw [lintegral_withDensity_eq_lintegral_mul base hq' hg_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae] with x hx
    simp only [Pi.mul_apply]
    by_cases hqx : q x = 0
    · simp [q', OMA.S_mo_413026.entropyBregman, hqx, hx hqx]
    · rw [entropyBregman_eq_mul_klFun hqx]
      simp [q', p', r, ENNReal.toReal_div]
  · rw [InformationTheory.klDiv_of_not_ac h_ac]
    symm
    rw [Measure.AbsolutelyContinuous] at h_ac
    push Not at h_ac
    rcases h_ac with ⟨s, hνs, hμs⟩
    let t := toMeasurable ν s
    have ht_meas : MeasurableSet t := measurableSet_toMeasurable ν s
    have hst : s ⊆ t := subset_toMeasurable ν s
    have hνt : ν t = 0 := by rwa [measure_toMeasurable]
    have hμt : μ t ≠ 0 := fun h ↦ hμs (measure_mono_null hst h)
    have hq_ae_t : ∀ᵐ x ∂base, x ∈ t → q x = 0 := by
      rw [withDensity_apply _ ht_meas, setLIntegral_eq_zero_iff ht_meas hq'] at hνt
      filter_upwards [hνt] with x hx hxt
      exact ENNReal.coe_eq_zero.mp (hx hxt)
    let u := t ∩ {x | q x = 0} ∩ {x | p x ≠ 0}
    have hu_meas : MeasurableSet u :=
      (ht_meas.inter (hq (measurableSet_singleton 0))).inter
        (hp (measurableSet_singleton 0)).compl
    have hbase_u : base u ≠ 0 := by
      intro hu0
      apply hμt
      rw [withDensity_apply _ ht_meas, setLIntegral_eq_zero_iff ht_meas hp']
      have hu_ae : ∀ᵐ x ∂base, x ∉ u := by simpa [ae_iff] using hu0
      filter_upwards [hq_ae_t, hu_ae] with x hqx hxu hxt
      have hq0 : q x = 0 := hqx hxt
      by_contra hp0
      have hp0' : p x ≠ 0 := fun h ↦ hp0 (by simp [p', h])
      exact hxu ⟨⟨hxt, hq0⟩, hp0'⟩
    have htop_le : (∞ : ℝ≥0∞) ≤ ∫⁻ x, OMA.S_mo_413026.entropyBregman (p x) (q x) ∂base := by
      calc (∞ : ℝ≥0∞) = ∞ * base u := (ENNReal.top_mul hbase_u).symm
        _ = ∫⁻ _ in u, (∞ : ℝ≥0∞) ∂base := by rw [setLIntegral_const]
        _ = ∫⁻ x in u, OMA.S_mo_413026.entropyBregman (p x) (q x) ∂base := by
              refine setLIntegral_congr_fun hu_meas fun x hx ↦ ?_
              have hq0 : q x = 0 := hx.1.2
              have hp0 : p x ≠ 0 := hx.2
              simp [OMA.S_mo_413026.entropyBregman, hq0, hp0]
        _ ≤ ∫⁻ x, OMA.S_mo_413026.entropyBregman (p x) (q x) ∂base :=
              setLIntegral_le_lintegral _ _
    exact eq_top_iff.mpr htop_le
