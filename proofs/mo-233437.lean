import OMAStatements.S_mo_233437
import Mathlib

-- Problem: Bounds on expectation and variance of log(1 + X) under tail-crossing inequalities
-- Upstream: formal-conjectures statements/mo-233437.lean (declaration OMA.S_mo_233437.main)
-- Credit: @h1neolzr7f

/-!
Layer-cake representation via the Fundamental Theorem of Calculus and Fubini's theorem:
for any C¹ function φ on [0, M] with φ(0) = 0 and φ' ≥ 0 on [0, M],
  ∫ φ(Z) dμ = ∫_{b ∈ (0, M]} φ'(b) * μ.real {b ≤ Z} db.
From the tail-crossing inequalities, |μ.real {b ≤ Y} - μ.real {b ≤ X}| ≤ k on (0, M],
yielding |∫ φ(Y) dμ - ∫ φ(X) dμ| ≤ k * φ(M).
Applying this to φ(x) = log(1 + x) and φ(x) = (log(1 + x))^2 immediately gives both
the expectation bound k * log(1 + M) and the variance bound 3 * k * (log(1 + M))^2.
-/

namespace OMA.P233437

open MeasureTheory Set

private lemma measureReal_le_one_of_prob
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s ≤ 1 := by
  have h := measureReal_mono (μ := μ) (subset_univ s)
  simpa [measureReal_def] using h

private lemma tail_diff_abs_le
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {k b : ℝ}
    (hXm : Measurable X) (hYm : Measurable Y)
    (hk : 0 < k)
    (h1 : μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b})
    (h2 : μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) :
    |μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω}| ≤ k := by
  set A : Set Ω := {ω | b ≤ Y ω}
  set B : Set Ω := {ω | b ≤ X ω}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hYm
  have hBm : MeasurableSet B := measurableSet_le measurable_const hXm
  have hAB : A \ B = {ω | X ω < b ∧ b ≤ Y ω} := by
    ext ω; simp [A, B, not_le, and_comm]
  have hBA : B \ A = {ω | Y ω < b ∧ b ≤ X ω} := by
    ext ω; simp [A, B, not_le, and_comm]
  have hA_split : μ.real A = μ.real (A ∩ B) + μ.real (A \ B) := by
    have hdisj : Disjoint (A ∩ B) (A \ B) := disjoint_sdiff_self_right.mono_left inter_subset_right
    calc μ.real A = μ.real ((A ∩ B) ∪ (A \ B)) := by rw [Set.inter_union_sdiff]
      _ = μ.real (A ∩ B) + μ.real (A \ B) := measureReal_union hdisj (hAm.diff hBm)
  have hB_split : μ.real B = μ.real (A ∩ B) + μ.real (B \ A) := by
    have hdisj : Disjoint (A ∩ B) (B \ A) := disjoint_sdiff_self_right.mono_left inter_subset_left
    calc μ.real B = μ.real ((B ∩ A) ∪ (B \ A)) := by rw [Set.inter_union_sdiff]
      _ = μ.real ((A ∩ B) ∪ (B \ A)) := by rw [inter_comm]
      _ = μ.real (A ∩ B) + μ.real (B \ A) := measureReal_union hdisj (hBm.diff hAm)
  have hsub : μ.real A - μ.real B = μ.real (A \ B) - μ.real (B \ A) := by linarith
  have hAB_nn : 0 ≤ μ.real (A \ B) := measureReal_nonneg
  have hBA_nn : 0 ≤ μ.real (B \ A) := measureReal_nonneg
  have hAB_le : μ.real (A \ B) ≤ k := by
    rw [hAB]
    exact h1.trans (mul_le_of_le_one_right hk.le (measureReal_le_one_of_prob μ _))
  have hBA_le : μ.real (B \ A) ≤ k := by
    rw [hBA]
    exact h2.trans (mul_le_of_le_one_right hk.le (measureReal_le_one_of_prob μ _))
  rw [hsub, abs_le]
  constructor <;> linarith

private lemma integral_eq_integral_tail
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂μ, Z ω ∈ Ioc 0 M)
    {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hderiv : ∀ x ∈ Icc 0 M, HasDerivAt φ (φ' x) x)
    (hcont : ContinuousOn φ' (Icc 0 M)) :
    ∫ ω, φ (Z ω) ∂μ = ∫ b in Ioc 0 M, φ' b * μ.real {ω | b ≤ Z ω} := by
  have hφ_eq : ∀ z ∈ Ioc 0 M, φ z = ∫ b in Ioc 0 M, if b ≤ z then φ' b else 0 := by
    intro z hz
    have hsub : Icc 0 z ⊆ Icc 0 M := Icc_subset_Icc_right hz.2
    have hftc : ∫ b in (0 : ℝ)..z, φ' b = φ z - φ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro x hx
        rw [uIcc_of_le hz.1.le] at hx
        exact hderiv x (hsub hx)
      · exact (hcont.mono hsub).intervalIntegrable_of_Icc hz.1.le
    rw [hφ0, sub_zero, intervalIntegral.integral_of_le hz.1.le] at hftc
    rw [← hftc]
    have hIoc_sub : Ioc 0 z ⊆ Ioc 0 M := Ioc_subset_Ioc_right hz.2
    have hind : ∫ b in Ioc 0 M, (Ioc 0 z).indicator φ' b = ∫ b in Ioc 0 z, φ' b := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hIoc_sub]
    rw [← hind]
    refine setIntegral_congr_fun measurableSet_Ioc fun b hb => ?_
    by_cases hbz : b ≤ z
    · simp [Set.indicator_of_mem (show b ∈ Ioc 0 z from ⟨hb.1, hbz⟩), hbz]
    · simp [hbz]
  have hae : (fun ω => φ (Z ω)) =ᵐ[μ] (fun ω => ∫ b in Ioc 0 M, if b ≤ Z ω then φ' b else 0) :=
    hZ.mono fun ω hω => hφ_eq (Z ω) hω
  rw [integral_congr_ae hae]
  have hbound : ∃ C : ℝ, ∀ b ∈ Icc 0 M, ‖φ' b‖ ≤ C := by
    obtain ⟨b0, _, hb0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM.le) hcont.norm
    exact ⟨‖φ' b0‖, fun b hb => hb0 hb⟩
  rcases hbound with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg (φ' 0)).trans (hC 0 ⟨le_rfl, hM.le⟩)
  set ν : Measure ℝ := volume.restrict (Ioc 0 M)
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    simp [ν, Real.volume_Ioc]
  have hφ'_ae_ν : AEStronglyMeasurable φ' ν :=
    (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hφ'_meas : AEStronglyMeasurable (fun p : Ω × ℝ => φ' p.2) (μ.prod ν) :=
    hφ'_ae_ν.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hset_meas : MeasurableSet {p : Ω × ℝ | p.2 ≤ Z p.1} :=
    measurableSet_le measurable_snd (hZm.comp measurable_fst)
  have hf_meas : AEStronglyMeasurable
      (fun p : Ω × ℝ => if p.2 ≤ Z p.1 then φ' p.2 else 0) (μ.prod ν) := by
    have heq : (fun p : Ω × ℝ => if p.2 ≤ Z p.1 then φ' p.2 else 0) =
        Set.indicator {p : Ω × ℝ | p.2 ≤ Z p.1} (fun p : Ω × ℝ => φ' p.2) := by
      ext p; simp [Set.indicator]
    rw [heq]
    exact hφ'_meas.indicator hset_meas
  have hf_int : Integrable (fun p : Ω × ℝ => if p.2 ≤ Z p.1 then φ' p.2 else 0) (μ.prod ν) := by
    refine Integrable.of_bound hf_meas C ?_
    have hmem : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Ioc 0 M :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    refine hmem.mono fun p hp => ?_
    by_cases hle : p.2 ≤ Z p.1
    · simp only [hle, ↓reduceIte]
      exact hC p.2 (Ioc_subset_Icc_self hp)
    · simp [hle, hC0]
  change ∫ ω, (∫ b, (if b ≤ Z ω then φ' b else 0) ∂ν) ∂μ = _
  rw [integral_integral_swap hf_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
  have heq : (fun ω => if b ≤ Z ω then φ' b else 0) =
      Set.indicator {ω | b ≤ Z ω} (fun _ => φ' b) := by
    ext ω; simp [Set.indicator]
  rw [heq, integral_indicator_const _ (measurableSet_le measurable_const hZm), smul_eq_mul, mul_comm]

private lemma integral_diff_bound
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {M k : ℝ} (hM : 0 < M) (hk : 0 < k)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : ∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M ∧ Y ω ∈ Ioc 0 M)
    (htail : ∀ b ∈ Ioc 0 M,
      μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b} ∧
      μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω})
    {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hderiv : ∀ x ∈ Icc 0 M, HasDerivAt φ (φ' x) x)
    (hcont : ContinuousOn φ' (Icc 0 M))
    (hnn : ∀ x ∈ Ioc 0 M, 0 ≤ φ' x) :
    |(∫ ω, φ (Y ω) ∂μ) - (∫ ω, φ (X ω) ∂μ)| ≤ k * φ M := by
  have hX : ∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M := hXY.mono fun _ h => h.1
  have hY : ∀ᵐ ω ∂μ, Y ω ∈ Ioc 0 M := hXY.mono fun _ h => h.2
  rw [integral_eq_integral_tail μ hM hYm hY hφ0 hderiv hcont,
      integral_eq_integral_tail μ hM hXm hX hφ0 hderiv hcont]
  have hint_tail : ∀ Z : Ω → ℝ, Measurable Z →
      IntegrableOn (fun b => φ' b * μ.real {ω | b ≤ Z ω}) (Ioc 0 M) volume := by
    intro Z hZm
    have hanti : Antitone (fun b : ℝ => μ.real {ω | b ≤ Z ω}) := by
      intro b1 b2 h12
      exact measureReal_mono (fun ω hω => h12.trans hω)
    have hcont_int : IntegrableOn φ' (Ioc 0 M) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hbound : ∃ C : ℝ, ∀ b ∈ Icc 0 M, ‖φ' b‖ ≤ C := by
      obtain ⟨b0, _, hb0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM.le) hcont.norm
      exact ⟨‖φ' b0‖, fun b hb => hb0 hb⟩
    rcases hbound with ⟨C, hC⟩
    have hν_fin : IsFiniteMeasure (volume.restrict (Ioc 0 M)) := by
      constructor; simp [Real.volume_Ioc]
    refine Integrable.of_bound ?_ C ?_
    · exact hcont_int.aestronglyMeasurable.mul hanti.measurable.aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun b hb => ?_
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (measureReal_le_one_of_prob μ _)).trans
        (hC b (Ioc_subset_Icc_self hb))
  rw [← integral_sub (hint_tail Y hYm) (hint_tail X hXm)]
  have hrew : (fun b => φ' b * μ.real {ω | b ≤ Y ω} - φ' b * μ.real {ω | b ≤ X ω}) =
      (fun b => φ' b * (μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω})) := by
    ext b; ring
  rw [hrew, ← Real.norm_eq_abs]
  have h1 : ‖∫ b in Ioc 0 M, φ' b * (μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω})‖ ≤
      ∫ b in Ioc 0 M, ‖φ' b * (μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω})‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ b in Ioc 0 M, ‖φ' b * (μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω})‖ ≤
      ∫ b in Ioc 0 M, φ' b * k := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun b hb => ?_
    · have hsub_int : IntegrableOn
          (fun b => φ' b * (μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω})) (Ioc 0 M) volume := by
        rw [← hrew]
        exact (hint_tail Y hYm).sub (hint_tail X hXm)
      exact hsub_int.norm
    · exact ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).mul_const k
    · rw [norm_mul, Real.norm_of_nonneg (hnn b hb), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (tail_diff_abs_le μ hXm hYm hk (htail b hb).1 (htail b hb).2) (hnn b hb)
  have h3 : ∫ b in Ioc 0 M, φ' b * k = k * φ M := by
    rw [integral_mul_const, mul_comm, ← intervalIntegral.integral_of_le hM.le]
    have hftc : ∫ b in (0 : ℝ)..M, φ' b = φ M - φ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro x hx
        rw [uIcc_of_le hM.le] at hx
        exact hderiv x hx
      · exact hcont.intervalIntegrable_of_Icc hM.le
    rw [hftc, hφ0, sub_zero]
  exact (h1.trans h2).trans h3.le

private lemma logTransform_bounds
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {M : ℝ} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂μ, Z ω ∈ Ioc 0 M) :
    0 ≤ ∫ ω, OMA.S_mo_233437.logTransform (Z ω) ∂μ ∧
    ∫ ω, OMA.S_mo_233437.logTransform (Z ω) ∂μ ≤ OMA.S_mo_233437.logTransform M := by
  have hint : Integrable (fun ω => OMA.S_mo_233437.logTransform (Z ω)) μ := by
    refine Integrable.of_bound ?_ (OMA.S_mo_233437.logTransform M) ?_
    · exact ((Real.measurable_log.comp (measurable_const.add hZm)).aestronglyMeasurable)
    · refine hZ.mono fun ω hω => ?_
      have h1 : 0 ≤ Real.log (1 + Z ω) := Real.log_nonneg (by linarith [hω.1])
      have h2 : Real.log (1 + Z ω) ≤ Real.log (1 + M) :=
        Real.log_le_log (by linarith [hω.1]) (by linarith [hω.2])
      simpa [OMA.S_mo_233437.logTransform, Real.norm_of_nonneg h1] using h2
  constructor
  · refine integral_nonneg_of_ae (hZ.mono fun ω hω => ?_)
    exact Real.log_nonneg (by linarith [hω.1])
  · have hle : ∫ ω, OMA.S_mo_233437.logTransform (Z ω) ∂μ ≤
        ∫ _ω, OMA.S_mo_233437.logTransform M ∂μ := by
      refine integral_mono_ae hint (integrable_const _) (hZ.mono fun ω hω => ?_)
      exact Real.log_le_log (by linarith [hω.1]) (by linarith [hω.2])
    simpa [integral_const] using hle

theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (M k : ℝ),
      0 < M → 0 < k → k < 1 → Measurable X → Measurable Y →
      (∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M ∧ Y ω ∈ Ioc 0 M) →
      (∀ b ∈ Ioc 0 M,
        μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b} ∧
        μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) →
      |(∫ ω, OMA.S_mo_233437.logTransform (Y ω) ∂μ) -
        (∫ ω, OMA.S_mo_233437.logTransform (X ω) ∂μ)| ≤
        k * OMA.S_mo_233437.logTransform M ∧
      |OMA.S_mo_233437.variance μ (OMA.S_mo_233437.logTransform ∘ Y) -
        OMA.S_mo_233437.variance μ (OMA.S_mo_233437.logTransform ∘ X)| ≤
        3 * k * (OMA.S_mo_233437.logTransform M)^2 := by
  intro Ω _ μ _ X Y M k hM hk _ hXm hYm hXY htail
  have h1_deriv : ∀ x ∈ Icc 0 M,
      HasDerivAt (fun t => Real.log (1 + t)) ((1 + x)⁻¹) x := by
    intro x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    simpa [one_div] using hlin.log hpos
  have h1_cont : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Icc 0 M) := by
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun x hx => ?_
    linarith [hx.1]
  have h1_nn : ∀ x ∈ Ioc 0 M, 0 ≤ (1 + x)⁻¹ := fun x hx => by
    exact inv_nonneg.mpr (by linarith [hx.1])
  have hmean : |(∫ ω, OMA.S_mo_233437.logTransform (Y ω) ∂μ) -
      (∫ ω, OMA.S_mo_233437.logTransform (X ω) ∂μ)| ≤
      k * OMA.S_mo_233437.logTransform M := by
    exact integral_diff_bound μ hM hk hXm hYm hXY htail
      (by simp [OMA.S_mo_233437.logTransform]) h1_deriv h1_cont h1_nn
  have h2_deriv : ∀ x ∈ Icc 0 M,
      HasDerivAt (fun t => (Real.log (1 + t)) ^ 2) (2 * Real.log (1 + x) * (1 + x)⁻¹) x := by
    intro x hx
    have h := (h1_deriv x hx).fun_pow 2
    simpa [pow_one, mul_assoc] using h
  have h2_cont : ContinuousOn (fun x : ℝ => 2 * Real.log (1 + x) * (1 + x)⁻¹) (Icc 0 M) := by
    have hlog_c : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Icc 0 M) := by
      refine ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => ?_
      linarith [hx.1]
    exact (continuousOn_const.mul hlog_c).mul h1_cont
  have h2_nn : ∀ x ∈ Ioc 0 M, 0 ≤ 2 * Real.log (1 + x) * (1 + x)⁻¹ := by
    intro x hx
    have hlog : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
    have hinv : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (by linarith [hx.1])
    positivity
  have hsq : |(∫ ω, (OMA.S_mo_233437.logTransform (Y ω)) ^ 2 ∂μ) -
      (∫ ω, (OMA.S_mo_233437.logTransform (X ω)) ^ 2 ∂μ)| ≤
      k * (OMA.S_mo_233437.logTransform M) ^ 2 := by
    exact integral_diff_bound μ hM hk hXm hYm hXY htail
      (by simp [OMA.S_mo_233437.logTransform]) h2_deriv h2_cont h2_nn
  have hXb := logTransform_bounds μ hXm (hXY.mono fun _ h => h.1)
  have hYb := logTransform_bounds μ hYm (hXY.mono fun _ h => h.2)
  refine ⟨hmean, ?_⟩
  simp only [OMA.S_mo_233437.variance, Function.comp_apply]
  set eX := ∫ ω, OMA.S_mo_233437.logTransform (X ω) ∂μ
  set eY := ∫ ω, OMA.S_mo_233437.logTransform (Y ω) ∂μ
  set sX := ∫ ω, (OMA.S_mo_233437.logTransform (X ω)) ^ 2 ∂μ
  set sY := ∫ ω, (OMA.S_mo_233437.logTransform (Y ω)) ^ 2 ∂μ
  set L := OMA.S_mo_233437.logTransform M
  have hsq_mean : |eY ^ 2 - eX ^ 2| ≤ 2 * k * L ^ 2 := by
    have hfac : eY ^ 2 - eX ^ 2 = (eY + eX) * (eY - eX) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith [hXb.1, hYb.1])]
    have hsum : eY + eX ≤ 2 * L := by linarith [hXb.2, hYb.2]
    have hmul : (eY + eX) * |eY - eX| ≤ (2 * L) * (k * L) :=
      mul_le_mul hsum hmean (abs_nonneg _) (by linarith [hXb.1, hYb.1, hXb.2, hYb.2])
    linarith
  have htri : |(sY - eY ^ 2) - (sX - eX ^ 2)| ≤ |sY - sX| + |eY ^ 2 - eX ^ 2| := by
    have heq : (sY - eY ^ 2) - (sX - eX ^ 2) = (sY - sX) - (eY ^ 2 - eX ^ 2) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

end OMA.P233437

theorem OMA.solution : type_of% @OMA.S_mo_233437.main :=
  OMA.P233437.main_proof
