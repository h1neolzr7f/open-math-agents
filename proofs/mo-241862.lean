import OMAStatements.S_mo_241862

open MeasureTheory
open scoped ENNReal

namespace OMA.Mo241862

private lemma exists_measurable_comp_of_measurable_comap_simpleFunc
    {Ω β : Type*} [MeasurableSpace β] {Y : Ω → β}
    (s : @SimpleFunc Ω (MeasurableSpace.comap Y inferInstance) ℝ≥0∞) :
    ∃ g : β → ℝ≥0∞, Measurable g ∧ ∀ ω, g (Y ω) = s ω := by
  let : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  let B : ℝ≥0∞ → Set β := fun y ↦ (s.measurableSet_fiber y).choose
  have hB_meas : ∀ y, MeasurableSet (B y) := fun y ↦ (s.measurableSet_fiber y).choose_spec.1
  have hB_eq : ∀ y, Y ⁻¹' B y = s ⁻¹' {y} := fun y ↦ (s.measurableSet_fiber y).choose_spec.2
  refine ⟨fun b ↦ ∑ y ∈ s.range, (B y).indicator (fun _ ↦ y) b, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun y _ ↦ measurable_const.indicator (hB_meas y)
  · intro ω
    dsimp only
    have hmem : s ω ∈ s.range := SimpleFunc.mem_range_self s ω
    rw [Finset.sum_eq_single (s ω)]
    · have hω : Y ω ∈ B (s ω) := by
        change ω ∈ Y ⁻¹' B (s ω)
        rw [hB_eq (s ω)]
        rfl
      simp [Set.indicator_of_mem hω]
    · intro y _ hy
      have hω : Y ω ∉ B y := by
        change ω ∉ Y ⁻¹' B y
        rw [hB_eq y]
        exact fun h ↦ hy h.symm
      simp [Set.indicator_of_notMem hω]
    · intro h
      exact absurd hmem h

private lemma exists_measurable_comp_of_measurable_comap
    {Ω β : Type*} [MeasurableSpace β] {Y : Ω → β} {f : Ω → ℝ≥0∞}
    (hf : Measurable[MeasurableSpace.comap Y inferInstance] f) :
    ∃ g : β → ℝ≥0∞, Measurable g ∧ ∀ ω, g (Y ω) = f ω := by
  have hstep : ∀ n : ℕ, ∃ g : β → ℝ≥0∞, Measurable g ∧
      ∀ ω, g (Y ω) = (@SimpleFunc.eapprox Ω (MeasurableSpace.comap Y inferInstance) f n) ω :=
    fun n ↦ exists_measurable_comp_of_measurable_comap_simpleFunc
      (@SimpleFunc.eapprox Ω (MeasurableSpace.comap Y inferInstance) f n)
  let g : ℕ → β → ℝ≥0∞ := fun n ↦ (hstep n).choose
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ (hstep n).choose_spec.1
  have hg_eq : ∀ n ω, g n (Y ω) =
      (@SimpleFunc.eapprox Ω (MeasurableSpace.comap Y inferInstance) f n) ω :=
    fun n ↦ (hstep n).choose_spec.2
  refine ⟨fun b ↦ ⨆ n, g n b, Measurable.iSup hg_meas, fun ω ↦ ?_⟩
  simp_rw [hg_eq]
  exact @SimpleFunc.iSup_eapprox_apply Ω (MeasurableSpace.comap Y inferInstance) f hf ω

end OMA.Mo241862

theorem OMA.solution : type_of% @OMA.S_mo_241862.main := by
  intro Ω mΩ P Q _ X hX t ht Y hY Pt Qt PY QY hPQ ⟨f, hf_meas, hf_eq⟩
  have hY_le : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  obtain ⟨g, hg_meas, hfg⟩ :=
    OMA.Mo241862.exists_measurable_comp_of_measurable_comap hf_meas
  have hQY_eq : QY.withDensity g = PY := by
    ext B hB
    have hYB : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [withDensity_apply g hB, setLIntegral_map hB hg_meas hY]
    have h1 : ∫⁻ ω in Y ⁻¹' B, g (Y ω) ∂Q = ∫⁻ ω in Y ⁻¹' B, f ω ∂Q := by
      simp_rw [hfg]
    rw [h1, ← setLIntegral_trim hY_le hf_meas hYB,
      ← @withDensity_apply Ω (MeasurableSpace.comap Y inferInstance) Qt f (Y ⁻¹' B) hYB, hf_eq,
      trim_measurableSet_eq hY_le hYB, Measure.map_apply hY hB]
  have hPY_ac : PY ≪ QY := by
    rw [← hQY_eq]
    exact withDensity_absolutelyContinuous QY g
  have : PY.HaveLebesgueDecomposition QY :=
    ⟨⟨(0, g), hg_meas, Measure.MutuallySingular.zero_left, by simp [hQY_eq]⟩⟩
  have hQY_rn : QY.withDensity (PY.rnDeriv QY) = PY :=
    Measure.withDensity_rnDeriv_eq PY QY hPY_ac
  refine ⟨fun B hB ↦ ⟨Measure.map_apply hY hB, Measure.map_apply hY hB⟩, hPY_ac, hQY_rn, ?_⟩
  have : @Measure.HaveLebesgueDecomposition Ω (MeasurableSpace.comap Y inferInstance) Pt Qt :=
    ⟨⟨(0, f), hf_meas,
      @Measure.MutuallySingular.zero_left Ω (MeasurableSpace.comap Y inferInstance) Qt,
      by simp [hf_eq]⟩⟩
  have hPt_rn :
      @Measure.withDensity Ω (MeasurableSpace.comap Y inferInstance) Qt
        (@Measure.rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt) = Pt :=
    @Measure.withDensity_rnDeriv_eq Ω (MeasurableSpace.comap Y inferInstance) Pt Qt _ hPQ
  let h : Ω → ℝ≥0∞ := fun ω ↦ PY.rnDeriv QY (Y ω)
  have hPY_rn_meas : Measurable (PY.rnDeriv QY) := Measure.measurable_rnDeriv PY QY
  have hh_meas : Measurable[MeasurableSpace.comap Y inferInstance] h :=
    hPY_rn_meas.comp (comap_measurable Y)
  have hQt_h : @Measure.withDensity Ω (MeasurableSpace.comap Y inferInstance) Qt h = Pt := by
    apply @Measure.ext Ω (MeasurableSpace.comap Y inferInstance)
    intro A hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hYB : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [@withDensity_apply Ω (MeasurableSpace.comap Y inferInstance) Qt h (Y ⁻¹' B) hYB,
      setLIntegral_trim hY_le hh_meas hYB,
      ← setLIntegral_map hB hPY_rn_meas hY,
      ← withDensity_apply (PY.rnDeriv QY) hB, hQY_rn,
      Measure.map_apply hY hB, ← trim_measurableSet_eq hY_le hYB]
  have h_eq_density :
      @Measure.withDensity Ω (MeasurableSpace.comap Y inferInstance) Qt
        (@Measure.rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt) =
      @Measure.withDensity Ω (MeasurableSpace.comap Y inferInstance) Qt h := by
    rw [hPt_rn, hQt_h]
  have h_lintegral_ne_top :
      ∫⁻ x, (@Measure.rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt) x ∂Qt ≠ ∞ := by
    have huniv : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Set.univ : Set Ω) :=
      @MeasurableSet.univ Ω (MeasurableSpace.comap Y inferInstance)
    have h1 : ∫⁻ x, (@Measure.rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt) x ∂Qt =
        Pt Set.univ := by
      rw [← setLIntegral_univ,
        ← @withDensity_apply Ω (MeasurableSpace.comap Y inferInstance) Qt _ Set.univ huniv,
        hPt_rn]
    rw [h1, trim_measurableSet_eq hY_le huniv, measure_univ]
    exact ENNReal.one_ne_top
  have hae_trim : (@Measure.rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt) =ᵐ[Qt] h :=
    (@withDensity_eq_iff Ω (MeasurableSpace.comap Y inferInstance) Qt _ _
      (@Measure.measurable_rnDeriv Ω (MeasurableSpace.comap Y inferInstance) Pt Qt).aemeasurable
      hh_meas.aemeasurable h_lintegral_ne_top).mp h_eq_density
  exact ae_eq_of_ae_eq_trim hae_trim
