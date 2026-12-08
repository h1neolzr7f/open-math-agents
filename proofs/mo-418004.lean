import OMAStatements.S_mo_418004

namespace Mo418004

open MeasureTheory

private noncomputable def sgn1 (x : Fin 1 → ℝ) : ℝ :=
  if 0 ≤ x 0 then 1 else -1

private noncomputable def σ1 (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => sgn1 x

private lemma locallyIntegrable_sgn1 : LocallyIntegrable sgn1 volume := by
  have hmeas : Measurable sgn1 :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
    hmeas.aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun y => ?_)
  unfold sgn1
  split_ifs <;> simp

private lemma hasDerivAt_comp_const (φ : (Fin 1 → ℝ) → Fin 1 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (fun _ => s) 0)
      ((fderiv ℝ φ (fun _ => t)) (Pi.single 0 1) 0) t := by
  let e : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have h1 : HasFDerivAt e e t := e.hasFDerivAt
  have h2 : HasFDerivAt φ (fderiv ℝ φ (e t)) (e t) :=
    (hφ.differentiable one_ne_zero (e t)).hasFDerivAt
  have h3 : HasFDerivAt p p (φ (e t)) := p.hasFDerivAt
  have hcomp : HasFDerivAt (fun s => p (φ (e s))) (p.comp ((fderiv ℝ φ (e t)).comp e)) t :=
    h3.comp t (h2.comp t h1)
  have hderiv := hcomp.hasDerivAt
  have he1 : e 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    fin_cases i
    simp [e]
  simpa [p, e, he1] using hderiv

private lemma continuous_deriv_comp (φ : (Fin 1 → ℝ) → Fin 1 → ℝ) (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun t : ℝ => (fderiv ℝ φ (fun _ => t)) (Pi.single 0 1) 0) := by
  have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcont_e : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) :=
    continuous_pi fun _ => continuous_id
  have hcont_app : Continuous (fun t : ℝ => (fderiv ℝ φ (fun _ => t)) (Pi.single 0 1)) :=
    (hcont_fderiv.comp hcont_e).clm_apply continuous_const
  exact (continuous_apply 0).comp hcont_app

private lemma hasBoundedVariation_sgn1 : OMA.S_mo_418004.HasBoundedVariation 1 sgn1 := by
  refine ⟨locallyIntegrable_sgn1, 2, ?_⟩
  intro φ hφ hsupp hbound
  let ψ : ℝ → ℝ := fun t => φ (fun _ => t) 0
  let dψ : ℝ → ℝ := fun t => (fderiv ℝ φ (fun _ => t)) (Pi.single 0 1) 0
  have hdψ : ∀ t, HasDerivAt ψ (dψ t) t := hasDerivAt_comp_const φ hφ
  have hcont_dψ : Continuous dψ := continuous_deriv_comp φ hφ
  -- Bound the support of φ inside Metric.ball 0 R with R > 0
  obtain ⟨R0, hR0⟩ := hsupp.isBounded.subset_ball (0 : Fin 1 → ℝ)
  set R : ℝ := max R0 1 with hR_def
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htsupp_sub : tsupport φ ⊆ Metric.ball (0 : Fin 1 → ℝ) R :=
    hR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
  have hnot_mem : ∀ t : ℝ, R ≤ |t| → (fun _ : Fin 1 => t) ∉ tsupport φ := by
    intro t ht hmem
    have hball := htsupp_sub hmem
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hle : |t| ≤ ‖(fun _ : Fin 1 => t)‖ := by simp
    linarith
  have hψ_zero : ∀ t : ℝ, R ≤ |t| → ψ t = 0 := by
    intro t ht
    have h0 : φ (fun _ => t) = 0 := image_eq_zero_of_notMem_tsupport (hnot_mem t ht)
    simp [ψ, h0]
  have hdψ_zero : ∀ t : ℝ, R ≤ |t| → dψ t = 0 := by
    intro t ht
    have hnot : (fun _ : Fin 1 => t) ∉ tsupport φ := hnot_mem t ht
    have hev : φ =ᶠ[nhds (fun _ : Fin 1 => t)] 0 := by
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hf0 : fderiv ℝ φ (fun _ => t) = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : Fin 1 → ℝ)
    simp [dψ, hf0]
  -- Reduce the Fin 1 → ℝ integral to a 1D ℝ integral
  let F : ℝ → ℝ := fun t => (if 0 ≤ t then (1 : ℝ) else -1) * dψ t
  have hint_eq :
      (∫ x : Fin 1 → ℝ, sgn1 x * ∑ i : Fin 1, (fderiv ℝ φ x) (Pi.single i 1) i) =
        ∫ t : ℝ, F t := by
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hfun : (fun x : Fin 1 → ℝ => sgn1 x * ∑ i : Fin 1, (fderiv ℝ φ x) (Pi.single i 1) i) =
        fun x => F (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
      funext x
      have hx : (fun _ : Fin 1 => x 0) = x := by
        ext i
        fin_cases i
        rfl
      simp [F, sgn1, dψ, hx]
    rw [hfun]
    exact hmp.integral_comp' F
  -- Restrict the ℝ integral to Ioc (-R) R, then convert to interval integral
  have hind : Set.indicator (Set.Ioc (-R) R) F = F := by
    ext t
    by_cases ht : t ∈ Set.Ioc (-R) R
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have hge : R ≤ |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [F, hdψ_zero t hge]
  have hint_Ioc : (∫ t : ℝ, F t) = ∫ t in (-R)..R, F t := by
    calc (∫ t : ℝ, F t)
        = ∫ t : ℝ, Set.indicator (Set.Ioc (-R) R) F t := by rw [hind]
      _ = ∫ t in Set.Ioc (-R) R, F t := integral_indicator measurableSet_Ioc
      _ = ∫ t in (-R)..R, F t := (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
  -- Split at 0 and evaluate each half by FTC
  have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hae_neg : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-R) 0 → F t = -dψ t := by
    filter_upwards [hne0] with t ht hmem
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    have hlt : t < 0 := lt_of_le_of_ne hmem.2 ht
    have hnot : ¬ (0 ≤ t) := not_le.mpr hlt
    simp [F, hnot]
  have hae_pos : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 R → F t = dψ t := by
    filter_upwards with t hmem
    rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at hmem
    have hle : 0 ≤ t := le_of_lt hmem.1
    simp [F, hle]
  have hint1_int : IntervalIntegrable F volume (-R) 0 :=
    (hcont_dψ.neg.intervalIntegrable (-R) 0).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_neg.mono fun t ht h => (ht h).symm))
  have hint2_int : IntervalIntegrable F volume 0 R :=
    (hcont_dψ.intervalIntegrable 0 R).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_pos.mono fun t ht h => (ht h).symm))
  have hsplit : (∫ t in (-R)..R, F t) = (∫ t in (-R)..0, F t) + ∫ t in (0 : ℝ)..R, F t :=
    (intervalIntegral.integral_add_adjacent_intervals hint1_int hint2_int).symm
  have hleft : (∫ t in (-R)..0, F t) = -ψ 0 := by
    rw [intervalIntegral.integral_congr_ae hae_neg, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdψ t)
        (hcont_dψ.intervalIntegrable (-R) 0)]
    have hRneg : ψ (-R) = 0 := hψ_zero (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    rw [hRneg, sub_zero]
  have hright : (∫ t in (0 : ℝ)..R, F t) = -ψ 0 := by
    rw [intervalIntegral.integral_congr_ae hae_pos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdψ t)
        (hcont_dψ.intervalIntegrable 0 R)]
    have hRpos : ψ R = 0 := hψ_zero R (by rw [abs_of_pos hR_pos])
    rw [hRpos, zero_sub]
  rw [hint_eq, hint_Ioc, hsplit, hleft, hright]
  -- Bound |-ψ 0 + -ψ 0| ≤ 2 using (ψ 0)^2 ≤ 1
  have hsq : (ψ 0) ^ 2 ≤ 1 := by
    have hb := hbound 0
    simp only [Fin.sum_univ_one] at hb
    have h0 : (fun _ : Fin 1 => (0 : ℝ)) = (0 : Fin 1 → ℝ) := rfl
    simpa [ψ, h0] using hb
  have habs : |ψ 0| ≤ 1 := by
    have h1 : |ψ 0| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (ψ 0)]
  have hsum : -ψ 0 + -ψ 0 = -(2 * ψ 0) := by ring
  rw [hsum, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma uniformlyElliptic_σ1 : OMA.S_mo_418004.UniformlyElliptic 1 1 σ1 := by
  refine ⟨by norm_num, ?_⟩
  intro x ξ
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_one, σ1, Matrix.of_apply]
  have hsq : sgn1 x * sgn1 x = 1 := by
    unfold sgn1
    split_ifs <;> norm_num
  rw [hsq]
  linarith

private lemma continuous_entry_of_locallyLipschitz
    (τ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
    (hlip : OMA.S_mo_418004.IsLocallyLipschitz 1 τ) :
    Continuous (fun t : ℝ => τ (fun _ => t) 0 0) := by
  have hcont_mat : Continuous (fun y : Fin 1 → ℝ => τ y 0 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, K, hK⟩ := hlip 0 0 x
    exact hK.continuousOn.continuousAt hU
  exact hcont_mat.comp (continuous_pi fun _ => continuous_id)

private lemma volume_diff_eq_top
    (c : ℝ) (τ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
    (hlip : OMA.S_mo_418004.IsLocallyLipschitz 1 τ)
    (hell : OMA.S_mo_418004.UniformlyElliptic 1 c τ) :
    volume {x : Fin 1 → ℝ | τ x ≠ σ1 x} = ⊤ := by
  let g : ℝ → ℝ := fun t => τ (fun _ => t) 0 0
  have hg_cont : Continuous g := continuous_entry_of_locallyLipschitz τ hlip
  have hg_ne : ∀ t : ℝ, g t ≠ 0 := by
    intro t
    have hpos := hell.1
    have hge := hell.2 (fun _ => t) (fun _ => 1)
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one] at hge
    intro h0
    have h0' : τ (fun _ => t) 0 0 = 0 := h0
    rw [h0'] at hge
    linarith
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  rcases lt_or_gt_of_ne (hg_ne 0) with hneg | hpos
  · -- g 0 < 0, hence g t < 0 for all t, so τ x ≠ σ1 x whenever 0 ≤ x 0
    have hall_neg : ∀ t : ℝ, g t < 0 := by
      intro t
      by_contra hnot
      have hgt : 0 < g t := lt_of_le_of_ne (not_lt.mp hnot) (hg_ne t).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (g 0) (g t) := ⟨le_of_lt hneg, le_of_lt hgt⟩
      have hconn := isPreconnected_univ.intermediate_value
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) hg_cont.continuousOn h0mem
      obtain ⟨s, _, hs⟩ := hconn
      exact hg_ne s hs
    have hsub : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ici (0 : ℝ) ⊆
        {x : Fin 1 → ℝ | τ x ≠ σ1 x} := by
      intro x hx
      change 0 ≤ x 0 at hx
      intro heq
      have h00 : τ x 0 0 = σ1 x 0 0 := by rw [heq]
      have hx_eq : (fun _ : Fin 1 => x 0) = x := by
        ext i; fin_cases i; rfl
      have hlt : τ x 0 0 < 0 := by
        simpa [g, hx_eq] using hall_neg (x 0)
      have hval : σ1 x 0 0 = 1 := by simp [σ1, sgn1, hx]
      linarith
    have hvol : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ici (0 : ℝ)) = ⊤ :=
      (hmp.measure_preimage_equiv (Set.Ici (0 : ℝ))).trans Real.volume_Ici
    exact top_unique (hvol ▸ measure_mono hsub)
  · -- 0 < g 0, hence 0 < g t for all t, so τ x ≠ σ1 x whenever x 0 < 0
    have hall_pos : ∀ t : ℝ, 0 < g t := by
      intro t
      by_contra hnot
      have hlt : g t < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hg_ne t)
      have h0mem : (0 : ℝ) ∈ Set.Icc (g t) (g 0) := ⟨le_of_lt hlt, le_of_lt hpos⟩
      have hconn := isPreconnected_univ.intermediate_value
        (Set.mem_univ t) (Set.mem_univ (0 : ℝ)) hg_cont.continuousOn h0mem
      obtain ⟨s, _, hs⟩ := hconn
      exact hg_ne s hs
    have hsub : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Iio (0 : ℝ) ⊆
        {x : Fin 1 → ℝ | τ x ≠ σ1 x} := by
      intro x hx
      change x 0 < 0 at hx
      intro heq
      have h00 : τ x 0 0 = σ1 x 0 0 := by rw [heq]
      have hx_eq : (fun _ : Fin 1 => x 0) = x := by
        ext i; fin_cases i; rfl
      have hgt : 0 < τ x 0 0 := by
        simpa [g, hx_eq] using hall_pos (x 0)
      have hval : σ1 x 0 0 = -1 := by simp [σ1, sgn1, not_le.mpr hx]
      linarith
    have hvol : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Iio (0 : ℝ)) = ⊤ :=
      (hmp.measure_preimage_equiv (Set.Iio (0 : ℝ))).trans Real.volume_Iio
    exact top_unique (hvol ▸ measure_mono hsub)

end Mo418004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418004.main) := by
  intro h
  have hbv : ∀ i j : Fin 1, OMA.S_mo_418004.HasBoundedVariation 1 (fun x => Mo418004.σ1 x i j) :=
    fun _ _ => Mo418004.hasBoundedVariation_sgn1
  have hell : ∃ C : ℝ, OMA.S_mo_418004.UniformlyElliptic 1 C Mo418004.σ1 :=
    ⟨1, Mo418004.uniformlyElliptic_σ1⟩
  obtain ⟨c, σn, hlip, hell_n, htend⟩ := h 1 le_rfl Mo418004.σ1 hbv hell
  have hconst : (fun n => MeasureTheory.volume {x : Fin 1 → ℝ | σn n x ≠ Mo418004.σ1 x}) =
      fun _ => (⊤ : ENNReal) := by
    funext n
    exact Mo418004.volume_diff_eq_top c (σn n) (hlip n) (hell_n n)
  rw [hconst, tendsto_const_nhds_iff] at htend
  exact ENNReal.top_ne_zero htend
