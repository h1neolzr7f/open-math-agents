import OMAStatements.S_mo_447614

-- Problem: Lipschitz functions in the unit ball of bounded holomorphic functions
-- taking the value 1 at e_0 (MathOverflow 447614)
-- Proof: First shrink f to h(z) = (1 - delta) * f(s * z) for s < 1 close to 1
-- and small delta > 0, so h is analytic on B(0, s^{-1}), satisfies |h| <= 1 - delta
-- on the closed unit ball, and approximates f within eps/2 on K. Then apply the
-- Cayley-peak perturbation
--   g(z) = ((1 - z_0) h(z) + tau (1 + z_0) (1 - h(z)))
--          / ((1 - z_0) + tau (1 + z_0) (1 - h(z)))
-- for small tau > 0. On the closed unit ball, the denominator never vanishes
-- (its scaled real part is >= 1 when z_0 != 1, and 2 tau (1 - h(z)) != 0 when
-- z_0 = 1), so g is analytic on an open neighborhood of the closed unit ball
-- and hence Lipschitz there. Moreover |g| <= 1 on the closed unit ball by the
-- Cayley transform, g(e_0) = 1, and |g - h| < eps/2 on K for small tau.
-- Credit: @h1neolzr7f

namespace OMA.Mo447614Proof

open Metric Set OMA.S_mo_447614

private lemma cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ≠ 0 ∧ 0 < ((1 + w) / (1 - w)).re := by
  have hne : 1 - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := (sub_eq_zero.mp h).symm
    rw [hw1, norm_one] at hw
    linarith
  refine ⟨hne, ?_⟩
  rw [Complex.div_re]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - Complex.normSq w := by
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, Complex.normSq_apply]
    ring
  have hnsq : Complex.normSq w = ‖w‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  have hpos_den : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have hpos_num : 0 < 1 - Complex.normSq w := by
    rw [hnsq]
    nlinarith [norm_nonneg w]
  calc ((1 + w).re * (1 - w).re) / Complex.normSq (1 - w) +
      ((1 + w).im * (1 - w).im) / Complex.normSq (1 - w)
      = ((1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im) / Complex.normSq (1 - w) := by ring
    _ = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by rw [hnum]
    _ > 0 := div_pos hpos_num hpos_den

private lemma cayley_re_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    0 ≤ ((1 + w) / (1 - w)).re := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [Complex.div_re]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - Complex.normSq w := by
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, Complex.normSq_apply]
    ring
  have hnsq : Complex.normSq w = ‖w‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  have hpos_den : 0 ≤ Complex.normSq (1 - w) := Complex.normSq_nonneg _
  have hnonneg_num : 0 ≤ 1 - Complex.normSq w := by
    rw [hnsq]
    nlinarith [norm_nonneg w]
  have hrew : ((1 + w).re * (1 - w).re) / Complex.normSq (1 - w) +
      ((1 + w).im * (1 - w).im) / Complex.normSq (1 - w) =
      (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [← hnum]
    ring
  rw [hrew]
  exact div_nonneg hnonneg_num hpos_den

private lemma cayley_inv_bound {u : ℂ} (hu : 0 < u.re) :
    u + 1 ≠ 0 ∧ ‖(u - 1) / (u + 1)‖ ≤ 1 := by
  have hne : u + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  have hsq : ‖u - 1‖ ^ 2 ≤ ‖u + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.add_re, Complex.add_im]
    linarith
  nlinarith [norm_nonneg (u - 1), norm_nonneg (u + 1)]

private lemma cayley_denom_and_norm {z0 w : ℂ} {τ : ℝ}
    (hz0 : ‖z0‖ ≤ 1) (hw : ‖w‖ < 1) (hτ : 0 < τ) :
    let D := (1 - z0) + (τ : ℂ) * (1 + z0) * (1 - w)
    let N := (1 - z0) * w + (τ : ℂ) * (1 + z0) * (1 - w)
    D ≠ 0 ∧ ‖N / D‖ ≤ 1 := by
  intro D N
  have h1w : 1 - w ≠ 0 := (cayley_re_pos hw).1
  by_cases hz1 : z0 = 1
  · subst hz1
    have hD : D = (2 * τ : ℂ) * (1 - w) := by
      dsimp only [D]
      ring
    have hN : N = (2 * τ : ℂ) * (1 - w) := by
      dsimp only [N]
      ring
    have h2τ : (2 * τ : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * τ : ℝ) ≠ 0 by linarith)
    have hDne : D ≠ 0 := by
      rw [hD]
      exact mul_ne_zero h2τ h1w
    refine ⟨hDne, ?_⟩
    rw [show N / D = 1 by rw [hN, hD, div_self (mul_ne_zero h2τ h1w)]]
    simp
  · have h1z : 1 - z0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    let u : ℂ := (1 + w) / (1 - w) + (2 * (τ : ℂ)) * ((1 + z0) / (1 - z0))
    have hu_re : 0 < u.re := by
      have h1 := (cayley_re_pos hw).2
      have h2 := cayley_re_nonneg hz0 hz1
      have hre : u.re = ((1 + w) / (1 - w)).re + (2 * τ) * ((1 + z0) / (1 - z0)).re := by
        dsimp only [u]
        rw [Complex.add_re]
        have hmul : ((2 * (τ : ℂ)) * ((1 + z0) / (1 - z0))).re =
            (2 * τ) * ((1 + z0) / (1 - z0)).re := by
          have : (2 * (τ : ℂ)) = ((2 * τ : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]
        rw [hmul]
      rw [hre]
      nlinarith
    rcases cayley_inv_bound hu_re with ⟨hu1, hubd⟩
    have hD_eq : D = ((1 - z0) * (1 - w) / 2) * (u + 1) := by
      dsimp only [D, u]
      field_simp [h1w, h1z]
      ring
    have hN_eq : N = ((1 - z0) * (1 - w) / 2) * (u - 1) := by
      dsimp only [N, u]
      field_simp [h1w, h1z]
      ring
    have hfac : ((1 - z0) * (1 - w) / 2 : ℂ) ≠ 0 := by
      apply div_ne_zero (mul_ne_zero h1z h1w)
      norm_num
    have hDne : D ≠ 0 := by
      rw [hD_eq]
      exact mul_ne_zero hfac hu1
    refine ⟨hDne, ?_⟩
    have hquot : N / D = (u - 1) / (u + 1) := by
      rw [hN_eq, hD_eq, mul_div_mul_left _ _ hfac]
    rw [hquot]
    exact hubd

theorem main_proof : ∀ (n : ℕ) (f : EuclideanSpace ℂ (Fin (n + 2)) → ℂ),
    AnalyticOnNhd ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ (K : Set (EuclideanSpace ℂ (Fin (n + 2)))),
      IsCompact K → K ⊆ Metric.ball 0 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ (g : EuclideanSpace ℂ (Fin (n + 2)) → ℂ) (L : NNReal),
          AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
          LipschitzOnWith L g (Metric.closedBall 0 1) ∧
          (∀ z ∈ Metric.closedBall 0 1, ‖g z‖ ≤ 1) ∧
          g (PiLp.single 2 0 1) = 1 ∧
          ∀ z ∈ K, ‖g z - f z‖ < ε := by
  intro n f hf hfb K hK hKsub ε hε
  let E := EuclideanSpace ℂ (Fin (n + 2))
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨fun _ => 1, 0, analyticOnNhd_const, (LipschitzWith.const (1 : ℂ)).lipschitzOnWith, ?_, rfl, ?_⟩
    · intro z _
      simp
    · intro z hz
      exact False.elim hz
  · rcases hK.exists_isMaxOn hKne continuous_norm.continuousOn with ⟨zmax, hzmaxK, hzmax⟩
    let r : ℝ := ‖zmax‖
    have hr0 : 0 ≤ r := norm_nonneg zmax
    have hr1 : r < 1 := by
      have := hKsub hzmaxK
      simpa [Metric.mem_ball, dist_zero_right, r] using this
    have hK_r : ∀ z ∈ K, ‖z‖ ≤ r := fun z hz => hzmax hz
    let R : ℝ := (1 + r) / 2
    have hR1 : R < 1 := by dsimp only [R]; linarith
    have hrR : r ≤ R := by dsimp only [R]; linarith
    have hBRsub : Metric.closedBall (0 : E) R ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball hR1
    have huc : UniformContinuousOn f (Metric.closedBall (0 : E) R) :=
      (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous (hf.continuousOn.mono hBRsub)
    rcases Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith) with ⟨η, hηpos, hη⟩
    let s : ℝ := 1 - min (1 / 2) (η / 2)
    have hs_pos : 0 < s := by
      have : min (1 / 2 : ℝ) (η / 2) ≤ 1 / 2 := min_le_left _ _
      dsimp only [s]
      linarith
    have hs_lt1 : s < 1 := by
      have : 0 < min (1 / 2 : ℝ) (η / 2) := lt_min (by norm_num) (by linarith)
      dsimp only [s]
      linarith
    have h1ms_lt : 1 - s < η := by
      have : min (1 / 2 : ℝ) (η / 2) ≤ η / 2 := min_le_right _ _
      dsimp only [s]
      linarith
    let δ : ℝ := min (1 / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_lt_eps : δ < ε / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let h : E → ℂ := fun z => ((1 - δ : ℝ) : ℂ) * f ((s : ℂ) • z)
    have h_ball : ∀ z ∈ Metric.ball (0 : E) s⁻¹, (s : ℂ) • z ∈ Metric.ball (0 : E) 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have := mul_lt_mul_of_pos_left hz hs_pos
      rwa [mul_inv_cancel₀ hs_pos.ne'] at this
    have hh_an : AnalyticOnNhd ℂ h (Metric.ball (0 : E) s⁻¹) := by
      have hscale : AnalyticOnNhd ℂ (fun z : E => (s : ℂ) • z) (Metric.ball (0 : E) s⁻¹) :=
        ((s : ℂ) • ContinuousLinearMap.id ℂ E).analyticOnNhd _
      have hcomp : AnalyticOnNhd ℂ (fun z : E => f ((s : ℂ) • z)) (Metric.ball (0 : E) s⁻¹) :=
        hf.comp hscale h_ball
      exact analyticOnNhd_const.mul hcomp
    have hh_bd : ∀ z ∈ Metric.closedBall (0 : E) 1, ‖h z‖ ≤ 1 - δ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hsz : (s : ℂ) • z ∈ Metric.ball (0 : E) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le]
        nlinarith
      dsimp only [h]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hfz := hfb _ hsz
      nlinarith
    have hh_approx : ∀ z ∈ K, ‖h z - f z‖ < ε / 2 := by
      intro z hzK
      have hz_r : ‖z‖ ≤ r := hK_r z hzK
      have hz_BR : z ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hsz_BR : (s : ℂ) • z ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le]
        nlinarith
      have hdist : dist ((s : ℂ) • z) z < η := by
        rw [dist_eq_norm]
        have hsub : (s : ℂ) • z - z = (((s - 1 : ℝ) : ℂ)) • z := by
          rw [show (((s - 1 : ℝ) : ℂ)) = (s : ℂ) - 1 by push_cast; ring, sub_smul, one_smul]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]
        nlinarith [norm_nonneg z]
      have h1 : ‖f ((s : ℂ) • z) - f z‖ < ε / 4 := by
        simpa [dist_eq_norm] using hη _ hsz_BR _ hz_BR hdist
      have h2 : ‖f z‖ ≤ 1 := hfb z (hKsub hzK)
      have hrew : h z - f z =
          ((1 - δ : ℝ) : ℂ) * (f ((s : ℂ) • z) - f z) - ((δ : ℝ) : ℂ) * f z := by
        dsimp only [h]
        push_cast
        ring
      rw [hrew]
      calc ‖((1 - δ : ℝ) : ℂ) * (f ((s : ℂ) • z) - f z) - ((δ : ℝ) : ℂ) * f z‖
          ≤ ‖((1 - δ : ℝ) : ℂ) * (f ((s : ℂ) • z) - f z)‖ + ‖((δ : ℝ) : ℂ) * f z‖ :=
            norm_sub_le _ _
        _ = (1 - δ) * ‖f ((s : ℂ) • z) - f z‖ + δ * ‖f z‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hδ_pos.le]
        _ < 1 * (ε / 4) + (ε / 4) * 1 := by
            have ha : (1 - δ) * ‖f ((s : ℂ) • z) - f z‖ < 1 * (ε / 4) := by
              nlinarith [norm_nonneg (f ((s : ℂ) • z) - f z)]
            have hb : δ * ‖f z‖ < (ε / 4) * 1 := by
              nlinarith [norm_nonneg (f z)]
            linarith
        _ = ε / 2 := by ring
    let τ : ℝ := min ((1 - r) / 8) ((1 - r) * ε / 64)
    have hτ_pos : 0 < τ := lt_min (by linarith) (by positivity)
    have hτ_1 : τ ≤ (1 - r) / 8 := min_le_left _ _
    have hτ_2 : τ ≤ (1 - r) * ε / 64 := min_le_right _ _
    let coord0 : E →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin (n + 2))
    let D : E → ℂ := fun z => (1 - coord0 z) + (τ : ℂ) * (1 + coord0 z) * (1 - h z)
    let N : E → ℂ := fun z => (1 - coord0 z) * h z + (τ : ℂ) * (1 + coord0 z) * (1 - h z)
    let g : E → ℂ := fun z => N z / D z
    have hD_an : AnalyticOnNhd ℂ D (Metric.ball (0 : E) s⁻¹) :=
      (analyticOnNhd_const.sub (coord0.analyticOnNhd _)).add
        ((analyticOnNhd_const.mul (analyticOnNhd_const.add (coord0.analyticOnNhd _))).mul
          (analyticOnNhd_const.sub hh_an))
    have hN_an : AnalyticOnNhd ℂ N (Metric.ball (0 : E) s⁻¹) :=
      ((analyticOnNhd_const.sub (coord0.analyticOnNhd _)).mul hh_an).add
        ((analyticOnNhd_const.mul (analyticOnNhd_const.add (coord0.analyticOnNhd _))).mul
          (analyticOnNhd_const.sub hh_an))
    have hD_ne_cb : ∀ z ∈ Metric.closedBall (0 : E) 1, D z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      have hz0 : ‖coord0 z‖ ≤ 1 := by
        have h1 : ‖z.ofLp 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        change ‖z.ofLp 0‖ ≤ 1
        exact h1.trans hz
      have hhz : ‖h z‖ < 1 := lt_of_le_of_lt (hh_bd z hz) (by linarith)
      exact cayley_denom_and_norm hz0 hhz hτ_pos
    let U : Set E := Metric.ball (0 : E) s⁻¹ ∩ D ⁻¹' {0}ᶜ
    have hU_open : IsOpen U :=
      hD_an.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    have h1_lt_sinv : (1 : ℝ) < s⁻¹ := one_lt_inv₀ hs_pos |>.mpr hs_lt1
    have hcb_sub_U : Metric.closedBall (0 : E) 1 ⊆ U := by
      intro z hz
      refine ⟨Metric.closedBall_subset_ball h1_lt_sinv hz, ?_⟩
      exact (hD_ne_cb z hz).1
    have hg_an_U : AnalyticOnNhd ℂ g U :=
      (hN_an.mono Set.inter_subset_left).div (hD_an.mono Set.inter_subset_left)
        (fun z hz => hz.2)
    have hg_an_ball : AnalyticOnNhd ℂ g (Metric.ball (0 : E) 1) :=
      hg_an_U.mono (Metric.ball_subset_closedBall.trans hcb_sub_U)
    have hg_c1 : ContDiffOn ℝ 1 g U :=
      ((hg_an_U.contDiffOn hU_open.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
    have hderiv_cont : ContinuousOn (fderiv ℝ g) (Metric.closedBall (0 : E) 1) :=
      (hg_c1.continuousOn_fderiv_of_isOpen hU_open (le_refl 1)).mono hcb_sub_U
    rcases (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hderiv_cont with ⟨C, hC⟩
    let L : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hg_lip : LipschitzOnWith L g (Metric.closedBall (0 : E) 1) := by
      refine (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_
      · intro z hz
        exact (hg_c1.differentiableOn one_ne_zero z (hcb_sub_U hz)).differentiableAt
          (hU_open.mem_nhds (hcb_sub_U hz))
      · intro z hz
        change ‖fderiv ℝ g z‖ ≤ max C 0
        exact (hC z hz).trans (le_max_left C 0)
    have hg_e0 : g (PiLp.single 2 0 1) = 1 := by
      have he0_cb : (PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E) ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
        simp
      have hcoord : coord0 (PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E) = 1 := by
        change ((PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E).ofLp 0) = 1
        simp
      have hDne : D (PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E) ≠ 0 := (hD_ne_cb _ he0_cb).1
      have hNeqD : N (PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E) =
          D (PiLp.single 2 (0 : Fin (n + 2)) (1 : ℂ) : E) := by
        dsimp only [N, D]
        rw [hcoord]
        ring
      dsimp only [g]
      rw [hNeqD, div_self hDne]
    have hg_approx : ∀ z ∈ K, ‖g z - f z‖ < ε := by
      intro z hzK
      have hz_cb : z ∈ Metric.closedBall (0 : E) 1 :=
        Metric.ball_subset_closedBall (hKsub hzK)
      have hDne : D z ≠ 0 := (hD_ne_cb z hz_cb).1
      have hdiff : g z - h z = (τ : ℂ) * (1 + coord0 z) * (1 - h z) ^ 2 / D z := by
        have hDne' : (1 - coord0 z) + (τ : ℂ) * (1 + coord0 z) * (1 - h z) ≠ 0 := hDne
        dsimp only [g, N, D]
        field_simp [hDne']
        ring
      have hz0_r : ‖coord0 z‖ ≤ r := by
        have h1 : ‖z.ofLp 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
        change ‖z.ofLp 0‖ ≤ r
        exact h1.trans (hK_r z hzK)
      have h1mz : 1 - r ≤ ‖1 - coord0 z‖ := by
        have htri : ‖(1 : ℂ)‖ - ‖coord0 z‖ ≤ ‖(1 : ℂ) - coord0 z‖ := norm_sub_norm_le 1 (coord0 z)
        rw [norm_one] at htri
        linarith
      have h1pz : ‖1 + coord0 z‖ ≤ 2 := by
        calc ‖(1 : ℂ) + coord0 z‖ ≤ ‖(1 : ℂ)‖ + ‖coord0 z‖ := norm_add_le _ _
          _ = 1 + ‖coord0 z‖ := by rw [norm_one]
          _ ≤ 2 := by linarith
      have h1mh : ‖1 - h z‖ ≤ 2 := by
        have hhz : ‖h z‖ ≤ 1 := (hh_bd z hz_cb).trans (by linarith)
        calc ‖(1 : ℂ) - h z‖ ≤ ‖(1 : ℂ)‖ + ‖h z‖ := norm_sub_le _ _
          _ = 1 + ‖h z‖ := by rw [norm_one]
          _ ≤ 2 := by linarith
      have hD_lb : (1 - r) / 2 ≤ ‖D z‖ := by
        have hpert : ‖(τ : ℂ) * (1 + coord0 z) * (1 - h z)‖ ≤ 4 * τ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
          calc τ * ‖1 + coord0 z‖ * ‖1 - h z‖ ≤ τ * 2 * 2 := by gcongr
            _ = 4 * τ := by ring
        have htri : ‖1 - coord0 z‖ - ‖(τ : ℂ) * (1 + coord0 z) * (1 - h z)‖ ≤ ‖D z‖ := by
          dsimp only [D]
          have := norm_sub_norm_le (1 - coord0 z) (-((τ : ℂ) * (1 + coord0 z) * (1 - h z)))
          simpa [sub_neg_eq_add, norm_neg] using this
        linarith
      have hgh : ‖g z - h z‖ < ε / 2 := by
        rw [hdiff, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hτ_pos.le]
        have hnum_ub : τ * ‖1 + coord0 z‖ * ‖1 - h z‖ ^ 2 ≤ 8 * τ := by
          have hsq : ‖1 - h z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - h z)]
          calc τ * ‖1 + coord0 z‖ * ‖1 - h z‖ ^ 2 ≤ τ * 2 * 4 := by gcongr
            _ = 8 * τ := by ring
        have hdiv_le : τ * ‖1 + coord0 z‖ * ‖1 - h z‖ ^ 2 / ‖D z‖ ≤ (8 * τ) / ((1 - r) / 2) :=
          div_le_div₀ (by positivity) hnum_ub (by linarith) hD_lb
        have hbd2 : (8 * τ) / ((1 - r) / 2) ≤ ε / 4 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
      have hhf := hh_approx z hzK
      calc ‖g z - f z‖ = ‖(g z - h z) + (h z - f z)‖ := by ring_nf
        _ ≤ ‖g z - h z‖ + ‖h z - f z‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hgh hhf
        _ = ε := by ring
    exact ⟨g, L, hg_an_ball, hg_lip, fun z hz => (hD_ne_cb z hz).2, hg_e0, hg_approx⟩

end OMA.Mo447614Proof

theorem OMA.solution : type_of% @OMA.S_mo_447614.main :=
  OMA.Mo447614Proof.main_proof
