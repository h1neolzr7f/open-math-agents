import OMAStatements.S_mo_52762

open Filter Topology Set Real

namespace OMA_mo_52762

noncomputable section

private def s (y : Fin 2 → ℝ) : ℝ :=
  (y 0) ^ 2 + (y 1) ^ 2

private def denom (u : ℝ) : ℝ :=
  2 * u ^ 2 - 2 * u + 1

private lemma denom_pos (u : ℝ) : 0 < denom u := by
  unfold denom
  nlinarith [sq_nonneg (u - 1 / 2)]

private def a (u : ℝ) : ℝ :=
  -(u * (u - 1) ^ 2) / (2 * denom u)

private def b (u : ℝ) : ℝ :=
  u ^ 2 * (u - 1)

private def f (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a (s y) * y 0 - b (s y) * y 1, a (s y) * y 1 + b (s y) * y 0]

private def V (y : Fin 2 → ℝ) : ℝ :=
  s y

private def st (t : ℝ) : ℝ :=
  (t + 3 + Real.sqrt ((t + 1) ^ 2 + 4)) / (2 * (t + 1))

private def rt (t : ℝ) : ℝ :=
  Real.sqrt (st t)

private def θt (t : ℝ) : ℝ :=
  -(st t) ^ 2 - Real.log (st t - 1)

private def xt (t : ℝ) : Fin 2 → ℝ :=
  ![rt t * Real.cos (θt t), rt t * Real.sin (θt t)]

private lemma contDiff_s : ContDiff ℝ 1 s := by
  unfold s
  exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)

private lemma contDiff_a : ContDiff ℝ 1 a := by
  unfold a denom
  refine ContDiff.div ?_ ?_ (fun u => ne_of_gt (mul_pos two_pos (denom_pos u)))
  · exact (contDiff_id.mul ((contDiff_id.sub contDiff_const).pow 2)).neg
  · exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).add
        contDiff_const)

private lemma contDiff_b : ContDiff ℝ 1 b := by
  unfold b
  exact (contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)

private lemma contDiff_f : ContDiff ℝ 1 f := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun y : Fin 2 → ℝ => a (s y) * y 0 - b (s y) * y 1)
    exact ((contDiff_a.comp contDiff_s).mul (contDiff_apply ℝ ℝ (0 : Fin 2))).sub
      ((contDiff_b.comp contDiff_s).mul (contDiff_apply ℝ ℝ (1 : Fin 2)))
  · change ContDiff ℝ 1 (fun y : Fin 2 → ℝ => a (s y) * y 1 + b (s y) * y 0)
    exact ((contDiff_a.comp contDiff_s).mul (contDiff_apply ℝ ℝ (1 : Fin 2))).add
      ((contDiff_b.comp contDiff_s).mul (contDiff_apply ℝ ℝ (0 : Fin 2)))

private lemma f_eq_zero_of_s_eq_one {y : Fin 2 → ℝ} (hy : s y = 1) : f y = 0 := by
  ext i
  fin_cases i <;> simp [f, a, b, hy]

private lemma f_zero : f 0 = 0 := by
  ext i
  fin_cases i <;> simp [f]

private lemma exists_two_equilibria : ∃ p q, p ≠ q ∧ f p = 0 ∧ f q = 0 := by
  refine ⟨0, ![1, 0], ?_, f_zero, f_eq_zero_of_s_eq_one (by simp [s])⟩
  intro h
  have h0 : (0 : Fin 2 → ℝ) 0 = (![1, 0] : Fin 2 → ℝ) 0 := congrFun h 0
  simp at h0

private lemma hasFDerivAt_V (y : Fin 2 → ℝ) :
    HasFDerivAt V
      ((2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
       (2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) y := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => (z 0) ^ 2)
      ((2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) y := by
    simpa [pow_one] using ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).pow 2
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => (z 1) ^ 2)
      ((2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) y := by
    simpa [pow_one] using ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)).pow 2
  exact h0.add h1

private lemma fderiv_V_apply_f (y : Fin 2 → ℝ) :
    fderiv ℝ V y (f y) = -((s y) ^ 2 * (s y - 1) ^ 2) / denom (s y) := by
  rw [(hasFDerivAt_V y).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hd : denom (s y) ≠ 0 := ne_of_gt (denom_pos (s y))
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
  have hsy : s y = (y 0) ^ 2 + (y 1) ^ 2 := rfl
  field_simp [hd]
  rw [hsy]
  ring

private lemma fderiv_V_nonpos (y : Fin 2 → ℝ) : fderiv ℝ V y (f y) ≤ 0 := by
  rw [fderiv_V_apply_f]
  have hd : 0 < denom (s y) := denom_pos (s y)
  have hnum : 0 ≤ (s y) ^ 2 * (s y - 1) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (le_of_lt hd)

private lemma f_eq_zero_of_fderiv_V_eq_zero (y : Fin 2 → ℝ) (h : fderiv ℝ V y (f y) = 0) :
    f y = 0 := by
  rw [fderiv_V_apply_f] at h
  have hd : denom (s y) ≠ 0 := ne_of_gt (denom_pos (s y))
  have hnum : (s y) ^ 2 * (s y - 1) ^ 2 = 0 := by
    have := (div_eq_zero_iff.mp h).resolve_right hd
    linarith
  rcases mul_eq_zero.mp hnum with hs0 | hs1
  · have hsy0 : s y = 0 := sq_eq_zero_iff.mp hs0
    have hy0 : y 0 = 0 := by
      unfold s at hsy0
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy1 : y 1 = 0 := by
      unfold s at hsy0
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy : y = 0 := by
      ext i
      fin_cases i <;> simp [hy0, hy1]
    rw [hy]
    exact f_zero
  · exact f_eq_zero_of_s_eq_one (sub_eq_zero.mp (sq_eq_zero_iff.mp hs1))

private lemma norm_sq_le_V (y : Fin 2 → ℝ) : ‖y‖ ^ 2 ≤ V y := by
  have hV : 0 ≤ V y := by unfold V s; positivity
  have hle : ‖y‖ ≤ Real.sqrt (V y) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> unfold V s <;> dsimp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  calc
    ‖y‖ ^ 2 ≤ (Real.sqrt (V y)) ^ 2 := by nlinarith [norm_nonneg y, Real.sqrt_nonneg (V y)]
    _ = V y := Real.sq_sqrt hV

private lemma tendsto_V_cocompact : Tendsto V (cocompact (Fin 2 → ℝ)) atTop := by
  have h1 : Tendsto (fun y : Fin 2 → ℝ => ‖y‖ ^ 2) (cocompact (Fin 2 → ℝ)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
  exact tendsto_atTop_mono norm_sq_le_V h1

private lemma st_gt_one {t : ℝ} (ht : -1 < t) : 1 < st t := by
  unfold st
  have hu : 0 < t + 1 := by linarith
  have hw : t + 1 < Real.sqrt ((t + 1) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  rw [one_lt_div (by linarith)]
  linarith

private lemma st_sub_one_le {t : ℝ} (ht : 0 ≤ t) : st t - 1 ≤ 2 / (t + 1) := by
  unfold st
  have hu : 0 < t + 1 := by linarith
  have hw : Real.sqrt ((t + 1) ^ 2 + 4) ≤ t + 3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  have hdiv : (2 / (t + 1) + 1) * (2 * (t + 1)) = 4 + 2 * (t + 1) := by
    field_simp [ne_of_gt hu]
    ring
  linarith

private lemma st_le_three {t : ℝ} (ht : 0 ≤ t) : st t ≤ 3 := by
  have h1 := st_sub_one_le ht
  have h2 : 2 / (t + 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

private lemma st_quad {t : ℝ} (ht : -1 < t) :
    (t + 1) * st t * (st t - 1) = 2 * st t - 1 := by
  unfold st
  have hu : t + 1 ≠ 0 := by linarith
  have hw2 : (Real.sqrt ((t + 1) ^ 2 + 4)) ^ 2 = (t + 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  field_simp [hu]
  nlinarith [hw2]

private lemma hasDerivAt_st {t : ℝ} (ht : -1 < t) :
    HasDerivAt st (-((st t) ^ 2 * (st t - 1) ^ 2) / denom (st t)) t := by
  have hdiff : DifferentiableAt ℝ st t := by
    unfold st
    have h1 : DifferentiableAt ℝ (fun τ => τ + 3) t := differentiableAt_id.add (differentiableAt_const 3)
    have h2 : DifferentiableAt ℝ (fun τ => Real.sqrt ((τ + 1) ^ 2 + 4)) t := by
      have hg : DifferentiableAt ℝ (fun τ => (τ + 1) ^ 2 + 4) t :=
        ((differentiableAt_id.add (differentiableAt_const 1)).pow 2).add (differentiableAt_const 4)
      exact hg.sqrt (by positivity)
    have h3 : DifferentiableAt ℝ (fun τ => 2 * (τ + 1)) t :=
      (differentiableAt_const 2).mul (differentiableAt_id.add (differentiableAt_const 1))
    exact (h1.add h2).div h3 (by linarith)
  set d : ℝ := deriv st t
  have hd : HasDerivAt st d t := hdiff.hasDerivAt
  have heq : (fun τ => (τ + 1) * st τ * (st τ - 1)) =ᶠ[𝓝 t] (fun τ => 2 * st τ - 1) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact st_quad hτ
  have hlhs : HasDerivAt (fun τ => (τ + 1) * st τ * (st τ - 1))
      ((1 * st t + (t + 1) * d) * (st t - 1) + (t + 1) * st t * d) t := by
    have h_u : HasDerivAt (fun τ => τ + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
    have h_us : HasDerivAt (fun τ => (τ + 1) * st τ) (1 * st t + (t + 1) * d) t := h_u.mul hd
    have h_s1 : HasDerivAt (fun τ => st τ - 1) d t := by simpa using hd.sub_const 1
    exact h_us.mul h_s1
  have hrhs : HasDerivAt (fun τ => 2 * st τ - 1) (2 * d) t := by
    simpa using (hd.const_mul 2).sub_const 1
  have hderiv_eq : (1 * st t + (t + 1) * d) * (st t - 1) + (t + 1) * st t * d = 2 * d :=
    (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
  have hq : (t + 1) * st t * (st t - 1) = 2 * st t - 1 := st_quad ht
  have hdenom_ne : denom (st t) ≠ 0 := ne_of_gt (denom_pos (st t))
  have hd_val : d = -((st t) ^ 2 * (st t - 1) ^ 2) / denom (st t) := by
    rw [eq_div_iff hdenom_ne]
    unfold denom
    linear_combination
      (st t * (st t - 1)) * hderiv_eq - (d * (2 * st t - 1)) * hq
  rwa [← hd_val]

private lemma hasDerivAt_rt {t : ℝ} (ht : -1 < t) :
    HasDerivAt rt (a (st t) * rt t) t := by
  have hs_pos : 0 < st t := by linarith [st_gt_one ht]
  have hsqrt : HasDerivAt rt
      ((-((st t) ^ 2 * (st t - 1) ^ 2) / denom (st t)) / (2 * rt t)) t :=
    (hasDerivAt_st ht).sqrt (ne_of_gt hs_pos)
  have hr_pos : 0 < rt t := Real.sqrt_pos.mpr hs_pos
  have hr_sq : (rt t) ^ 2 = st t := Real.sq_sqrt (le_of_lt hs_pos)
  have hdenom_ne : denom (st t) ≠ 0 := ne_of_gt (denom_pos (st t))
  refine hsqrt.congr_deriv ?_
  unfold a
  field_simp [ne_of_gt hr_pos, hdenom_ne]
  rw [hr_sq]
  ring

private lemma hasDerivAt_θt {t : ℝ} (ht : -1 < t) :
    HasDerivAt θt (b (st t)) t := by
  unfold θt
  have hs1 : 0 < st t - 1 := by linarith [st_gt_one ht]
  have h1 : HasDerivAt (fun τ => -(st τ) ^ 2)
      (-(2 * (st t) ^ (2 - 1) * (-((st t) ^ 2 * (st t - 1) ^ 2) / denom (st t)))) t :=
    ((hasDerivAt_st ht).pow 2).neg
  have h2 : HasDerivAt (fun τ => Real.log (st τ - 1))
      ((-((st t) ^ 2 * (st t - 1) ^ 2) / denom (st t)) / (st t - 1)) t :=
    ((hasDerivAt_st ht).sub_const 1).log (ne_of_gt hs1)
  have hsub := h1.sub h2
  have hdenom_ne : denom (st t) ≠ 0 := ne_of_gt (denom_pos (st t))
  refine hsub.congr_deriv ?_
  field_simp [ne_of_gt hs1, hdenom_ne]
  unfold b denom
  ring

private lemma s_xt {t : ℝ} (ht : -1 < t) : s (xt t) = st t := by
  have hs_pos : 0 ≤ st t := by linarith [st_gt_one ht]
  unfold s xt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (rt t * Real.cos (θt t)) ^ 2 + (rt t * Real.sin (θt t)) ^ 2
        = (rt t) ^ 2 * (Real.cos (θt t) ^ 2 + Real.sin (θt t) ^ 2) := by ring
    _ = (rt t) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = st t := by rw [mul_one, rt, Real.sq_sqrt hs_pos]

private lemma hasDerivAt_xt {t : ℝ} (ht : -1 < t) :
    HasDerivAt xt (f (xt t)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hr := hasDerivAt_rt ht
  have hθ := hasDerivAt_θt ht
  have hcos : HasDerivAt (fun τ => Real.cos (θt τ)) (-Real.sin (θt t) * b (st t)) t :=
    (Real.hasDerivAt_cos (θt t)).comp t hθ
  have hsin : HasDerivAt (fun τ => Real.sin (θt τ)) (Real.cos (θt t) * b (st t)) t :=
    (Real.hasDerivAt_sin (θt t)).comp t hθ
  fin_cases i
  · change HasDerivAt (fun τ => rt τ * Real.cos (θt τ)) (f (xt t) 0) t
    refine (hr.mul hcos).congr_deriv ?_
    simp only [f, s_xt ht, Matrix.cons_val_zero]
    simp only [xt, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change HasDerivAt (fun τ => rt τ * Real.sin (θt τ)) (f (xt t) 1) t
    refine (hr.mul hsin).congr_deriv ?_
    simp only [f, s_xt ht, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [xt, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma θt_ge_log {t : ℝ} (ht : 0 ≤ t) :
    Real.log ((t + 1) / 2) - 9 ≤ θt t := by
  have hs1 : 0 < st t - 1 := by linarith [st_gt_one (by linarith : -1 < t)]
  have hs3 : st t ≤ 3 := st_le_three ht
  have hs_pos : 0 < st t := by linarith
  have hsq : (st t) ^ 2 ≤ 9 := by nlinarith
  have hsub : st t - 1 ≤ 2 / (t + 1) := st_sub_one_le ht
  have hlog : Real.log (st t - 1) ≤ Real.log (2 / (t + 1)) :=
    Real.log_le_log hs1 hsub
  have hlog_inv : -Real.log (2 / (t + 1)) = Real.log ((t + 1) / 2) := by
    rw [Real.log_div (by norm_num) (by linarith), Real.log_div (by linarith) (by norm_num)]
    ring
  unfold θt
  linarith

private lemma not_converges : ¬ ∃ p, f p = 0 ∧ Tendsto xt atTop (𝓝 p) := by
  rintro ⟨p, _, hlim⟩
  have hlim0 : Tendsto (fun t => xt t 0) atTop (𝓝 (p 0)) :=
    ((continuous_apply (0 : Fin 2)).tendsto p).comp hlim
  rw [Metric.tendsto_atTop] at hlim0
  obtain ⟨T₀, hT₀⟩ := hlim0 1 one_pos
  set T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hT_ge : T₀ ≤ T := le_max_left T₀ 0
  obtain ⟨k, hk⟩ := exists_nat_gt (θt T / (2 * Real.pi))
  set y₁ : ℝ := (k : ℝ) * (2 * Real.pi)
  set y₂ : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hy₁_ge : θt T ≤ y₁ := by
    have := (div_lt_iff₀ h2pi).mp hk
    linarith
  have hy₂_ge : y₁ ≤ y₂ := by linarith [Real.pi_pos]
  set t_hi : ℝ := max T (2 * Real.exp (y₂ + 9))
  have hT_le_hi : T ≤ t_hi := le_max_left _ _
  have hhi_nonneg : 0 ≤ t_hi := le_trans hT_nonneg hT_le_hi
  have hy₂_le_hi : y₂ ≤ θt t_hi := by
    have h1 : 2 * Real.exp (y₂ + 9) ≤ t_hi := le_max_right _ _
    have h2 : Real.exp (y₂ + 9) < (t_hi + 1) / 2 := by linarith
    have h3 : y₂ + 9 < Real.log ((t_hi + 1) / 2) := by
      calc
        y₂ + 9 = Real.log (Real.exp (y₂ + 9)) := (Real.log_exp _).symm
        _ < Real.log ((t_hi + 1) / 2) := Real.log_lt_log (Real.exp_pos _) h2
    linarith [θt_ge_log hhi_nonneg]
  have hθ_cont : ContinuousOn θt (Set.Icc T t_hi) := by
    intro τ hτ
    exact ((hasDerivAt_θt (by linarith [hτ.1])).continuousAt).continuousWithinAt
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
    intermediate_value_Icc hT_le_hi hθ_cont ⟨hy₁_ge, le_trans hy₂_ge hy₂_le_hi⟩
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ :=
    intermediate_value_Icc hT_le_hi hθ_cont ⟨le_trans hy₁_ge hy₂_ge, hy₂_le_hi⟩
  have hr₁ : 1 < rt t₁ := by
    unfold rt
    rw [Real.lt_sqrt zero_le_one]
    linarith [st_gt_one (by linarith [ht₁_mem.1] : -1 < t₁)]
  have hr₂ : 1 < rt t₂ := by
    unfold rt
    rw [Real.lt_sqrt zero_le_one]
    linarith [st_gt_one (by linarith [ht₂_mem.1] : -1 < t₂)]
  have hx₁ : 1 < xt t₁ 0 := by
    simp only [xt, Matrix.cons_val_zero, ht₁_eq, y₁, Real.cos_nat_mul_two_pi, mul_one]
    exact hr₁
  have hx₂ : xt t₂ 0 < -1 := by
    simp only [xt, Matrix.cons_val_zero, ht₂_eq, y₂, Real.cos_add_pi,
      Real.cos_nat_mul_two_pi, mul_neg, mul_one]
    linarith
  have hd₁ : |xt t₁ 0 - p 0| < 1 := by
    simpa [Real.dist_eq] using hT₀ t₁ (le_trans hT_ge ht₁_mem.1)
  have hd₂ : |xt t₂ 0 - p 0| < 1 := by
    simpa [Real.dist_eq] using hT₀ t₂ (le_trans hT_ge ht₂_mem.1)
  linarith [(abs_lt.mp hd₁).1, (abs_lt.mp hd₁).2, (abs_lt.mp hd₂).1, (abs_lt.mp hd₂).2]

end

end OMA_mo_52762

theorem OMA.solution : type_of% @OMA.S_mo_52762.main := by
  refine ⟨2, OMA_mo_52762.f, OMA_mo_52762.V, OMA_mo_52762.xt,
    OMA_mo_52762.contDiff_f,
    OMA_mo_52762.exists_two_equilibria,
    OMA_mo_52762.contDiff_s,
    OMA_mo_52762.fderiv_V_nonpos,
    OMA_mo_52762.f_eq_zero_of_fderiv_V_eq_zero,
    OMA_mo_52762.tendsto_V_cocompact,
    fun t ht => (OMA_mo_52762.hasDerivAt_xt (by linarith)).hasDerivWithinAt,
    OMA_mo_52762.not_converges⟩
