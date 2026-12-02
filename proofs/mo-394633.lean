import OMAStatements.S_mo_394633

-- Problem: Uniform bound on a family of hypergeometric functions (MathOverflow 394633)
-- Credit: @h1neolzr7f

namespace OMA.Mo394633Proof

open scoped BigOperators
open scoped BigOperators Nat
open Real Complex MeasureTheory Filter Topology intervalIntegral OMA.S_mo_394633

/-! ### Section 1: Integral Representation of A a n k t -/

private lemma descPochhammer_smeval_eq_ascPochhammer (α : ℂ) (p : ℕ) :
    (descPochhammer ℤ p).smeval (α + (p : ℂ) - 1) = (ascPochhammer ℂ p).eval α := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hrec : descPochhammer ℤ (p + 1) =
        Polynomial.X * (descPochhammer ℤ p).comp (Polynomial.X - 1) := by
      simpa using descPochhammer_succ_left ℤ p
    rw [hrec, Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_comp]
    push_cast
    have hsub : α + ((p : ℂ) + 1) - 1 = α + (p : ℂ) := by ring
    rw [hsub]
    have hX1 : (Polynomial.X - 1 : Polynomial ℤ).smeval (α + (p : ℂ)) = α + (p : ℂ) - 1 := by
      simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
    rw [hX1, ih, ascPochhammer_succ_eval]
    ring

private lemma choose_add_sub_one_eq_ascPochhammer (α : ℂ) (p : ℕ) :
    Ring.choose (α + (p : ℂ) - 1) p = ((p ! : ℂ)⁻¹) * (ascPochhammer ℂ p).eval α := by
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_ascPochhammer]
  simp [smul_eq_mul]

private lemma hasSum_one_div_one_sub_cpow (α z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun p : ℕ => ((p ! : ℂ)⁻¹) * (ascPochhammer ℂ p).eval α * z ^ p)
      (1 / (1 - z) ^ α) := by
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hz
  have hsum := hfps.hasSum hz'
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
  refine hsum.congr_fun fun p => ?_
  rw [choose_add_sub_one_eq_ascPochhammer]

private lemma summable_norm_binom_coeff (α : ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun p : ℕ => ‖((p ! : ℂ)⁻¹) * (ascPochhammer ℂ p).eval α * (s : ℂ) ^ p‖) := by
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  have hrad : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n).radius :=
    hfps.r_le
  have hs_mem : (s : ℂ) ∈ Metric.eball (0 : ℂ)
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] using hs1)
  have hsumm := FormalMultilinearSeries.summable_norm_apply
    (p := FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n) hs_mem
  refine hsumm.congr fun p => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_add_sub_one_eq_ascPochhammer]

private lemma integral_exp_int_mul (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · have hmC : (Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hm)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ))) θ := h1.cexp
      have h3 := h2.div_const (Complex.I * (m : ℂ))
      rwa [mul_div_cancel_right₀ _ hmC] at h3
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp ((continuous_const).mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, ← sub_div]
    suffices h : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) by
      rw [h, sub_self, zero_div]
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    have hexp : Complex.I * (m : ℂ) * (Real.pi : ℂ) - Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

private lemma ascPochhammer_eval_add_nat (x : ℂ) (k q : ℕ) :
    (ascPochhammer ℂ (q + k)).eval x =
      (ascPochhammer ℂ k).eval x * (ascPochhammer ℂ q).eval (x + k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : q + 1 + k = (q + k) + 1 := by omega
    rw [h1, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_one_add_nat (k q : ℕ) :
    (ascPochhammer ℂ q).eval (1 + (k : ℂ)) = (((q + k)! : ℂ) / (k ! : ℂ)) := by
  induction q with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ q ih =>
    rw [ascPochhammer_succ_eval, ih]
    have h1 : q + 1 + k = (q + k) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    push_cast
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    field_simp [hk]
    ring

private lemma hasSum_integrand_prod (a : ℂ) (n : ℤ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (θ : ℝ) :
    HasSum (fun x : ℕ × ℕ =>
      (((x.1 ! : ℂ)⁻¹) * (ascPochhammer ℂ x.1).eval (a + n) * (s : ℂ) ^ x.1) *
      (((x.2 ! : ℂ)⁻¹) * (ascPochhammer ℂ x.2).eval (a - n) * (s : ℂ) ^ x.2) *
      Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
      ((1 / (1 - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a + (n : ℂ))) *
       (1 / (1 - (s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ (a - (n : ℂ))) *
       Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
  have hz1 : ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hs1
  have hz2 : ‖(s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hs1
  have h1 := hasSum_one_div_one_sub_cpow (a + n) ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) hz1
  have h2 := hasSum_one_div_one_sub_cpow (a - n) ((s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) hz2
  have h1_abs : Summable (fun p => ‖((p ! : ℂ)⁻¹) * (ascPochhammer ℂ p).eval (a + n) *
      ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ p‖) := by
    refine (summable_norm_binom_coeff (a + n) hs0 hs1).congr fun p => ?_
    simp only [mul_pow, norm_mul, norm_pow]
    have : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [this, one_pow, mul_one]
  have h2_abs : Summable (fun q => ‖((q ! : ℂ)⁻¹) * (ascPochhammer ℂ q).eval (a - n) *
      ((s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ q‖) := by
    refine (summable_norm_binom_coeff (a - n) hs0 hs1).congr fun q => ?_
    simp only [mul_pow, norm_mul, norm_pow]
    have : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
      have h' : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h', Complex.norm_exp_ofReal_mul_I]
    rw [this, one_pow, mul_one]
  have hprod_abs : Summable (fun x : ℕ × ℕ =>
      (((x.1 ! : ℂ)⁻¹) * (ascPochhammer ℂ x.1).eval (a + n) *
        ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ x.1) *
      (((x.2 ! : ℂ)⁻¹) * (ascPochhammer ℂ x.2).eval (a - n) *
        ((s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ x.2)) :=
    (Summable.mul_of_nonneg h1_abs h2_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun x => by simp)
  have hmul := (h1.mul h2 hprod_abs).mul_right (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
  refine hmul.congr_fun fun x => ?_
  have harg : (x.1 : ℂ) * (Complex.I * (θ : ℂ)) + (x.2 : ℂ) * (-Complex.I * (θ : ℂ)) +
      -Complex.I * (k : ℂ) * (θ : ℂ) =
      Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) := by
    push_cast; ring
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← harg,
    Complex.exp_add, Complex.exp_add]
  ring

private lemma term_A_eq (a : ℂ) (n : ℤ) (k : ℕ) {t : ℝ} (ht0 : 0 < t) (q : ℕ) :
    (((q + k)! : ℂ)⁻¹ * (ascPochhammer ℂ (q + k)).eval (a + n) * (Real.sqrt t : ℂ) ^ (q + k)) *
      ((q ! : ℂ)⁻¹ * (ascPochhammer ℂ q).eval (a - n) * (Real.sqrt t : ℂ) ^ q) =
      ((Real.sqrt t : ℂ) ^ k / (k ! : ℂ)) * (ascPochhammer ℂ k).eval (a + n) *
        (((q ! : ℂ)⁻¹ * (ascPochhammer ℂ q).eval (a - n) *
          (ascPochhammer ℂ q).eval (a + n + k) *
          ((ascPochhammer ℂ q).eval (1 + (k : ℂ)))⁻¹) • (t : ℂ) ^ q) := by
  simp only [smul_eq_mul]
  rw [ascPochhammer_eval_add_nat, ascPochhammer_one_add_nat, pow_add, inv_div]
  have hs2 : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht0.le
  have hpow : (Real.sqrt t : ℂ) ^ q * (Real.sqrt t : ℂ) ^ q = (t : ℂ) ^ q := by
    rw [← mul_pow, ← sq, hs2]
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hfac : ((k ! : ℂ)⁻¹) * ((k ! : ℂ) / ((q + k)! : ℂ)) = ((q + k)! : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [← hpow, div_eq_mul_inv]
  linear_combination
    (ascPochhammer ℂ k).eval (a + ↑n) * (ascPochhammer ℂ q).eval (a + ↑n + ↑k) *
      (Real.sqrt t : ℂ) ^ q * (Real.sqrt t : ℂ) ^ k * ((q ! : ℂ)⁻¹) *
      (ascPochhammer ℂ q).eval (a - ↑n) * (Real.sqrt t : ℂ) ^ q * (-hfac)

private lemma hasSum_integral_diag (a : ℂ) (n : ℤ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun q : ℕ =>
      (((q + k)! : ℂ)⁻¹ * (ascPochhammer ℂ (q + k)).eval (a + n) * (s : ℂ) ^ (q + k)) *
      ((q ! : ℂ)⁻¹ * (ascPochhammer ℂ q).eval (a - n) * (s : ℂ) ^ q))
      (((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi,
          (1 / (1 - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a + (n : ℂ))) *
          (1 / (1 - (s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ (a - (n : ℂ))) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
  let c1 : ℕ → ℂ := fun p => ((p ! : ℂ)⁻¹) * (ascPochhammer ℂ p).eval (a + n) * (s : ℂ) ^ p
  let c2 : ℕ → ℂ := fun q => ((q ! : ℂ)⁻¹) * (ascPochhammer ℂ q).eval (a - n) * (s : ℂ) ^ q
  let F : ℕ × ℕ → ℝ → ℂ := fun x θ =>
    c1 x.1 * c2 x.2 * Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))
  let f : ℝ → ℂ := fun θ =>
    (1 / (1 - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a + (n : ℂ))) *
    (1 / (1 - (s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ (a - (n : ℂ))) *
    Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
  have hsum1 : Summable (fun p => ‖c1 p‖) := summable_norm_binom_coeff (a + n) hs0 hs1
  have hsum2 : Summable (fun q => ‖c2 q‖) := summable_norm_binom_coeff (a - n) hs0 hs1
  have hsum_prod : Summable (fun x : ℕ × ℕ => ‖c1 x.1‖ * ‖c2 x.2‖) :=
    hsum1.mul_of_nonneg hsum2 (fun p => norm_nonneg (c1 p)) (fun q => norm_nonneg (c2 q))
  have hF_norm : ∀ x θ, ‖F x θ‖ ≤ ‖c1 x.1‖ * ‖c2 x.2‖ := by
    intro x θ
    simp only [F, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
      have : Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
          (((((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := fun x =>
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hdom : HasSum (fun x : ℕ × ℕ => ∫ θ in (-Real.pi)..Real.pi, F x θ)
      (∫ θ in (-Real.pi)..Real.pi, f θ) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) (f := f)
      (fun x _ => ‖c1 x.1‖ * ‖c2 x.2‖) hF_meas
      (fun x => Eventually.of_forall fun θ _ => hF_norm x θ)
      (Eventually.of_forall fun _ _ => hsum_prod)
      (intervalIntegrable_const (μ := volume) (c := ∑' x : ℕ × ℕ, ‖c1 x.1‖ * ‖c2 x.2‖))
      (Eventually.of_forall fun θ _ => hasSum_integrand_prod a n k hs0 hs1 θ)
  have hterm : ∀ x : ℕ × ℕ, (∫ θ in (-Real.pi)..Real.pi, F x θ) =
      if x.1 = x.2 + k then (2 * Real.pi : ℂ) * (c1 x.1 * c2 x.2) else 0 := by
    intro x
    change (∫ θ in (-Real.pi)..Real.pi,
      (c1 x.1 * c2 x.2) * Complex.exp (Complex.I * (((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))) = _
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
    have hiff : ((x.1 : ℤ) - (x.2 : ℤ) - (k : ℤ) = 0) ↔ (x.1 = x.2 + k) := by omega
    by_cases hx : x.1 = x.2 + k
    · rw [if_pos (hiff.2 hx), if_pos hx]; ring
    · rw [if_neg (mt hiff.1 hx), if_neg hx, mul_zero]
  have hdom' : HasSum (fun x : ℕ × ℕ => if x.1 = x.2 + k then (2 * Real.pi : ℂ) * (c1 x.1 * c2 x.2) else 0)
      (∫ θ in (-Real.pi)..Real.pi, f θ) :=
    hdom.congr_fun fun x => (hterm x).symm
  have hinj : Function.Injective (fun q : ℕ => (q + k, q)) := fun q1 q2 h => by
    simpa using congrArg Prod.snd h
  have hsupp : ∀ x : ℕ × ℕ, x ∉ Set.range (fun q : ℕ => (q + k, q)) →
      (if x.1 = x.2 + k then (2 * Real.pi : ℂ) * (c1 x.1 * c2 x.2) else 0) = 0 := by
    intro x hx
    rw [if_neg]
    intro heq
    exact hx ⟨x.2, Prod.ext heq.symm rfl⟩
  have hdiag : HasSum (fun q : ℕ => (2 * Real.pi : ℂ) * (c1 (q + k) * c2 q))
      (∫ θ in (-Real.pi)..Real.pi, f θ) :=
    ((Function.Injective.hasSum_iff hinj hsupp).2 hdom').congr_fun fun q => by
      change (2 * Real.pi : ℂ) * (c1 (q + k) * c2 q) =
        if q + k = q + k then (2 * Real.pi : ℂ) * (c1 (q + k) * c2 q) else 0
      rw [if_pos rfl]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  exact (hdiag.mul_left ((2 * Real.pi : ℂ)⁻¹)).congr_fun fun q => by
    rw [inv_mul_cancel_left₀ h2pi]

private lemma integral_rep_A (a : ℂ) (n : ℤ) (k : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    A a n k t = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ θ in (-Real.pi)..Real.pi,
        (1 / (1 - (Real.sqrt t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a + (n : ℂ))) *
        (1 / (1 - (Real.sqrt t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ (a - (n : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hs1 : Real.sqrt t < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt ht0.le ht1
  have hdiag := hasSum_integral_diag a n k hs0 hs1
  have hA_eq : A a n k t = ∑' q : ℕ,
      (((q + k)! : ℂ)⁻¹ * (ascPochhammer ℂ (q + k)).eval (a + n) * (Real.sqrt t : ℂ) ^ (q + k)) *
      ((q ! : ℂ)⁻¹ * (ascPochhammer ℂ q).eval (a - n) * (Real.sqrt t : ℂ) ^ q) := by
    unfold A
    rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun q => (term_A_eq a n k ht0 q).symm
  rw [hA_eq, hdiag.tsum_eq]

/-! ### Section 2: Modulus / Phase Simplification for a.re = 1/2 -/

private noncomputable def rad (s θ : ℝ) : ℝ :=
  Real.sqrt (1 + s ^ 2 - 2 * s * Real.cos θ)

private noncomputable def ang (s θ : ℝ) : ℝ :=
  Real.arctan ((-s * Real.sin θ) / (1 - s * Real.cos θ))

private noncomputable def phase (γ : ℝ) (n : ℤ) (k : ℕ) (s θ : ℝ) : ℝ :=
  -2 * γ * Real.log (rad s θ) - 2 * (n : ℝ) * ang s θ - (k : ℝ) * θ

private lemma one_sub_s_cos_pos {s : ℝ} (hs1 : s < 1) (hs0 : 0 ≤ s) (θ : ℝ) :
    0 < 1 - s * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

private lemma rad_sq_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    0 < 1 + s ^ 2 - 2 * s * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith [sq_nonneg (1 - s)]

private lemma rad_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    0 < rad s θ :=
  Real.sqrt_pos.2 (rad_sq_pos hs0 hs1 θ)

private lemma norm_one_sub_s_exp (s θ : ℝ) :
    ‖(1 : ℂ) - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = rad s θ := by
  have hz : (1 : ℂ) - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      ((1 - s * Real.cos θ : ℝ) : ℂ) + ((-s * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  rw [hz, Complex.norm_def, Complex.normSq_add_mul_I]
  unfold rad
  congr 1
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
  have hcos_pos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz_ne]
    exact div_pos hz hnorm_pos
  have hlo : -(Real.pi / 2) < z.arg := by
    by_contra h
    push Not at h
    have h1 : Real.cos z.arg ≤ 0 := by
      have hneg := Complex.neg_pi_lt_arg z
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith
  have hhi : z.arg < Real.pi / 2 := by
    by_contra h
    push Not at h
    have h1 : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Complex.arg_le_pi z, Real.pi_pos])
    linarith
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne]
    field_simp [hnorm_pos.ne', hz.ne']
  rw [← htan, Real.arctan_tan hlo hhi]

private lemma integrand_eq_polar (a : ℂ) (hare : a.re = 1 / 2) (n : ℤ) (k : ℕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (θ : ℝ) :
    (1 / (1 - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (a + (n : ℂ))) *
    (1 / (1 - (s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ^ (a - (n : ℂ))) *
    Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      ((rad s θ)⁻¹ : ℂ) * Complex.exp (Complex.I * (phase a.im n k s θ : ℂ)) := by
  set z : ℂ := 1 - (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set w : ℂ := 1 - (s : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hz_eq : z = ((1 - s * Real.cos θ : ℝ) : ℂ) + ((-s * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    simp only [z]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast; ring
  have hz_re : z.re = 1 - s * Real.cos θ := by
    calc z.re = (((1 - s * Real.cos θ : ℝ) : ℂ) + ((-s * Real.sin θ : ℝ) : ℂ) * Complex.I).re :=
          congrArg Complex.re hz_eq
      _ = 1 - s * Real.cos θ := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im]
          ring
  have hz_im : z.im = -s * Real.sin θ := by
    calc z.im = (((1 - s * Real.cos θ : ℝ) : ℂ) + ((-s * Real.sin θ : ℝ) : ℂ) * Complex.I).im :=
          congrArg Complex.im hz_eq
      _ = -s * Real.sin θ := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.ofReal_re, Complex.I_im]
          ring
  have hz_re_pos : 0 < z.re := by
    rw [hz_re]; exact one_sub_s_cos_pos hs1 hs0 θ
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hz_re_pos; exact lt_irrefl 0 hz_re_pos
  have hw_eq : w = starRingEnd ℂ z := by
    simp only [z, w, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]; exact (map_ne_zero (starRingEnd ℂ)).2 hz_ne
  have hnorm_z : ‖z‖ = rad s θ := norm_one_sub_s_exp s θ
  have harg_z : Complex.arg z = ang s θ := by
    rw [arg_eq_arctan_of_re_pos hz_re_pos, hz_re, hz_im]
    rfl
  have harg_ne_pi : z.arg ≠ Real.pi := by
    intro hpi
    have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz_ne
    rw [hpi, Real.cos_pi] at hcos
    have hpos : 0 < z.re / ‖z‖ := div_pos hz_re_pos (norm_pos_iff.2 hz_ne)
    linarith
  have hlog_z : Complex.log z = (Real.log (rad s θ) : ℂ) + Complex.I * (ang s θ : ℂ) := by
    rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im, hnorm_z, harg_z]
    ring
  have hlog_w : Complex.log w = (Real.log (rad s θ) : ℂ) - Complex.I * (ang s θ : ℂ) := by
    rw [hw_eq, Complex.log_conj z harg_ne_pi, hlog_z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.cpow_def_of_ne_zero hw_ne]
  simp only [one_div, ← Complex.exp_neg, ← Complex.exp_add]
  have hr_pos : 0 < rad s θ := rad_pos hs0 hs1 θ
  have hrad_inv : ((rad s θ)⁻¹ : ℂ) = Complex.exp (-(Real.log (rad s θ) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr_pos]
  rw [hrad_inv, ← Complex.exp_add]
  congr 1
  set γ : ℝ := a.im
  have ha_eq : a = (1 / 2 : ℂ) + (γ : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im a, hare]
    push_cast; ring
  rw [hlog_z, hlog_w, ha_eq]
  unfold phase
  push_cast
  ring

/-! ### Section 3: Half-Angle Tangent Change of Variables -/

private noncomputable def θMap (ε v : ℝ) : ℝ :=
  2 * Real.arctan (ε * v)

private lemma sin_θMap (ε v : ℝ) :
    Real.sin (θMap ε v) = 2 * (ε * v) / (1 + (ε * v) ^ 2) := by
  unfold θMap
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + (ε * v) ^ 2 := by positivity
  field_simp [Real.sqrt_ne_zero'.2 hpos]
  rw [Real.sq_sqrt (by positivity)]

private lemma cos_θMap (ε v : ℝ) :
    Real.cos (θMap ε v) = (1 - (ε * v) ^ 2) / (1 + (ε * v) ^ 2) := by
  unfold θMap
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + (ε * v) ^ 2 := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

private lemma rad_θMap {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (v : ℝ) :
    rad s (θMap ((1 - s) / (1 + s)) v) =
      (1 - s) * Real.sqrt (1 + v ^ 2) / Real.sqrt (1 + ((1 - s) / (1 + s)) ^ 2 * v ^ 2) := by
  set ε : ℝ := (1 - s) / (1 + s)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have h1ps : 0 < 1 + s := by linarith
  have hden : 0 < 1 + ε ^ 2 * v ^ 2 := by positivity
  unfold rad
  rw [cos_θMap]
  have halg : 1 + s ^ 2 - 2 * s * ((1 - (ε * v) ^ 2) / (1 + (ε * v) ^ 2)) =
      (1 - s) ^ 2 * (1 + v ^ 2) / (1 + ε ^ 2 * v ^ 2) := by
    have hεv : (ε * v) ^ 2 = ε ^ 2 * v ^ 2 := mul_pow ε v 2
    rw [hεv]
    field_simp [hden.ne', h1ps.ne']
    simp only [ε]
    field_simp [h1ps.ne']
    ring
  rw [halg, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1s.le]

private lemma ang_θMap {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (v : ℝ) :
    ang s (θMap ((1 - s) / (1 + s)) v) =
      Real.arctan ((-2 * s * v) / ((1 + s) * (1 + ((1 - s) / (1 + s)) * v ^ 2))) := by
  set ε : ℝ := (1 - s) / (1 + s)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have h1ps : 0 < 1 + s := by linarith
  have hε_pos : 0 < ε := div_pos h1s h1ps
  have hden1 : 0 < 1 + (ε * v) ^ 2 := by positivity
  have hden2 : 0 < 1 + ε * v ^ 2 := by positivity
  unfold ang
  congr 1
  rw [sin_θMap, cos_θMap]
  have hcos_sub : 1 - s * ((1 - (ε * v) ^ 2) / (1 + (ε * v) ^ 2)) =
      (1 - s) * (1 + ε * v ^ 2) / (1 + (ε * v) ^ 2) := by
    field_simp [hden1.ne', h1ps.ne']
    simp only [ε]
    field_simp [h1ps.ne']
    ring
  rw [hcos_sub]
  field_simp [hden1.ne', hden2.ne', h1s.ne', h1ps.ne']
  simp only [ε]
  field_simp [h1ps.ne']

private lemma hasDerivAt_θMap (ε v : ℝ) :
    HasDerivAt (θMap ε) (2 * ε / (1 + ε ^ 2 * v ^ 2)) v := by
  unfold θMap
  have h1 : HasDerivAt (fun x => ε * x) ε v := by
    simpa using (hasDerivAt_id v).const_mul ε
  have h2 : HasDerivAt (fun x => Real.arctan (ε * x)) (1 / (1 + (ε * v) ^ 2) * ε) v :=
    (Real.hasDerivAt_arctan (ε * v)).comp v h1
  exact (h2.const_mul 2).congr_deriv (by ring)

private noncomputable def c0 (n : ℤ) (k : ℕ) (s : ℝ) : ℝ :=
  2 * ((k : ℝ) * (s - 1) + 2 * (n : ℝ) * s) / (s + 1)

private noncomputable def c1 (γ s : ℝ) : ℝ :=
  -8 * γ * s / (s + 1) ^ 2

private noncomputable def c2 (n : ℤ) (k : ℕ) (s : ℝ) : ℝ :=
  2 * (s - 1) * ((k : ℝ) * (s + 1) + 2 * (n : ℝ) * s) / (s + 1) ^ 2

private lemma hasDerivAt_phase_θMap (γ : ℝ) (n : ℤ) (k : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (v : ℝ) :
    HasDerivAt (fun x => phase γ n k s (θMap ((1 - s) / (1 + s)) x))
      ((c0 n k s + c1 γ s * v + c2 n k s * v ^ 2) /
        ((1 + v ^ 2) * (1 + ((1 - s) / (1 + s)) ^ 2 * v ^ 2))) v := by
  set ε : ℝ := (1 - s) / (1 + s)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have h1ps : 0 < 1 + s := by linarith
  have hε_pos : 0 < ε := div_pos h1s h1ps
  have hv1 : 0 < 1 + v ^ 2 := by positivity
  have hv2 : 0 < 1 + ε ^ 2 * v ^ 2 := by positivity
  have hv3 : 0 < 1 + ε * v ^ 2 := by positivity
  -- Rewrite phase ∘ θMap in explicit algebraic form
  have heq : (fun x => phase γ n k s (θMap ε x)) =
      fun x => -2 * γ * (Real.log (1 - s) + (1 / 2) * Real.log (1 + x ^ 2) -
          (1 / 2) * Real.log (1 + ε ^ 2 * x ^ 2)) -
        2 * (n : ℝ) * Real.arctan ((-2 * s * x) / ((1 + s) * (1 + ε * x ^ 2))) -
        (k : ℝ) * θMap ε x := by
    ext x
    unfold phase
    rw [rad_θMap hs0 hs1 x, ang_θMap hs0 hs1 x]
    have hx1 : 0 < 1 + x ^ 2 := by positivity
    have hx2 : 0 < 1 + ε ^ 2 * x ^ 2 := by positivity
    rw [Real.log_div (mul_pos h1s (Real.sqrt_pos.2 hx1)).ne' (Real.sqrt_pos.2 hx2).ne',
      Real.log_mul h1s.ne' (Real.sqrt_pos.2 hx1).ne',
      Real.log_sqrt hx1.le, Real.log_sqrt hx2.le]
    ring
  rw [heq]
  -- Derivative of log part
  have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) (2 * v / (1 + v ^ 2)) v := by
    have h := ((hasDerivAt_pow 2 v).const_add 1).log hv1.ne'
    convert h using 1
    ring
  have hd_log2 : HasDerivAt (fun x : ℝ => Real.log (1 + ε ^ 2 * x ^ 2))
      (2 * ε ^ 2 * v / (1 + ε ^ 2 * v ^ 2)) v := by
    have h := (((hasDerivAt_pow 2 v).const_mul (ε ^ 2)).const_add 1).log hv2.ne'
    convert h using 1
    ring
  have hd_term1 : HasDerivAt
      (fun x : ℝ => -2 * γ * (Real.log (1 - s) + (1 / 2) * Real.log (1 + x ^ 2) -
        (1 / 2) * Real.log (1 + ε ^ 2 * x ^ 2)))
      (-2 * γ * ((1 / 2) * (2 * v / (1 + v ^ 2)) - (1 / 2) * (2 * ε ^ 2 * v / (1 + ε ^ 2 * v ^ 2)))) v := by
    have h := ((hd_log1.const_mul (1 / 2)).const_add (Real.log (1 - s))).sub (hd_log2.const_mul (1 / 2))
    exact h.const_mul (-2 * γ)
  -- Derivative of arctan part
  let g : ℝ → ℝ := fun x => (-2 * s * x) / ((1 + s) * (1 + ε * x ^ 2))
  have hd_g : HasDerivAt g
      (((-2 * s) * ((1 + s) * (1 + ε * v ^ 2)) - (-2 * s * v) * ((1 + s) * (2 * ε * v))) /
        ((1 + s) * (1 + ε * v ^ 2)) ^ 2) v := by
    have hnum : HasDerivAt (fun x : ℝ => -2 * s * x) (-2 * s) v := by
      simpa using (hasDerivAt_id v).const_mul (-2 * s)
    have hden : HasDerivAt (fun x : ℝ => (1 + s) * (1 + ε * x ^ 2)) ((1 + s) * (2 * ε * v)) v := by
      have h := (((hasDerivAt_pow 2 v).const_mul ε).const_add 1).const_mul (1 + s)
      exact h.congr_deriv (by ring)
    exact hnum.div hden (mul_pos h1ps hv3).ne'
  have hd_term2 : HasDerivAt (fun x : ℝ => 2 * (n : ℝ) * Real.arctan (g x))
      (2 * (n : ℝ) * (1 / (1 + (g v) ^ 2) *
        (((-2 * s) * ((1 + s) * (1 + ε * v ^ 2)) - (-2 * s * v) * ((1 + s) * (2 * ε * v))) /
          ((1 + s) * (1 + ε * v ^ 2)) ^ 2))) v :=
    ((Real.hasDerivAt_arctan (g v)).comp v hd_g).const_mul (2 * (n : ℝ))
  -- Derivative of θMap part
  have hd_term3 : HasDerivAt (fun x : ℝ => (k : ℝ) * θMap ε x)
      ((k : ℝ) * (2 * ε / (1 + ε ^ 2 * v ^ 2))) v :=
    (hasDerivAt_θMap ε v).const_mul (k : ℝ)
  have hd_all := (hd_term1.sub hd_term2).sub hd_term3
  refine hd_all.congr_deriv ?_
  -- Pure algebraic identity!
  have hg_den : (1 + (g v) ^ 2) =
      (1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2) / (1 + ε * v ^ 2) ^ 2 := by
    simp only [g]
    field_simp [h1ps.ne', hv3.ne']
    simp only [ε]
    field_simp [h1ps.ne']
    ring
  rw [hg_den]
  unfold c0 c1 c2
  have h1ps' : s + 1 ≠ 0 := by linarith
  field_simp [hv1.ne', hv2.ne', hv3.ne', h1ps.ne', h1ps']
  simp only [ε]
  field_simp [h1ps.ne', h1ps']
  ring

private lemma integral_θMap_subst (γ : ℝ) (n : ℤ) (k : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (_hR : 0 ≤ R) :
    (∫ θ in (-θMap ((1 - s) / (1 + s)) R)..(θMap ((1 - s) / (1 + s)) R),
        ((rad s θ)⁻¹ : ℂ) * Complex.exp (Complex.I * (phase γ n k s θ : ℂ))) =
      ((2 / (1 + s) : ℝ) : ℂ) *
        ∫ v in (-R)..R,
          ((Real.sqrt ((1 + v ^ 2) * (1 + ((1 - s) / (1 + s)) ^ 2 * v ^ 2)))⁻¹ : ℂ) *
            Complex.exp (Complex.I * (phase γ n k s (θMap ((1 - s) / (1 + s)) v) : ℂ)) := by
  set ε : ℝ := (1 - s) / (1 + s)
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have h1ps : 0 < 1 + s := by linarith
  have hε_pos : 0 < ε := div_pos h1s h1ps
  have hodd : θMap ε (-R) = -θMap ε R := by
    unfold θMap
    rw [mul_neg, Real.arctan_neg]
    ring
  rw [← hodd]
  have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := θMap ε) (f' := fun v => 2 * ε / (1 + ε ^ 2 * v ^ 2))
    (g := fun θ => ((rad s θ)⁻¹ : ℂ) * Complex.exp (Complex.I * (phase γ n k s θ : ℂ)))
    (a := -R) (b := R)
    (fun v _ => (hasDerivAt_θMap ε v).continuousAt.continuousWithinAt)
    (fun v _ => hasDerivAt_θMap ε v)
    (fun v _ => div_nonneg (by positivity) (by positivity))
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [Function.comp_apply, Complex.real_smul]
  rw [rad_θMap hs0 hs1 v]
  have hv1 : 0 < 1 + v ^ 2 := by positivity
  have hv2 : 0 < 1 + ε ^ 2 * v ^ 2 := by positivity
  have hsq : Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) =
      Real.sqrt (1 + v ^ 2) * Real.sqrt (1 + ε ^ 2 * v ^ 2) :=
    Real.sqrt_mul hv1.le _
  rw [hsq]
  have hreal : (2 * ε / (1 + ε ^ 2 * v ^ 2)) *
      (((1 - s) * Real.sqrt (1 + v ^ 2) / Real.sqrt (1 + ε ^ 2 * v ^ 2))⁻¹) =
      (2 / (1 + s)) * (Real.sqrt (1 + v ^ 2) * Real.sqrt (1 + ε ^ 2 * v ^ 2))⁻¹ := by
    set r1 : ℝ := Real.sqrt (1 + v ^ 2)
    set r2 : ℝ := Real.sqrt (1 + ε ^ 2 * v ^ 2)
    have hr1 : r1 ≠ 0 := (Real.sqrt_pos.2 hv1).ne'
    have hr2 : r2 ≠ 0 := (Real.sqrt_pos.2 hv2).ne'
    have hsq2 : r2 ^ 2 = 1 + ε ^ 2 * v ^ 2 := Real.sq_sqrt hv2.le
    have hε_eq : 2 * ε / (1 - s) = 2 / (1 + s) := by
      simp only [ε]
      field_simp [h1s.ne', h1ps.ne']
    rw [← hsq2]
    field_simp [h1s.ne', h1ps.ne', hr1, hr2]
    have hε2 : ε * (1 + s) = 1 - s := by
      simp only [ε]; field_simp [h1ps.ne']
    nlinarith [hε2]
  have hC : ((2 * ε / (1 + ε ^ 2 * v ^ 2) : ℝ) : ℂ) *
      ((((1 - s) * Real.sqrt (1 + v ^ 2) / Real.sqrt (1 + ε ^ 2 * v ^ 2)) : ℝ) : ℂ)⁻¹ =
      ((2 / (1 + s) : ℝ) : ℂ) * (((Real.sqrt (1 + v ^ 2) * Real.sqrt (1 + ε ^ 2 * v ^ 2)) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast hreal
  rw [← mul_assoc, ← mul_assoc, hC]

/-! ### Section 4: Uniform Oscillatory Integral Bound -/

private lemma ratio_le_of_abs_q_le {a0 a1 a2 p r : ℝ} (ha1 : a1 ≠ 0) (hp : 0 < p) (hpr : p ≤ r)
    (hq : ∀ v ∈ Set.Icc p r, |a0 / v + a1 + a2 * v| ≤ |a1| / 2) :
    r ≤ 36 * p := by
  -- Reduce to a1 < 0 by negating (a0, a1, a2) if a1 > 0
  suffices hneg : ∀ b0 b1 b2 : ℝ, b1 < 0 →
      (∀ v ∈ Set.Icc p r, |b0 / v + b1 + b2 * v| ≤ |b1| / 2) → r ≤ 36 * p by
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact hneg a0 a1 a2 h hq
    · refine hneg (-a0) (-a1) (-a2) (neg_lt_zero.2 h) fun v hv => ?_
      have h1 : -a0 / v + -a1 + -a2 * v = -(a0 / v + a1 + a2 * v) := by ring
      rw [h1, abs_neg, abs_neg]
      exact hq v hv
  intro b0 b1 b2 hb1 hqb
  set L : ℝ := -b1
  have hL : 0 < L := neg_pos.2 hb1
  have hbounds : ∀ v ∈ Set.Icc p r, L / 2 ≤ b0 / v + b2 * v ∧ b0 / v + b2 * v ≤ 3 * L / 2 := by
    intro v hv
    have hv' := hqb v hv
    rw [abs_of_neg hb1, abs_le] at hv'
    constructor <;> linarith
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  have hp_b := hbounds p ⟨le_rfl, hpr⟩
  have hr_b := hbounds r ⟨hpr, le_rfl⟩
  by_cases hb2 : b2 ≤ 0
  · -- Case 1: b2 ≤ 0
    have h1 : b0 + b2 * p ^ 2 ≤ (3 * L / 2) * p := by
      have := mul_le_mul_of_nonneg_right hp_b.2 hp.le
      have hsimp : (b0 / p + b2 * p) * p = b0 + b2 * p ^ 2 := by field_simp [hp.ne']
      linarith
    have h2 : (L / 2) * r ≤ b0 + b2 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right hr_b.1 hr.le
      have hsimp : (b0 / r + b2 * r) * r = b0 + b2 * r ^ 2 := by field_simp [hr.ne']
      linarith
    have h3 : b2 * r ^ 2 ≤ b2 * p ^ 2 := by
      have hsq : p ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hpr
      nlinarith
    nlinarith
  · push Not at hb2
    by_cases hb0 : b0 ≤ 0
    · -- Case 2: b0 ≤ 0
      have h1 : (L / 2) / p ≤ b0 / p ^ 2 + b2 := by
        have := div_le_div_of_nonneg_right hp_b.1 hp.le
        have hsimp : (b0 / p + b2 * p) / p = b0 / p ^ 2 + b2 := by field_simp [hp.ne']
        linarith
      have h2 : b0 / r ^ 2 + b2 ≤ (3 * L / 2) / r := by
        have := div_le_div_of_nonneg_right hr_b.2 hr.le
        have hsimp : (b0 / r + b2 * r) / r = b0 / r ^ 2 + b2 := by field_simp [hr.ne']
        linarith
      have h3 : b0 / p ^ 2 ≤ b0 / r ^ 2 := by
        have hinv : 1 / r ^ 2 ≤ 1 / p ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hp) (sq_le_sq' (by linarith) hpr)
        have h' := mul_le_mul_of_nonpos_left hinv hb0
        simpa [div_eq_mul_inv] using h'
      have h4 : (L / 2) / p ≤ (3 * L / 2) / r := by linarith
      have h5 : r ≤ 3 * p := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hp.le) hr.le
        field_simp [hp.ne', hr.ne'] at this
        linarith
      linarith
    · push Not at hb0
      -- Case 3: b0 > 0 and b2 > 0
      set m : ℝ := Real.sqrt (p * r)
      have hm_ge : p ≤ m := by
        rw [← Real.sqrt_sq hp.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hm_le : m ≤ r := by
        rw [← Real.sqrt_sq hr.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hm_pos : 0 < m := lt_of_lt_of_le hp hm_ge
      have hm_b := (hbounds m ⟨hm_ge, hm_le⟩).1
      have hbp : b0 / p ≤ 3 * L / 2 := by
        have : 0 < b2 * p := mul_pos hb2 hp
        linarith [hp_b.2]
      have hbr : b2 * r ≤ 3 * L / 2 := by
        have : 0 < b0 / r := div_pos hb0 hr
        linarith [hr_b.2]
      have hsqrt_eq : b0 / m + b2 * m = Real.sqrt (p / r) * (b0 / p + b2 * r) := by
        rw [Real.sqrt_div hp.le]
        have h1 : m = Real.sqrt p * Real.sqrt r := Real.sqrt_mul hp.le r
        have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
        have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
        rw [h1]
        field_simp [hsp.ne', hsr.ne', hp.ne', hr.ne']
        rw [Real.sq_sqrt hp.le, Real.sq_sqrt hr.le]
        ring
      have h6 : L / 2 ≤ Real.sqrt (p / r) * (3 * L) := by
        calc L / 2 ≤ b0 / m + b2 * m := hm_b
          _ = Real.sqrt (p / r) * (b0 / p + b2 * r) := hsqrt_eq
          _ ≤ Real.sqrt (p / r) * (3 * L / 2 + 3 * L / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
          _ = Real.sqrt (p / r) * (3 * L) := by ring
      have h7 : 1 / 6 ≤ Real.sqrt (p / r) := by nlinarith
      have h8 : (1 / 6 : ℝ) ^ 2 ≤ Real.sqrt (p / r) ^ 2 :=
        sq_le_sq' (by linarith) h7
      rw [Real.sq_sqrt (div_nonneg hp.le hr.le)] at h8
      have h9 : (1 / 36 : ℝ) * r ≤ p := by
        have := mul_le_mul_of_nonneg_right h8 hr.le
        rw [div_mul_cancel₀ _ hr.ne'] at this
        linarith
      linarith

private noncomputable def wFn (ε v : ℝ) : ℝ :=
  v / Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))

private lemma wFn_bounds {ε v : ℝ} (hε0 : 0 < ε) (hv1 : 1 ≤ v) (hv2 : v ≤ 1 / ε) :
    1 / 2 ≤ wFn ε v ∧ wFn ε v ≤ 1 := by
  have hv_pos : 0 < v := by linarith
  have hεv : ε * v ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hv2 hε0.le
    rwa [mul_one_div_cancel hε0.ne'] at this
  have h1 : (1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2) ≤ (2 * v) ^ 2 := by
    have h1a : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith
    have h1b : 1 + ε ^ 2 * v ^ 2 ≤ 2 := by
      have : (ε * v) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε0.le hv_pos.le]
      nlinarith
    nlinarith
  have h2 : v ^ 2 ≤ (1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2) := by
    nlinarith [sq_nonneg (ε * v)]
  have hden_pos : 0 < Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) :=
    Real.sqrt_pos.2 (by positivity)
  have hsq_le : Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) ≤ 2 * v := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * v)]
    exact Real.sqrt_le_sqrt h1
  have hsq_ge : v ≤ Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) := by
    conv_lhs => rw [← Real.sqrt_sq hv_pos.le]
    exact Real.sqrt_le_sqrt h2
  unfold wFn
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  · rw [div_le_one hden_pos]
    exact hsq_ge

private lemma hasDerivAt_wFn (ε v : ℝ) :
    HasDerivAt (wFn ε)
      ((1 - ε ^ 2 * v ^ 4) / (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) *
        Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))) v := by
  unfold wFn
  set P : ℝ → ℝ := fun x => (1 + x ^ 2) * (1 + ε ^ 2 * x ^ 2)
  have hP_pos : 0 < P v := by positivity
  have hdP : HasDerivAt P (2 * v * (1 + ε ^ 2 * v ^ 2) + (1 + v ^ 2) * (2 * ε ^ 2 * v)) v := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 + ε ^ 2 * x ^ 2) (2 * ε ^ 2 * v) v := by
      have h := ((hasDerivAt_pow 2 v).const_mul (ε ^ 2)).const_add 1
      exact h.congr_deriv (by ring)
    exact h1.mul h2
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (P x))
      ((2 * v * (1 + ε ^ 2 * v ^ 2) + (1 + v ^ 2) * (2 * ε ^ 2 * v)) / (2 * Real.sqrt (P v))) v :=
    hdP.sqrt hP_pos.ne'
  have hd := (hasDerivAt_id v).div hd_sqrt (Real.sqrt_pos.2 hP_pos).ne'
  refine hd.congr_deriv ?_
  set rP : ℝ := Real.sqrt (P v)
  have hrP : rP ≠ 0 := (Real.sqrt_pos.2 hP_pos).ne'
  have hsq : rP ^ 2 = P v := Real.sq_sqrt hP_pos.le
  have hgoal : (1 * rP - v * ((2 * v * (1 + ε ^ 2 * v ^ 2) + (1 + v ^ 2) * (2 * ε ^ 2 * v)) / (2 * rP))) / rP ^ 2 =
      (1 - ε ^ 2 * v ^ 4) / (P v * rP) := by
    field_simp [hrP, hP_pos.ne']
    rw [hsq]
    simp only [P]
    ring
  exact hgoal

private lemma ibp_large_q_bound {ε a0 a1 a2 a' b' sw sq lam : ℝ} {ph : ℝ → ℝ}
    (hε0 : 0 < ε) (ha' : 1 ≤ a') (hab : a' ≤ b') (hb' : b' ≤ 1 / ε)
    (hlam : 0 < lam)
    (hsw : sw = 1 ∨ sw = -1) (hsq : sq = 1 ∨ sq = -1)
    (hw_sign : ∀ v ∈ Set.Icc a' b', 0 ≤ sw * ((1 - ε ^ 2 * v ^ 4) /
      (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) * Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))))
    (hq_sign : ∀ v ∈ Set.Icc a' b', 0 ≤ sq * (-a0 / v ^ 2 + a2))
    (hq_large : ∀ v ∈ Set.Icc a' b', lam ≤ |a0 / v + a1 + a2 * v|)
    (hph : ∀ v ∈ Set.Icc a' b', HasDerivAt ph
      ((a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v) :
    ‖∫ v in a'..b',
        ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (ph v : ℂ))‖ ≤ 12 / lam := by
  let q : ℝ → ℝ := fun v => a0 / v + a1 + a2 * v
  let q' : ℝ → ℝ := fun v => -a0 / v ^ 2 + a2
  let w' : ℝ → ℝ := fun v => (1 - ε ^ 2 * v ^ 4) /
    (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) * Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))
  let uR : ℝ → ℝ := fun v => (wFn ε v * q v)⁻¹
  let uR' : ℝ → ℝ := fun v => -(w' v * q v + wFn ε v * q' v) / (wFn ε v * q v) ^ 2
  let u : ℝ → ℂ := fun v => (-Complex.I) * (uR v : ℂ)
  let u' : ℝ → ℂ := fun v => (-Complex.I) * (uR' v : ℂ)
  let V : ℝ → ℂ := fun v => Complex.exp (Complex.I * (ph v : ℂ))
  let V' : ℝ → ℂ := fun v => Complex.I * (((a0 + a1 * v + a2 * v ^ 2) /
    ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) : ℝ) : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))
  have hv_mem : ∀ v ∈ Set.uIcc a' b', v ∈ Set.Icc a' b' := fun v hv => by
    rwa [Set.uIcc_of_le hab] at hv
  have hv_pos : ∀ v ∈ Set.Icc a' b', 0 < v := fun v hv => by linarith [hv.1]
  have hw_pos : ∀ v ∈ Set.Icc a' b', 0 < wFn ε v := fun v hv => by
    have := (wFn_bounds hε0 (le_trans ha' hv.1) (le_trans hv.2 hb')).1
    linarith
  have hq_ne : ∀ v ∈ Set.Icc a' b', q v ≠ 0 := fun v hv => by
    have h := hq_large v hv
    intro h0
    have h' : lam ≤ |q v| := h
    rw [h0, abs_zero] at h'; linarith
  have huR_deriv : ∀ v ∈ Set.Icc a' b', HasDerivAt uR (uR' v) v := by
    intro v hv
    have hd_q : HasDerivAt q (q' v) v := by
      have h1 : HasDerivAt (fun x : ℝ => a0 / x) (-a0 / v ^ 2) v := by
        have := ((hasDerivAt_id v).inv (hv_pos v hv).ne').const_mul a0
        exact this.congr_deriv (by dsimp; ring)
      have h2 : HasDerivAt (fun x : ℝ => a2 * x) a2 v := by
        simpa using (hasDerivAt_id v).const_mul a2
      exact (h1.add_const a1).add h2
    have hdw := hasDerivAt_wFn ε v
    have hprod := hdw.mul hd_q
    have hne : wFn ε v * q v ≠ 0 := mul_ne_zero (hw_pos v hv).ne' (hq_ne v hv)
    exact (hprod.inv hne).congr_deriv rfl
  have hu_deriv : ∀ v ∈ Set.uIcc a' b', HasDerivAt u (u' v) v := fun v hv =>
    ((huR_deriv v (hv_mem v hv)).ofReal_comp).const_mul (-Complex.I)
  have hV_deriv : ∀ v ∈ Set.uIcc a' b', HasDerivAt V (V' v) v := fun v hv => by
    have h1 := ((hph v (hv_mem v hv)).ofReal_comp).const_mul Complex.I
    have h2 := h1.cexp
    convert h2 using 1
    ring
  have hu'_cont : ContinuousOn u' (Set.uIcc a' b') := by
    rw [Set.uIcc_of_le hab]
    have h1 : ContinuousOn w' (Set.Icc a' b') := by
      refine ContinuousOn.div (by fun_prop) ?_ fun v _ => ?_
      · fun_prop
      · exact mul_ne_zero (by positivity) (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 : ContinuousOn q (Set.Icc a' b') :=
      ((continuousOn_const.div continuousOn_id fun v hv => (hv_pos v hv).ne').add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)
    have h3 : ContinuousOn q' (Set.Icc a' b') :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun v hv => (sq_pos_of_pos (hv_pos v hv)).ne').add
        continuousOn_const
    have h4 : ContinuousOn (wFn ε) (Set.Icc a' b') := fun v _ => (hasDerivAt_wFn ε v).continuousAt.continuousWithinAt
    have h5 : ContinuousOn uR' (Set.Icc a' b') :=
      (((h1.mul h2).add (h4.mul h3)).neg).div ((h4.mul h2).pow 2) fun v hv =>
        pow_ne_zero 2 (mul_ne_zero (hw_pos v hv).ne' (hq_ne v hv))
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h5)
  have hV'_cont : ContinuousOn V' (Set.uIcc a' b') := by
    rw [Set.uIcc_of_le hab]
    have hphc : ContinuousOn ph (Set.Icc a' b') := fun v hv => (hph v hv).continuousAt.continuousWithinAt
    have hrat : ContinuousOn (fun v : ℝ => (a0 + a1 * v + a2 * v ^ 2) /
        ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) (Set.Icc a' b') :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun v _ => by positivity
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hrat)).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hphc)))
  -- Relate integrand to u v * V' v
  have hcongr : ∀ v ∈ Set.uIcc a' b',
      ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (ph v : ℂ)) = u v * V' v := by
    intro v hv
    have hvm := hv_mem v hv
    have hv0 : v ≠ 0 := (hv_pos v hvm).ne'
    set rP : ℝ := Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))
    have hrP_pos : 0 < rP := Real.sqrt_pos.2 (by positivity)
    have hP_pos : 0 < (1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2) := by positivity
    have hq_eq : a0 + a1 * v + a2 * v ^ 2 = v * q v := by
      simp only [q]; field_simp [hv0]
    have hreal : uR v * ((a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) = rP⁻¹ := by
      simp only [uR, wFn, hq_eq]
      have hsq2 : rP ^ 2 = (1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2) := Real.sq_sqrt hP_pos.le
      change ((v / rP) * q v)⁻¹ * (v * q v / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) = rP⁻¹
      rw [← hsq2]
      field_simp [hv0, (hq_ne v hvm), hrP_pos.ne']
    simp only [u, V']
    set rhsR : ℝ := (a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))
    have hI : (-Complex.I) * (uR v : ℂ) * (Complex.I * (rhsR : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))) =
        ((uR v * rhsR : ℝ) : ℂ) * Complex.exp (Complex.I * (ph v : ℂ)) := by
      rw [Complex.ofReal_mul]
      have hII : (-Complex.I) * Complex.I = 1 := by simp
      linear_combination (uR v : ℂ) * (rhsR : ℂ) * Complex.exp (Complex.I * (ph v : ℂ)) * hII
    rw [hI, hreal, Complex.ofReal_inv]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hV_deriv
      hu'_cont.intervalIntegrable hV'_cont.intervalIntegrable]
  -- Bound the three terms
  have hu_bound : ∀ v ∈ Set.Icc a' b', ‖u v * V v‖ ≤ 2 / lam := by
    intro v hv
    simp only [u, V, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hV1 : ‖Complex.exp (Complex.I * (ph v : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hV1, mul_one]
    simp only [uR, abs_inv, abs_mul, abs_of_pos (hw_pos v hv)]
    have hw_ge : 1 / 2 ≤ wFn ε v := (wFn_bounds hε0 (le_trans ha' hv.1) (le_trans hv.2 hb')).1
    have hq_ge : lam ≤ |q v| := hq_large v hv
    have hprod_ge : lam / 2 ≤ wFn ε v * |q v| := by nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (hw_pos v hv) (lt_of_lt_of_le hlam hq_ge)) hlam]
    linarith
  have hu'_bound : ∀ v ∈ Set.Icc a' b',
      ‖u' v * V v‖ ≤ (4 / lam) * (sw * w' v) + 2 * (sq * (q' v / q v ^ 2)) := by
    intro v hv
    simp only [u', V, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hV1 : ‖Complex.exp (Complex.I * (ph v : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hV1, mul_one]
    have hw_ge : 1 / 2 ≤ wFn ε v := (wFn_bounds hε0 (le_trans ha' hv.1) (le_trans hv.2 hb')).1
    have hw_p : 0 < wFn ε v := hw_pos v hv
    have hq_ge : lam ≤ |q v| := hq_large v hv
    have hq_p : 0 < |q v| := lt_of_lt_of_le hlam hq_ge
    have habs_w' : |w' v| = sw * w' v := by
      rcases hsw with rfl | rfl
      · have h : 0 ≤ w' v := by have := hw_sign v hv; linarith
        rw [abs_of_nonneg h, one_mul]
      · have h : w' v ≤ 0 := by have := hw_sign v hv; linarith
        rw [abs_of_nonpos h]; ring
    have habs_q' : |q' v| = sq * q' v := by
      rcases hsq with rfl | rfl
      · have h : 0 ≤ q' v := by have := hq_sign v hv; linarith
        rw [abs_of_nonneg h, one_mul]
      · have h : q' v ≤ 0 := by have := hq_sign v hv; linarith
        rw [abs_of_nonpos h]; ring
    have hsplit : |uR' v| ≤ |w' v| / (wFn ε v ^ 2 * |q v|) + |q' v| / (wFn ε v * q v ^ 2) := by
      simp only [uR', abs_div, abs_neg, abs_pow, abs_mul, abs_of_pos hw_p]
      calc |w' v * q v + wFn ε v * q' v| / (wFn ε v * |q v|) ^ 2
          ≤ (|w' v * q v| + |wFn ε v * q' v|) / (wFn ε v * |q v|) ^ 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)
        _ = |w' v| / (wFn ε v ^ 2 * |q v|) + |q' v| / (wFn ε v * q v ^ 2) := by
            simp only [abs_mul, abs_of_pos hw_p, add_div]
            have hqsq : |q v| ^ 2 = q v ^ 2 := sq_abs (q v)
            congr 1
            · field_simp [hw_p.ne', hq_p.ne']
            · rw [mul_pow, hqsq]
              field_simp [hw_p.ne', (sq_pos_of_ne_zero (hq_ne v hv)).ne']
    have hterm1 : |w' v| / (wFn ε v ^ 2 * |q v|) ≤ (4 / lam) * |w' v| := by
      have hw2 : 1 / 4 ≤ wFn ε v ^ 2 := by nlinarith
      have hden : lam / 4 ≤ wFn ε v ^ 2 * |q v| := by nlinarith
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hw_p) hq_p)]
      have : |w' v| = (4 / lam) * |w' v| * (lam / 4) := by field_simp [hlam.ne']
      nlinarith [abs_nonneg (w' v)]
    have hterm2 : |q' v| / (wFn ε v * q v ^ 2) ≤ 2 * (|q' v| / q v ^ 2) := by
      have hq2 : 0 < q v ^ 2 := sq_pos_of_ne_zero (hq_ne v hv)
      rw [div_le_iff₀ (mul_pos hw_p hq2)]
      have h1 : 2 * (|q' v| / q v ^ 2) * (wFn ε v * q v ^ 2) = 2 * wFn ε v * |q' v| := by
        field_simp [hq_ne v hv]
      rw [h1]
      nlinarith [abs_nonneg (q' v)]
    calc |uR' v| ≤ (4 / lam) * |w' v| + 2 * (|q' v| / q v ^ 2) := by linarith
      _ = (4 / lam) * (sw * w' v) + 2 * (sq * (q' v / q v ^ 2)) := by
        rw [habs_w', habs_q']; ring
  -- Integrate the upper bound via FTC
  have hint_w' : (∫ v in a'..b', sw * w' v) = sw * (wFn ε b' - wFn ε a') := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_wFn ε v)]
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun v _ =>
      mul_ne_zero (by positivity) (Real.sqrt_pos.2 (by positivity)).ne').intervalIntegrable
  have hint_q' : (∫ v in a'..b', sq * (q' v / q v ^ 2)) = (-sq) * ((q b')⁻¹ - (q a')⁻¹) := by
    have hd_inv : ∀ v ∈ Set.uIcc a' b', HasDerivAt (fun x => -(q x)⁻¹) (q' v / q v ^ 2) v := by
      intro v hv
      have hvm := hv_mem v hv
      have hd_q : HasDerivAt q (q' v) v := by
        have h1 : HasDerivAt (fun x : ℝ => a0 / x) (-a0 / v ^ 2) v := by
          have := ((hasDerivAt_id v).inv (hv_pos v hvm).ne').const_mul a0
          exact this.congr_deriv (by dsimp; ring)
        have h2 : HasDerivAt (fun x : ℝ => a2 * x) a2 v := by
          simpa using (hasDerivAt_id v).const_mul a2
        exact (h1.add_const a1).add h2
      exact ((hd_q.inv (hq_ne v hvm)).neg).congr_deriv (by ring)
    have hcont : ContinuousOn (fun v => q' v / q v ^ 2) (Set.uIcc a' b') := by
      rw [Set.uIcc_of_le hab]
      have h2 : ContinuousOn q (Set.Icc a' b') :=
        ((continuousOn_const.div continuousOn_id fun v hv => (hv_pos v hv).ne').add continuousOn_const).add
          (continuousOn_const.mul continuousOn_id)
      have h3 : ContinuousOn q' (Set.Icc a' b') :=
        (continuousOn_const.div (continuousOn_id.pow 2) fun v hv => (sq_pos_of_pos (hv_pos v hv)).ne').add
          continuousOn_const
      exact h3.div (h2.pow 2) fun v hv => sq_pos_of_ne_zero (hq_ne v hv) |>.ne'
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hcont.intervalIntegrable]
    ring
  have hint_norm : ‖∫ v in a'..b', u' v * V v‖ ≤ 8 / lam := by
    have hcont_lhs : ContinuousOn (fun v => ‖u' v * V v‖) (Set.uIcc a' b') :=
      (hu'_cont.mul (fun v hv => (hV_deriv v hv).continuousAt.continuousWithinAt)).norm
    have hcont_w' : ContinuousOn (fun v => (4 / lam) * (sw * w' v)) (Set.uIcc a' b') := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun v _ =>
          mul_ne_zero (by positivity) (Real.sqrt_pos.2 (by positivity)).ne'))
    have hcont_q' : ContinuousOn (fun v => 2 * (sq * (q' v / q v ^ 2))) (Set.uIcc a' b') := by
      rw [Set.uIcc_of_le hab]
      have h2 : ContinuousOn q (Set.Icc a' b') :=
        ((continuousOn_const.div continuousOn_id fun v hv => (hv_pos v hv).ne').add continuousOn_const).add
          (continuousOn_const.mul continuousOn_id)
      have h3 : ContinuousOn q' (Set.Icc a' b') :=
        (continuousOn_const.div (continuousOn_id.pow 2) fun v hv => (sq_pos_of_pos (hv_pos v hv)).ne').add
          continuousOn_const
      exact continuousOn_const.mul (continuousOn_const.mul
        (h3.div (h2.pow 2) fun v hv => (sq_pos_of_ne_zero (hq_ne v hv)).ne'))
    calc ‖∫ v in a'..b', u' v * V v‖
        ≤ ∫ v in a'..b', ‖u' v * V v‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ v in a'..b', ((4 / lam) * (sw * w' v) + 2 * (sq * (q' v / q v ^ 2))) :=
          intervalIntegral.integral_mono_on hab hcont_lhs.intervalIntegrable
            (hcont_w'.add hcont_q').intervalIntegrable hu'_bound
      _ = (4 / lam) * (sw * (wFn ε b' - wFn ε a')) + 2 * ((-sq) * ((q b')⁻¹ - (q a')⁻¹)) := by
          rw [intervalIntegral.integral_add hcont_w'.intervalIntegrable hcont_q'.intervalIntegrable,
            intervalIntegral.integral_const_mul (4 / lam),
            intervalIntegral.integral_const_mul (2 : ℝ),
            hint_w', hint_q']
      _ ≤ (4 / lam) * 1 + 2 * (2 / lam) := by
          have hwb := wFn_bounds hε0 (le_trans ha' hab) hb'
          have hwa := wFn_bounds hε0 ha' (le_trans hab hb')
          have hw_diff : sw * (wFn ε b' - wFn ε a') ≤ 1 := by
            rcases hsw with rfl | rfl <;> linarith
          have hqb_inv : |(q b')⁻¹| ≤ 1 / lam := by
            rw [abs_inv, one_div]
            exact inv_anti₀ hlam (hq_large b' ⟨hab, le_rfl⟩)
          have hqa_inv : |(q a')⁻¹| ≤ 1 / lam := by
            rw [abs_inv, one_div]
            exact inv_anti₀ hlam (hq_large a' ⟨le_rfl, hab⟩)
          have hq_diff : (-sq) * ((q b')⁻¹ - (q a')⁻¹) ≤ 2 / lam := by
            have h1 : |(q b')⁻¹ - (q a')⁻¹| ≤ 2 / lam := by
              calc |(q b')⁻¹ - (q a')⁻¹| ≤ |(q b')⁻¹| + |(q a')⁻¹| := abs_sub _ _
                _ ≤ 1 / lam + 1 / lam := add_le_add hqb_inv hqa_inv
                _ = 2 / lam := by ring
            rcases hsq with rfl | rfl
            · linarith [(abs_le.1 h1).1]
            · linarith [(abs_le.1 h1).2]
          have h4lam : 0 ≤ 4 / lam := by positivity
          nlinarith
      _ = 8 / lam := by ring
  calc ‖u b' * V b' - u a' * V a' - ∫ v in a'..b', u' v * V v‖
      ≤ ‖u b' * V b' - u a' * V a'‖ + ‖∫ v in a'..b', u' v * V v‖ := norm_sub_le _ _
    _ ≤ (‖u b' * V b'‖ + ‖u a' * V a'‖) + ‖∫ v in a'..b', u' v * V v‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (2 / lam + 2 / lam) + 8 / lam :=
        add_le_add (add_le_add (hu_bound b' ⟨hab, le_rfl⟩) (hu_bound a' ⟨le_rfl, hab⟩)) hint_norm
    _ = 12 / lam := by ring

private lemma monotone_interval_bound {ε a0 a1 a2 A B sw sq : ℝ} {ph : ℝ → ℝ}
    (hε0 : 0 < ε) (hA : 1 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / ε)
    (ha1 : a1 ≠ 0)
    (hsw : sw = 1 ∨ sw = -1) (hsq : sq = 1 ∨ sq = -1)
    (hw_sign : ∀ v ∈ Set.Icc A B, 0 ≤ sw * ((1 - ε ^ 2 * v ^ 4) /
      (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) * Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))))
    (hq_sign : ∀ v ∈ Set.Icc A B, 0 ≤ sq * (-a0 / v ^ 2 + a2))
    (hph : ∀ v ∈ Set.Icc A B, HasDerivAt ph
      ((a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v) :
    ‖∫ v in A..B,
        ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (ph v : ℂ))‖ ≤ 48 / |a1| + Real.log 36 := by
  set lam : ℝ := |a1| / 2
  have hlam : 0 < lam := div_pos (abs_pos.2 ha1) two_pos
  let q : ℝ → ℝ := fun v => a0 / v + a1 + a2 * v
  let G : ℝ → ℂ := fun v =>
    ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))
  have hG_cont : ContinuousOn G (Set.Icc A B) := by
    have hphc : ContinuousOn ph (Set.Icc A B) := fun v hv => (hph v hv).continuousAt.continuousWithinAt
    have hsqc : ContinuousOn (fun v : ℝ => Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))
        (Set.Icc A B) := by fun_prop
    exact ((Complex.continuous_ofReal.comp_continuousOn hsqc).inv₀ fun v _ =>
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne').mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hphc)))
  have hG_int : ∀ x y, x ∈ Set.Icc A B → y ∈ Set.Icc A B → IntervalIntegrable G volume x y := by
    intro x y hx hy
    exact (hG_cont.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hq_cont : ContinuousOn q (Set.Icc A B) :=
    ((continuousOn_const.div continuousOn_id fun v hv => (by linarith [hv.1, hA] : (0 : ℝ) < v).ne').add continuousOn_const).add
      (continuousOn_const.mul continuousOn_id)
  have hq_mono : MonotoneOn (fun v => sq * q v) (Set.Icc A B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc A B)
      (continuousOn_const.mul hq_cont : ContinuousOn (fun v => sq * q v) (Set.Icc A B))
    · intro v hv
      rw [interior_Icc] at hv
      have hvm : v ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hv
      have hv_pos : 0 < v := by linarith [hvm.1, hA]
      have hd1 : HasDerivAt (fun x : ℝ => a0 / x) (-a0 / v ^ 2) v := by
        have := ((hasDerivAt_id v).inv hv_pos.ne').const_mul a0
        exact this.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun x : ℝ => a2 * x) a2 v := by
        simpa using (hasDerivAt_id v).const_mul a2
      exact (((hd1.add_const a1).add hd2).const_mul sq).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hvm : v ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hv
      have hv_pos : 0 < v := by linarith [hvm.1, hA]
      have hd1 : HasDerivAt (fun x : ℝ => a0 / x) (-a0 / v ^ 2) v := by
        have := ((hasDerivAt_id v).inv hv_pos.ne').const_mul a0
        exact this.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun x : ℝ => a2 * x) a2 v := by
        simpa using (hasDerivAt_id v).const_mul a2
      have hd : HasDerivAt (fun x => sq * q x) (sq * (-a0 / v ^ 2 + a2)) v :=
        ((hd1.add_const a1).add hd2).const_mul sq
      change 0 ≤ deriv (fun x => sq * q x) v
      rw [hd.deriv]
      exact hq_sign v hvm
  let S : Set ℝ := {v ∈ Set.Icc A B | |q v| ≤ lam}
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S := by
      have h1 : S = Set.Icc A B ∩ (fun v => |q v|) ⁻¹' Set.Iic lam := rfl
      have h2 : ContinuousOn (fun v => |q v|) (Set.Icc A B) := hq_cont.abs
      exact h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bddB : BddBelow S := ⟨A, fun v hv => hv.1.1⟩
    have hS_bddA : BddAbove S := ⟨B, fun v hv => hv.1.2⟩
    set p : ℝ := sInf S
    set r : ℝ := sSup S
    have hp_mem : p ∈ S := hS_closed.csInf_mem hS hS_bddB
    have hr_mem : r ∈ S := hS_closed.csSup_mem hS hS_bddA
    have hAp : A ≤ p := hp_mem.1.1
    have hpr : p ≤ r := le_csSup hS_bddA hp_mem
    have hrB : r ≤ B := hr_mem.1.2
    -- Split integral into [A, p] + [p, r] + [r, B]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_int A p ⟨le_rfl, hAB⟩ hp_mem.1) (hG_int p r hp_mem.1 hr_mem.1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_int A r ⟨le_rfl, hAB⟩ hr_mem.1) (hG_int r B hr_mem.1 ⟨hAB, le_rfl⟩)
    have htot : (∫ v in A..B, G v) = (∫ v in A..p, G v) + (∫ v in p..r, G v) + (∫ v in r..B, G v) := by
      rw [← hsplit1] at hsplit2
      exact hsplit2.symm
    -- Bound [A, p]
    have hAp_bound : ‖∫ v in A..p, G v‖ ≤ 12 / lam := by
      by_cases hlt : A < p
      · refine ibp_large_q_bound hε0 hA hAp (le_trans (le_trans hpr hrB) hB) hlam hsw hsq
          (fun v hv => hw_sign v ⟨hv.1, le_trans hv.2 (le_trans hpr hrB)⟩)
          (fun v hv => hq_sign v ⟨hv.1, le_trans hv.2 (le_trans hpr hrB)⟩)
          (fun v hv => ?_)
          (fun v hv => hph v ⟨hv.1, le_trans hv.2 (le_trans hpr hrB)⟩)
        rcases eq_or_lt_of_le hv.2 with rfl | hvp
        · -- Continuity from the left: for all x ∈ [A, p), |q x| > lam
          by_contra hlt_p
          push Not at hlt_p
          have hcont_at : ContinuousWithinAt (fun x => |q x|) (Set.Icc A B) p :=
            (hq_cont.abs) p hp_mem.1
          rcases Metric.continuousWithinAt_iff.1 hcont_at (lam - |q p|) (sub_pos.2 hlt_p) with
            ⟨δ, hδ, hδ_prop⟩
          set x : ℝ := max A (p - δ / 2)
          have hx_lt_p : x < p := max_lt hlt (by linarith)
          have hx_mem : x ∈ Set.Icc A B := ⟨le_max_left _ _, le_trans hx_lt_p.le (le_trans hpr hrB)⟩
          have hx_dist : dist x p < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx_lt_p)]
            have : p - δ / 2 ≤ x := le_max_right _ _
            linarith
          have hx_lt_lam : |q x| < lam := by
            have h := hδ_prop hx_mem hx_dist
            rw [Real.dist_eq] at h
            linarith [(abs_lt.1 h).2]
          have hx_S : x ∈ S := ⟨hx_mem, hx_lt_lam.le⟩
          exact not_le.2 hx_lt_p (csInf_le hS_bddB hx_S)
        · by_contra hle
          push Not at hle
          have hv_S : v ∈ S := ⟨⟨hv.1, le_trans hv.2 (le_trans hpr hrB)⟩, hle.le⟩
          exact not_le.2 hvp (csInf_le hS_bddB hv_S)
      · have heq : A = p := le_antisymm hAp (not_lt.1 hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        positivity
    -- Bound [r, B]
    have hrB_bound : ‖∫ v in r..B, G v‖ ≤ 12 / lam := by
      by_cases hlt : r < B
      · refine ibp_large_q_bound hε0 (le_trans hA (le_trans hAp hpr)) hrB hB hlam hsw hsq
          (fun v hv => hw_sign v ⟨le_trans (le_trans hAp hpr) hv.1, hv.2⟩)
          (fun v hv => hq_sign v ⟨le_trans (le_trans hAp hpr) hv.1, hv.2⟩)
          (fun v hv => ?_)
          (fun v hv => hph v ⟨le_trans (le_trans hAp hpr) hv.1, hv.2⟩)
        rcases eq_or_lt_of_le hv.1 with rfl | hrv
        · by_contra hlt_r
          push Not at hlt_r
          have hcont_at : ContinuousWithinAt (fun x => |q x|) (Set.Icc A B) r :=
            (hq_cont.abs) r hr_mem.1
          rcases Metric.continuousWithinAt_iff.1 hcont_at (lam - |q r|) (sub_pos.2 hlt_r) with
            ⟨δ, hδ, hδ_prop⟩
          set x : ℝ := min B (r + δ / 2)
          have hr_lt_x : r < x := lt_min hlt (by linarith)
          have hx_mem : x ∈ Set.Icc A B := ⟨le_trans (le_trans hAp hpr) hr_lt_x.le, min_le_left _ _⟩
          have hx_dist : dist x r < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr_lt_x)]
            have : x ≤ r + δ / 2 := min_le_right _ _
            linarith
          have hx_lt_lam : |q x| < lam := by
            have h := hδ_prop hx_mem hx_dist
            rw [Real.dist_eq] at h
            linarith [(abs_lt.1 h).2]
          have hx_S : x ∈ S := ⟨hx_mem, hx_lt_lam.le⟩
          exact not_le.2 hr_lt_x (le_csSup hS_bddA hx_S)
        · by_contra hle
          push Not at hle
          have hv_S : v ∈ S := ⟨⟨le_trans (le_trans hAp hpr) hv.1, hv.2⟩, hle.le⟩
          exact not_le.2 hrv (le_csSup hS_bddA hv_S)
      · have heq : r = B := le_antisymm hrB (not_lt.1 hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        positivity
    -- Bound [p, r]
    have hpr_q : ∀ v ∈ Set.Icc p r, |q v| ≤ lam := by
      intro v hv
      have hvm : v ∈ Set.Icc A B := ⟨le_trans hAp hv.1, le_trans hv.2 hrB⟩
      have h1 : sq * q p ≤ sq * q v := hq_mono hp_mem.1 hvm hv.1
      have h2 : sq * q v ≤ sq * q r := hq_mono hvm hr_mem.1 hv.2
      have habs_p : |sq * q p| ≤ lam := by
        rw [abs_mul]; rcases hsq with rfl | rfl <;> simpa using hp_mem.2
      have habs_r : |sq * q r| ≤ lam := by
        rw [abs_mul]; rcases hsq with rfl | rfl <;> simpa using hr_mem.2
      have habs_v : |sq * q v| ≤ lam := by
        rw [abs_le] at habs_p habs_r ⊢
        constructor <;> linarith
      rw [abs_mul] at habs_v
      rcases hsq with rfl | rfl <;> simpa using habs_v
    have hratio : r ≤ 36 * p :=
      ratio_le_of_abs_q_le ha1 (by linarith) hpr hpr_q
    have hpr_bound : ‖∫ v in p..r, G v‖ ≤ Real.log 36 := by
      have hp_pos : 0 < p := by linarith
      have hr_pos : 0 < r := by linarith
      have hG_norm : ∀ v ∈ Set.Icc p r, ‖G v‖ ≤ v⁻¹ := by
        intro v hv
        have hv_pos : 0 < v := by linarith [hv.1, hp_pos]
        simp only [G, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hV1 : ‖Complex.exp (Complex.I * (ph v : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [hV1, mul_one, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
        have hsq_ge : v ≤ Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) := by
          conv_lhs => rw [← Real.sqrt_sq hv_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε * v)])
        exact inv_anti₀ hv_pos hsq_ge
      have hcont_inv : ContinuousOn (fun v : ℝ => v⁻¹) (Set.uIcc p r) := by
        rw [Set.uIcc_of_le hpr]
        exact continuousOn_id.inv₀ fun v hv => (by linarith [hv.1, hp_pos] : (0 : ℝ) < v).ne'
      have hcont_Gn : ContinuousOn (fun v => ‖G v‖) (Set.uIcc p r) := by
        refine (hG_cont.norm).mono ?_
        rw [Set.uIcc_of_le hpr]
        exact Set.Icc_subset_Icc hAp hrB
      calc ‖∫ v in p..r, G v‖
          ≤ ∫ v in p..r, ‖G v‖ := intervalIntegral.norm_integral_le_integral_norm hpr
        _ ≤ ∫ v in p..r, v⁻¹ :=
            intervalIntegral.integral_mono_on hpr hcont_Gn.intervalIntegrable
              hcont_inv.intervalIntegrable hG_norm
        _ = Real.log (r / p) := by
            rw [integral_inv_of_pos hp_pos hr_pos]
        _ ≤ Real.log 36 := by
            refine Real.log_le_log (div_pos hr_pos hp_pos) ?_
            rw [div_le_iff₀ hp_pos]
            exact hratio
    calc ‖∫ v in A..B, G v‖
        = ‖(∫ v in A..p, G v) + (∫ v in p..r, G v) + (∫ v in r..B, G v)‖ := by rw [htot]
      _ ≤ ‖(∫ v in A..p, G v) + (∫ v in p..r, G v)‖ + ‖∫ v in r..B, G v‖ := norm_add_le _ _
      _ ≤ (‖∫ v in A..p, G v‖ + ‖∫ v in p..r, G v‖) + ‖∫ v in r..B, G v‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (12 / lam + Real.log 36) + 12 / lam :=
          add_le_add (add_le_add hAp_bound hpr_bound) hrB_bound
      _ = 48 / |a1| + Real.log 36 := by simp only [lam]; ring
  · -- S is empty: |q v| > lam on all of [A, B]
    have hlarge : ∀ v ∈ Set.Icc A B, lam ≤ |q v| := by
      intro v hv
      by_contra hlt
      push Not at hlt
      exact hS ⟨v, hv, hlt.le⟩
    have hbound := ibp_large_q_bound hε0 hA hAB hB hlam hsw hsq hw_sign hq_sign hlarge hph
    have hlog36 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
    have h48 : 12 / lam ≤ 48 / |a1| := by
      simp only [lam]
      have : 0 < |a1| := abs_pos.2 ha1
      field_simp [this.ne']
      linarith
    linarith

private lemma split_q_monotone_bound {ε a0 a1 a2 A B sw : ℝ} {ph : ℝ → ℝ}
    (hε0 : 0 < ε) (hA : 1 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1 / ε)
    (ha1 : a1 ≠ 0) (hsw : sw = 1 ∨ sw = -1)
    (hw_sign : ∀ v ∈ Set.Icc A B, 0 ≤ sw * ((1 - ε ^ 2 * v ^ 4) /
      (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) * Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))))
    (hph : ∀ v ∈ Set.Icc A B, HasDerivAt ph
      ((a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v) :
    ‖∫ v in A..B,
        ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (ph v : ℂ))‖ ≤ 2 * (48 / |a1| + Real.log 36) := by
  let G : ℝ → ℂ := fun v =>
    ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))
  have hBpos : 0 ≤ 48 / |a1| + Real.log 36 := by
    have : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
    positivity
  by_cases hprod : a0 * a2 ≤ 0
  · -- -a0/v^2 + a2 has constant sign on [A, B]
    by_cases hsign1 : ∀ v ∈ Set.Icc A B, 0 ≤ (-a0 / v ^ 2 + a2)
    · have hb := monotone_interval_bound hε0 hA hAB hB ha1 hsw (Or.inl rfl) hw_sign
        (fun v hv => by simpa using hsign1 v hv) hph
      linarith
    · have hsign2 : ∀ v ∈ Set.Icc A B, 0 ≤ (-1) * (-a0 / v ^ 2 + a2) := by
        intro v hv
        have hv2 : 0 < v ^ 2 := sq_pos_of_pos (by linarith [hv.1])
        rcases le_or_gt a2 0 with ha2 | ha2
        · rcases lt_or_eq_of_le ha2 with hneg | rfl
          · have ha0 : 0 ≤ a0 := by nlinarith
            have : -a0 / v ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hv2.le
            linarith
          · push Not at hsign1
            rcases hsign1 with ⟨v0, hv0, hlt⟩
            have hv02 : 0 < v0 ^ 2 := sq_pos_of_pos (by linarith [hv0.1])
            have ha0 : 0 ≤ a0 := by
              have : -a0 / v0 ^ 2 < 0 := by linarith
              have := (div_neg_iff.1 this).resolve_left (fun h => not_lt.2 hv02.le h.2)
              linarith
            have : -a0 / v ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hv2.le
            linarith
        · have ha0 : a0 ≤ 0 := by nlinarith
          exfalso; apply hsign1; intro w hw
          have hw2 : 0 < w ^ 2 := sq_pos_of_pos (by linarith [hw.1])
          have : 0 ≤ -a0 / w ^ 2 := div_nonneg (by linarith) hw2.le
          linarith
      have hb := monotone_interval_bound hε0 hA hAB hB ha1 hsw (Or.inr rfl) hw_sign hsign2 hph
      linarith
  · -- a0 * a2 > 0: split at m = max A (min B (sqrt (a0 / a2)))
    push Not at hprod
    have ha2_ne : a2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hdiv_pos : 0 < a0 / a2 := by
      rcases lt_or_gt_of_ne ha2_ne with h | h
      · exact div_pos_of_neg_of_neg (by nlinarith) h
      · exact div_pos (by nlinarith) h
    set vq : ℝ := Real.sqrt (a0 / a2)
    set m : ℝ := max A (min B vq)
    have hAm : A ≤ m := le_max_left _ _
    have hmB : m ≤ B := max_le hAB (min_le_left _ _)
    have hG_cont : ContinuousOn G (Set.Icc A B) := by
      have hphc : ContinuousOn ph (Set.Icc A B) := fun v hv => (hph v hv).continuousAt.continuousWithinAt
      have hsqc : ContinuousOn (fun v : ℝ => Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))
          (Set.Icc A B) := by fun_prop
      exact ((Complex.continuous_ofReal.comp_continuousOn hsqc).inv₀ fun v _ =>
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne').mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hphc)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.mono (by rw [Set.uIcc_of_le hAm]; exact Set.Icc_subset_Icc le_rfl hmB)).intervalIntegrable (μ := volume))
      ((hG_cont.mono (by rw [Set.uIcc_of_le hmB]; exact Set.Icc_subset_Icc hAm le_rfl)).intervalIntegrable (μ := volume))
    have hvq_sq : vq ^ 2 = a0 / a2 := Real.sq_sqrt hdiv_pos.le
    -- Determine sign of a2
    have ha2_ne : a2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
    -- On [A, m]: either A = m or v ≤ vq
    have hleft_bound : ‖∫ v in A..m, G v‖ ≤ 48 / |a1| + Real.log 36 := by
      by_cases hlt : A < m
      · have hm_le_vq : m ≤ vq := by
          have : m = min B vq := max_eq_right_of_lt (by
            by_contra hle; push Not at hle
            have : m = A := max_eq_left hle
            linarith)
          rw [this]; exact min_le_right _ _
        rcases lt_or_gt_of_ne ha2_ne with ha2 | ha2
        · refine monotone_interval_bound hε0 hA hAm (le_trans hmB hB) ha1 hsw (Or.inl rfl)
            (fun v hv => hw_sign v ⟨hv.1, le_trans hv.2 hmB⟩)
            (fun v hv => ?_) (fun v hv => hph v ⟨hv.1, le_trans hv.2 hmB⟩)
          have hv_pos : 0 < v := by linarith [hv.1]
          have hv2_le : v ^ 2 ≤ a0 / a2 := by
            rw [← hvq_sq]; exact sq_le_sq' (by linarith) (le_trans hv.2 hm_le_vq)
          have hmul : a0 ≤ a2 * v ^ 2 := by
            have := mul_le_mul_of_nonpos_left hv2_le ha2.le
            rwa [mul_div_cancel₀ _ ha2.ne] at this
          rw [one_mul, div_add' _ _ _ (sq_pos_of_pos hv_pos).ne']
          exact div_nonneg (by linarith) (sq_pos_of_pos hv_pos).le
        · refine monotone_interval_bound hε0 hA hAm (le_trans hmB hB) ha1 hsw (Or.inr rfl)
            (fun v hv => hw_sign v ⟨hv.1, le_trans hv.2 hmB⟩)
            (fun v hv => ?_) (fun v hv => hph v ⟨hv.1, le_trans hv.2 hmB⟩)
          have hv_pos : 0 < v := by linarith [hv.1]
          have hv2_le : v ^ 2 ≤ a0 / a2 := by
            rw [← hvq_sq]; exact sq_le_sq' (by linarith) (le_trans hv.2 hm_le_vq)
          have hmul : a2 * v ^ 2 ≤ a0 := by
            have := mul_le_mul_of_nonneg_left hv2_le ha2.le
            rwa [mul_div_cancel₀ _ ha2.ne'] at this
          have hnum : -a0 / v ^ 2 + a2 ≤ 0 := by
            rw [div_add' _ _ _ (sq_pos_of_pos hv_pos).ne']
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_pos_of_pos hv_pos).le
          linarith
      · have heq : A = m := le_antisymm hAm (not_lt.1 hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        exact hBpos
    -- On [m, B]: either m = B or vq ≤ v
    have hright_bound : ‖∫ v in m..B, G v‖ ≤ 48 / |a1| + Real.log 36 := by
      by_cases hlt : m < B
      · have hvq_le_m : vq ≤ m := by
          have hmin : min B vq = vq := by
            by_cases hBvq : B ≤ vq
            · have : min B vq = B := min_eq_left hBvq
              have : B ≤ m := by rw [← this]; exact le_max_right _ _
              linarith
            · push Not at hBvq; exact min_eq_right hBvq.le
          rw [← hmin]; exact le_max_right _ _
        rcases lt_or_gt_of_ne ha2_ne with ha2 | ha2
        · refine monotone_interval_bound hε0 (le_trans hA hAm) hmB hB ha1 hsw (Or.inr rfl)
            (fun v hv => hw_sign v ⟨le_trans hAm hv.1, hv.2⟩)
            (fun v hv => ?_) (fun v hv => hph v ⟨le_trans hAm hv.1, hv.2⟩)
          have hv_pos : 0 < v := by linarith [hv.1]
          have hv2_ge : a0 / a2 ≤ v ^ 2 := by
            rw [← hvq_sq]; exact sq_le_sq' (by linarith [Real.sqrt_nonneg (a0 / a2)]) (le_trans hvq_le_m hv.1)
          have hmul : a2 * v ^ 2 ≤ a0 := by
            have := mul_le_mul_of_nonpos_left hv2_ge ha2.le
            rwa [mul_div_cancel₀ _ ha2.ne] at this
          have hnum : -a0 / v ^ 2 + a2 ≤ 0 := by
            rw [div_add' _ _ _ (sq_pos_of_pos hv_pos).ne']
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_pos_of_pos hv_pos).le
          linarith
        · refine monotone_interval_bound hε0 (le_trans hA hAm) hmB hB ha1 hsw (Or.inl rfl)
            (fun v hv => hw_sign v ⟨le_trans hAm hv.1, hv.2⟩)
            (fun v hv => ?_) (fun v hv => hph v ⟨le_trans hAm hv.1, hv.2⟩)
          have hv_pos : 0 < v := by linarith [hv.1]
          have hv2_ge : a0 / a2 ≤ v ^ 2 := by
            rw [← hvq_sq]; exact sq_le_sq' (by linarith [Real.sqrt_nonneg (a0 / a2)]) (le_trans hvq_le_m hv.1)
          have hmul : a0 ≤ a2 * v ^ 2 := by
            have := mul_le_mul_of_nonneg_left hv2_ge ha2.le
            rwa [mul_div_cancel₀ _ ha2.ne'] at this
          rw [one_mul, div_add' _ _ _ (sq_pos_of_pos hv_pos).ne']
          exact div_nonneg (by linarith) (sq_pos_of_pos hv_pos).le
      · have heq : m = B := le_antisymm hmB (not_lt.1 hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        exact hBpos
    calc ‖∫ v in A..B, G v‖
        = ‖(∫ v in A..m, G v) + (∫ v in m..B, G v)‖ := by rw [← hsplit]
      _ ≤ ‖∫ v in A..m, G v‖ + ‖∫ v in m..B, G v‖ := norm_add_le _ _
      _ ≤ (48 / |a1| + Real.log 36) + (48 / |a1| + Real.log 36) :=
          add_le_add hleft_bound hright_bound
      _ = 2 * (48 / |a1| + Real.log 36) := by ring

private lemma pos_band_bound {ε a0 a1 a2 : ℝ} {ph : ℝ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha1 : a1 ≠ 0)
    (hph : ∀ v ∈ Set.Icc 1 (1 / ε), HasDerivAt ph
      ((a0 + a1 * v + a2 * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v) :
    ‖∫ v in (1 : ℝ)..(1 / ε),
        ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (ph v : ℂ))‖ ≤ 4 * (48 / |a1| + Real.log 36) := by
  let G : ℝ → ℂ := fun v =>
    ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))
  set m : ℝ := 1 / Real.sqrt ε
  have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hsε_lt1 : Real.sqrt ε < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hε0.le hε1
  have h1m : 1 ≤ m := by
    simp only [m]; rw [one_le_div hsε_pos]; exact hsε_lt1.le
  have hmε : m ≤ 1 / ε := by
    simp only [m]
    rw [div_le_div_iff₀ hsε_pos hε0, one_mul, one_mul]
    have : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
    nlinarith
  have hG_cont : ContinuousOn G (Set.Icc 1 (1 / ε)) := by
    have hphc : ContinuousOn ph (Set.Icc 1 (1 / ε)) := fun v hv => (hph v hv).continuousAt.continuousWithinAt
    have hsqc : ContinuousOn (fun v : ℝ => Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))
        (Set.Icc 1 (1 / ε)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp_continuousOn hsqc).inv₀ fun v _ =>
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne').mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hphc)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hG_cont.mono (by rw [Set.uIcc_of_le h1m]; exact Set.Icc_subset_Icc le_rfl hmε)).intervalIntegrable (μ := volume))
    ((hG_cont.mono (by rw [Set.uIcc_of_le hmε]; exact Set.Icc_subset_Icc h1m le_rfl)).intervalIntegrable (μ := volume))
  have hleft := split_q_monotone_bound hε0 le_rfl h1m hmε ha1 (Or.inl rfl)
    (fun v hv => by
      rw [one_mul]
      refine div_nonneg ?_ (by positivity)
      have hv_pos : 0 ≤ v := by linarith [hv.1]
      have hle : v ≤ 1 / Real.sqrt ε := hv.2
      have hsq : v ^ 2 ≤ 1 / ε := by
        have h1 : v ^ 2 ≤ (1 / Real.sqrt ε) ^ 2 := sq_le_sq' (by linarith) hle
        rw [div_pow, one_pow, Real.sq_sqrt hε0.le] at h1
        exact h1
      have h4 : ε * v ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hsq hε0.le
        rwa [mul_one_div_cancel hε0.ne'] at this
      have : (ε * v ^ 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε0.le (sq_nonneg v)]
      linarith [show ε ^ 2 * v ^ 4 = (ε * v ^ 2) ^ 2 by ring])
    (fun v hv => hph v ⟨hv.1, le_trans hv.2 hmε⟩)
  have hright := split_q_monotone_bound hε0 h1m hmε le_rfl ha1 (Or.inr rfl)
    (fun v hv => by
      have hge : 1 / Real.sqrt ε ≤ v := hv.1
      have hsq : 1 / ε ≤ v ^ 2 := by
        have h1 : (1 / Real.sqrt ε) ^ 2 ≤ v ^ 2 := sq_le_sq' (by linarith) hge
        rw [div_pow, one_pow, Real.sq_sqrt hε0.le] at h1
        exact h1
      have h4 : 1 ≤ ε * v ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hε0.le
        rwa [mul_one_div_cancel hε0.ne'] at this
      have h5 : 1 ≤ ε ^ 2 * v ^ 4 := by
        have : 1 ≤ (ε * v ^ 2) ^ 2 := by nlinarith
        linarith [show ε ^ 2 * v ^ 4 = (ε * v ^ 2) ^ 2 by ring]
      have hdiv : (1 - ε ^ 2 * v ^ 4) /
          (((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) * Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith)
    (fun v hv => hph v ⟨le_trans h1m hv.1, hv.2⟩)
  calc ‖∫ v in (1 : ℝ)..(1 / ε), G v‖
      = ‖(∫ v in (1 : ℝ)..m, G v) + (∫ v in m..(1 / ε), G v)‖ := by rw [← hsplit]
    _ ≤ ‖∫ v in (1 : ℝ)..m, G v‖ + ‖∫ v in m..(1 / ε), G v‖ := norm_add_le _ _
    _ ≤ 2 * (48 / |a1| + Real.log 36) + 2 * (48 / |a1| + Real.log 36) :=
        add_le_add hleft hright
    _ = 4 * (48 / |a1| + Real.log 36) := by ring

private lemma full_R_bound (γ : ℝ) (hγ : γ ≠ 0) (n : ℤ) (k : ℕ)
    {s : ℝ} (hs_lo : 1 / 2 < s) (hs_hi : s < 1) {R : ℝ}
    (hR : 1 / ((1 - s) / (1 + s)) < R) :
    ‖∫ v in (-R)..R,
        ((Real.sqrt ((1 + v ^ 2) * (1 + ((1 - s) / (1 + s)) ^ 2 * v ^ 2)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (phase γ n k s (θMap ((1 - s) / (1 + s)) v) : ℂ))‖ ≤
      4 + 8 * (48 / |γ| + Real.log 36) := by
  set ε : ℝ := (1 - s) / (1 + s)
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := sub_pos.2 hs_hi
  have h1ps : 0 < 1 + s := by linarith
  have hε0 : 0 < ε := div_pos h1s h1ps
  have hε1 : ε < 1 := by
    simp only [ε]; rw [div_lt_one h1ps]; linarith
  have h1_le_invε : 1 ≤ 1 / ε := by
    rw [one_le_div hε0]; exact hε1.le
  let ph : ℝ → ℝ := fun v => phase γ n k s (θMap ε v)
  let G : ℝ → ℂ := fun v =>
    ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) * Complex.exp (Complex.I * (ph v : ℂ))
  have hph_deriv : ∀ v : ℝ, HasDerivAt ph
      ((c0 n k s + c1 γ s * v + c2 n k s * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v :=
    fun v => hasDerivAt_phase_θMap γ n k hs0 hs_hi v
  have hG_cont : Continuous G := by
    have hphc : Continuous ph := continuous_iff_continuousAt.2 fun v => (hph_deriv v).continuousAt
    have hsqc : Continuous (fun v : ℝ => Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) := by
      fun_prop
    exact ((Complex.continuous_ofReal.comp hsqc).inv₀ fun v =>
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne').mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hphc)))
  have hG_int : ∀ x y : ℝ, IntervalIntegrable G volume x y := fun x y => hG_cont.intervalIntegrable x y
  -- Split [-R, R] into 5 pieces: [-R, -1/ε], [-1/ε, -1], [-1, 1], [1, 1/ε], [1/ε, R]
  have hsplit : (∫ v in (-R)..R, G v) =
      (∫ v in (-R)..(-(1 / ε)), G v) +
      (∫ v in (-(1 / ε))..(-1 : ℝ), G v) +
      (∫ v in (-1 : ℝ)..(1 : ℝ), G v) +
      (∫ v in (1 : ℝ)..(1 / ε), G v) +
      (∫ v in (1 / ε)..R, G v) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-R) (-(1 / ε))) (hG_int (-(1 / ε)) (-1))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-R) (-1)) (hG_int (-1) 1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-R) 1) (hG_int 1 (1 / ε))
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hG_int (-R) (1 / ε)) (hG_int (1 / ε) R)
    rw [← s4, ← s3, ← s2, ← s1]
  -- Lower bound on |c1 γ s| ≥ |γ|
  have hc1_ge : |γ| ≤ |c1 γ s| := by
    unfold c1
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos hs0, abs_of_pos (sq_pos_of_pos (by linarith : (0 : ℝ) < s + 1))]
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < s + 1))]
    have hnum : (s + 1) ^ 2 ≤ 8 * s := by nlinarith
    have hγp : 0 ≤ |γ| := abs_nonneg γ
    nlinarith
  have hc1_ne : c1 γ s ≠ 0 := by
    intro h; rw [h, abs_zero] at hc1_ge
    exact not_le.2 (abs_pos.2 hγ) hc1_ge
  have h48_le : 48 / |c1 γ s| ≤ 48 / |γ| :=
    div_le_div_of_nonneg_left (by norm_num) (abs_pos.2 hγ) hc1_ge
  -- Piece 3: [-1, 1] ≤ 2
  have hmid : ‖∫ v in (-1 : ℝ)..(1 : ℝ), G v‖ ≤ 2 := by
    have hG_le1 : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ‖G v‖ ≤ 1 := by
      intro v _
      simp only [G, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hV1 : ‖Complex.exp (Complex.I * (ph v : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hV1, mul_one, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
      have hge1 : 1 ≤ Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v, sq_nonneg (ε * v)])
      exact inv_le_one_of_one_le₀ hge1
    calc ‖∫ v in (-1 : ℝ)..(1 : ℝ), G v‖
        ≤ ∫ v in (-1 : ℝ)..(1 : ℝ), ‖G v‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _ in (-1 : ℝ)..(1 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hG_cont.norm.intervalIntegrable (-1) 1)
            intervalIntegrable_const hG_le1
      _ = 2 := by simp; norm_num
  -- Piece 5: [1/ε, R] ≤ 1
  have htail_pos : ‖∫ v in (1 / ε)..R, G v‖ ≤ 1 := by
    have hinvε_pos : 0 < 1 / ε := div_pos one_pos hε0
    have hR_pos : 0 < R := lt_trans hinvε_pos hR
    have hG_tail : ∀ v ∈ Set.Icc (1 / ε) R, ‖G v‖ ≤ (1 / ε) * (v ^ 2)⁻¹ := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hinvε_pos hv.1
      simp only [G, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hV1 : ‖Complex.exp (Complex.I * (ph v : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hV1, mul_one, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
      have hge : ε * v ^ 2 ≤ Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) := by
        conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε * v ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v, sq_nonneg (ε * v)])
      calc (Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹
          ≤ (ε * v ^ 2)⁻¹ := inv_anti₀ (by positivity) hge
        _ = (1 / ε) * (v ^ 2)⁻¹ := by rw [mul_inv, one_div]
    have hd_inv : ∀ v ∈ Set.uIcc (1 / ε) R, HasDerivAt (fun x : ℝ => -(x⁻¹)) ((v ^ 2)⁻¹) v := by
      intro v hv
      rw [Set.uIcc_of_le hR.le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hinvε_pos hv.1
      exact (((hasDerivAt_id v).inv hv_pos.ne').neg).congr_deriv (by dsimp; ring)
    have hcont_inv2 : ContinuousOn (fun v : ℝ => (v ^ 2)⁻¹) (Set.uIcc (1 / ε) R) := by
      rw [Set.uIcc_of_le hR.le]
      exact (continuousOn_id.pow 2).inv₀ fun v hv => (sq_pos_of_pos (lt_of_lt_of_le hinvε_pos hv.1)).ne'
    calc ‖∫ v in (1 / ε)..R, G v‖
        ≤ ∫ v in (1 / ε)..R, ‖G v‖ := intervalIntegral.norm_integral_le_integral_norm hR.le
      _ ≤ ∫ v in (1 / ε)..R, (1 / ε) * (v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hR.le (hG_cont.norm.intervalIntegrable (1 / ε) R)
            (continuousOn_const.mul hcont_inv2).intervalIntegrable hG_tail
      _ = (1 / ε) * (-(R⁻¹) - -((1 / ε)⁻¹)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hcont_inv2.intervalIntegrable]
      _ = 1 - (1 / ε) * R⁻¹ := by
          field_simp [hε0.ne', hR_pos.ne']; ring
      _ ≤ 1 := by
          have : 0 ≤ (1 / ε) * R⁻¹ := by positivity
          linarith
  -- Piece 1: [-R, -1/ε] ≤ 1 (by v ↦ -v)
  have htail_neg : ‖∫ v in (-R)..(-(1 / ε)), G v‖ ≤ 1 := by
    have hinvε_pos : 0 < 1 / ε := div_pos one_pos hε0
    have hR_pos : 0 < R := lt_trans hinvε_pos hR
    have hneg_eq : (∫ v in (-R)..(-(1 / ε)), G v) = ∫ v in (1 / ε)..R, G (-v) := by
      have h := intervalIntegral.integral_comp_neg G (a := 1 / ε) (b := R)
      exact h.symm
    rw [hneg_eq]
    have hG_tail : ∀ v ∈ Set.Icc (1 / ε) R, ‖G (-v)‖ ≤ (1 / ε) * (v ^ 2)⁻¹ := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hinvε_pos hv.1
      simp only [G, neg_sq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hV1 : ‖Complex.exp (Complex.I * (ph (-v) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hV1, mul_one, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
      have hge : ε * v ^ 2 ≤ Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)) := by
        conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε * v ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v, sq_nonneg (ε * v)])
      calc (Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹
          ≤ (ε * v ^ 2)⁻¹ := inv_anti₀ (by positivity) hge
        _ = (1 / ε) * (v ^ 2)⁻¹ := by rw [mul_inv, one_div]
    have hd_inv : ∀ v ∈ Set.uIcc (1 / ε) R, HasDerivAt (fun x : ℝ => -(x⁻¹)) ((v ^ 2)⁻¹) v := by
      intro v hv
      rw [Set.uIcc_of_le hR.le] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hinvε_pos hv.1
      exact (((hasDerivAt_id v).inv hv_pos.ne').neg).congr_deriv (by dsimp; ring)
    have hcont_inv2 : ContinuousOn (fun v : ℝ => (v ^ 2)⁻¹) (Set.uIcc (1 / ε) R) := by
      rw [Set.uIcc_of_le hR.le]
      exact (continuousOn_id.pow 2).inv₀ fun v hv => (sq_pos_of_pos (lt_of_lt_of_le hinvε_pos hv.1)).ne'
    calc ‖∫ v in (1 / ε)..R, G (-v)‖
        ≤ ∫ v in (1 / ε)..R, ‖G (-v)‖ := intervalIntegral.norm_integral_le_integral_norm hR.le
      _ ≤ ∫ v in (1 / ε)..R, (1 / ε) * (v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hR.le
            ((hG_cont.comp continuous_neg).norm.intervalIntegrable (1 / ε) R)
            (continuousOn_const.mul hcont_inv2).intervalIntegrable hG_tail
      _ = (1 / ε) * (-(R⁻¹) - -((1 / ε)⁻¹)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hcont_inv2.intervalIntegrable]
      _ = 1 - (1 / ε) * R⁻¹ := by
          field_simp [hε0.ne', hR_pos.ne']; ring
      _ ≤ 1 := by
          have : 0 ≤ (1 / ε) * R⁻¹ := by positivity
          linarith
  -- Piece 4: [1, 1/ε]
  have hpos_band : ‖∫ v in (1 : ℝ)..(1 / ε), G v‖ ≤ 4 * (48 / |γ| + Real.log 36) := by
    have h := pos_band_bound hε0 hε1 hc1_ne (fun v _ => hph_deriv v)
    linarith
  -- Piece 2: [-1/ε, -1] (by v ↦ -v)
  have hneg_band : ‖∫ v in (-(1 / ε))..(-1 : ℝ), G v‖ ≤ 4 * (48 / |γ| + Real.log 36) := by
    have hneg_eq : (∫ v in (-(1 / ε))..(-1 : ℝ), G v) =
        ∫ v in (1 : ℝ)..(1 / ε),
          ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
            Complex.exp (Complex.I * (ph (-v) : ℂ)) := by
      have h := intervalIntegral.integral_comp_neg G (a := 1) (b := 1 / ε)
      rw [← h]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp [G]
    rw [hneg_eq]
    have hph_neg : ∀ v ∈ Set.Icc (1 : ℝ) (1 / ε), HasDerivAt (fun x => ph (-x))
        ((-c0 n k s + c1 γ s * v + (-c2 n k s) * v ^ 2) / ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2))) v := by
      intro v _
      exact ((hph_deriv (-v)).comp v (hasDerivAt_neg v)).congr_deriv (by ring)
    have h := pos_band_bound hε0 hε1 hc1_ne hph_neg
    linarith
  calc ‖∫ v in (-R)..R, G v‖
      = ‖(∫ v in (-R)..(-(1 / ε)), G v) +
          (∫ v in (-(1 / ε))..(-1 : ℝ), G v) +
          (∫ v in (-1 : ℝ)..(1 : ℝ), G v) +
          (∫ v in (1 : ℝ)..(1 / ε), G v) +
          (∫ v in (1 / ε)..R, G v)‖ := by rw [hsplit]
    _ ≤ ‖∫ v in (-R)..(-(1 / ε)), G v‖ + ‖∫ v in (-(1 / ε))..(-1 : ℝ), G v‖ +
        ‖∫ v in (-1 : ℝ)..(1 : ℝ), G v‖ + ‖∫ v in (1 : ℝ)..(1 / ε), G v‖ +
        ‖∫ v in (1 / ε)..R, G v‖ := by
        have t1 := norm_add_le
          ((∫ v in (-R)..(-(1 / ε)), G v) + (∫ v in (-(1 / ε))..(-1 : ℝ), G v) +
            (∫ v in (-1 : ℝ)..(1 : ℝ), G v) + (∫ v in (1 : ℝ)..(1 / ε), G v))
          (∫ v in (1 / ε)..R, G v)
        have t2 := norm_add_le
          ((∫ v in (-R)..(-(1 / ε)), G v) + (∫ v in (-(1 / ε))..(-1 : ℝ), G v) +
            (∫ v in (-1 : ℝ)..(1 : ℝ), G v))
          (∫ v in (1 : ℝ)..(1 / ε), G v)
        have t3 := norm_add_le
          ((∫ v in (-R)..(-(1 / ε)), G v) + (∫ v in (-(1 / ε))..(-1 : ℝ), G v))
          (∫ v in (-1 : ℝ)..(1 : ℝ), G v)
        have t4 := norm_add_le
          (∫ v in (-R)..(-(1 / ε)), G v) (∫ v in (-(1 / ε))..(-1 : ℝ), G v)
        linarith
    _ ≤ 1 + 4 * (48 / |γ| + Real.log 36) + 2 + 4 * (48 / |γ| + Real.log 36) + 1 := by linarith
    _ = 4 + 8 * (48 / |γ| + Real.log 36) := by ring

/-! ### Main Theorem -/

theorem main_proof :
    ∀ a : ℂ, a.re = 1 / 2 → a.im ≠ 0 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, t₀ < t → t < 1 → ∀ n : ℤ, ∀ k : ℕ, ‖A a n k t‖ ≤ C := by
  intro a hare haim
  refine ⟨1 / 4, by norm_num, by norm_num, 4 + 8 * (48 / |a.im| + Real.log 36), ?_, ?_⟩
  · have hlog : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
    have him : 0 < |a.im| := abs_pos.2 haim
    positivity
  · intro t ht0 ht1 n k
    have ht_pos : 0 < t := by linarith
    set s : ℝ := Real.sqrt t
    have hs_lo : 1 / 2 < s := by
      have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) ht0
    have hs_hi : s < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht_pos.le ht1
    have hs0 : 0 < s := by linarith
    set ε : ℝ := (1 - s) / (1 + s)
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    -- Polar integral representation of A a n k t
    let H : ℝ → ℂ := fun θ => ((rad s θ)⁻¹ : ℂ) * Complex.exp (Complex.I * (phase a.im n k s θ : ℂ))
    have hA_eq : A a n k t = ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (-Real.pi)..Real.pi, H θ := by
      rw [integral_rep_A a n k t ht_pos ht1]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      exact integrand_eq_polar a hare n k hs0.le hs_hi θ
    -- Continuity of H on ℝ
    have hH_cont : Continuous H := by
      have hr_cont : Continuous (rad s) :=
        Real.continuous_sqrt.comp (by fun_prop)
      have ha_cont : Continuous (ang s) :=
        Real.continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop)
          fun θ => (one_sub_s_cos_pos hs_hi hs0.le θ).ne')
      have hph_cont : Continuous (phase a.im n k s) := by
        unfold phase
        exact ((continuous_const.mul (hr_cont.log fun θ => (rad_pos hs0.le hs_hi θ).ne')).sub
          (continuous_const.mul ha_cont)).sub (continuous_const.mul continuous_id)
      exact ((Complex.continuous_ofReal.comp hr_cont).inv₀ fun θ =>
          Complex.ofReal_ne_zero.2 (rad_pos hs0.le hs_hi θ).ne').mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hph_cont)))
    -- Convergence of ∫_{-θMap ε R}^{θMap ε R} H θ → ∫_{-π}^{π} H θ as R → ∞
    have hθ_tendsto : Tendsto (fun R : ℝ => θMap ε R) atTop (𝓝 Real.pi) := by
      have h1 : Tendsto (fun R : ℝ => ε * R) atTop atTop :=
        Tendsto.const_mul_atTop hε0 tendsto_id
      have h2 : Tendsto (fun R : ℝ => Real.arctan (ε * R)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
      have h3 : Tendsto (fun R : ℝ => 2 * Real.arctan (ε * R)) atTop (𝓝 (2 * (Real.pi / 2))) :=
        h2.const_mul 2
      have hpi2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [hpi2] at h3
      exact h3
    have hprim : Continuous (fun b : ℝ => ∫ θ in (0 : ℝ)..b, H θ) :=
      intervalIntegral.continuous_primitive (μ := volume)
        (fun a b => hH_cont.intervalIntegrable (μ := volume) a b) 0
    have hsym_cont : Continuous (fun b : ℝ => ∫ θ in (-b)..b, H θ) := by
      have heq : (fun b : ℝ => ∫ θ in (-b)..b, H θ) =
          fun b : ℝ => (∫ θ in (0 : ℝ)..b, H θ) - (∫ θ in (0 : ℝ)..(-b), H θ) := by
        ext b
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hH_cont.intervalIntegrable (μ := volume) (-b) 0)
          (hH_cont.intervalIntegrable (μ := volume) 0 b)
        rw [← h, intervalIntegral.integral_symm (-b) 0]
        ring
      rw [heq]
      exact hprim.sub (hprim.comp continuous_neg)
    have hint_tendsto : Tendsto
        (fun R : ℝ => ‖((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (-θMap ε R)..(θMap ε R), H θ‖)
        atTop (𝓝 ‖A a n k t‖) := by
      rw [hA_eq]
      exact ((continuous_const.mul hsym_cont).norm.continuousAt.tendsto).comp hθ_tendsto
    -- Eventually for R > 1/ε, the norm is bounded by C
    have hev : ∀ᶠ R : ℝ in atTop,
        ‖((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (-θMap ε R)..(θMap ε R), H θ‖ ≤
          4 + 8 * (48 / |a.im| + Real.log 36) := by
      filter_upwards [eventually_gt_atTop (1 / ε)] with R hR
      have hR_nonneg : 0 ≤ R := le_trans (div_nonneg zero_le_one hε0.le) hR.le
      rw [integral_θMap_subst a.im n k hs0 hs_hi hR_nonneg, ← mul_assoc, norm_mul]
      have hpref : ‖((2 * Real.pi : ℂ)⁻¹) * ((2 / (1 + s) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos two_pos (by linarith))]
        have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
          have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [h2pi_norm, inv_mul_eq_div, div_le_one (by positivity)]
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have : 2 / (1 + s) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have hboundR := full_R_bound a.im haim n k hs_lo hs_hi hR
      have hC_nonneg : 0 ≤ 4 + 8 * (48 / |a.im| + Real.log 36) := by
        have : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
        positivity
      calc ‖((2 * Real.pi : ℂ)⁻¹) * ((2 / (1 + s) : ℝ) : ℂ)‖ *
            ‖∫ v in (-R)..R,
              ((Real.sqrt ((1 + v ^ 2) * (1 + ε ^ 2 * v ^ 2)))⁻¹ : ℂ) *
                Complex.exp (Complex.I * (phase a.im n k s (θMap ε v) : ℂ))‖
          ≤ 1 * (4 + 8 * (48 / |a.im| + Real.log 36)) :=
            mul_le_mul hpref hboundR (norm_nonneg _) zero_le_one
        _ = 4 + 8 * (48 / |a.im| + Real.log 36) := one_mul _
    exact le_of_tendsto hint_tendsto hev

end OMA.Mo394633Proof

theorem OMA.solution : type_of% @OMA.S_mo_394633.main :=
  OMA.Mo394633Proof.main_proof
