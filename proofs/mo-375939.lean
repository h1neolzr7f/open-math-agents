import OMAStatements.S_mo_375939

-- Problem: Edges in the convex hull of the union of random polygons
-- Upstream: formal-conjectures statements/mo-375939.lean:0 (declaration OMA.S_mo_375939.main)

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace OMA_mo_375939

open OMA.S_mo_375939

/-! ### Part 0: Core auxiliary definitions -/

private noncomputable def φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

private noncomputable def Φ (x : ℝ) : ℝ := (gaussianReal 0 1 (Iio x)).toReal

private noncomputable def fMax (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * φ x * Φ x ^ (n - 1)

private noncomputable def unitNormal (a b : ℝ) (u v : ℝ × ℝ) : ℝ × ℝ :=
  let d₁ := b * v.1 - a * u.1
  let d₂ := b * v.2 - a * u.2
  let r := Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  (d₂ / r, -d₁ / r)

private noncomputable def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

private noncomputable def Jval (n' m' : ℕ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ uv : (ℝ × ℝ) × (ℝ × ℝ),
    (if b * uv.2.1 - a * uv.1.1 ≠ 0 ∨ b * uv.2.2 - a * uv.1.2 ≠ 0 then
      ENNReal.ofReal (Φ (dot2 uv.1 (unitNormal a b uv.1 uv.2)) ^ n' *
        Φ (dot2 uv.2 (unitNormal a b uv.1 uv.2)) ^ m')
    else 0) ∂(gauss2.prod gauss2)

/-! ### Part 1: Elementary Gaussian and integral bounds -/

private lemma φ_eq (x : ℝ) : φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]

private lemma φ_pos (x : ℝ) : 0 < φ x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma φ_nonneg (x : ℝ) : 0 ≤ φ x := (φ_pos x).le

private lemma φ_neg (x : ℝ) : φ (-x) = φ x := by
  simp [φ_eq]

private lemma Φ_nonneg (x : ℝ) : 0 ≤ Φ x := ENNReal.toReal_nonneg

private lemma Φ_le_one (x : ℝ) : Φ x ≤ 1 := by
  unfold Φ
  calc (gaussianReal 0 1 (Iio x)).toReal
      ≤ (gaussianReal 0 1 univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    _ = 1 := by simp

private lemma Φ_eq_integral (x : ℝ) : Φ x = ∫ t in Iio x, φ t := by
  unfold Φ φ
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Iio]
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Iio x) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  simp only [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t)]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iio fun t _ =>
    gaussianPDFReal_nonneg 0 1 t)]

private lemma Φ_zero : Φ 0 = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hIoi : gaussianReal 0 1 (Ioi 0) = gaussianReal 0 1 (Iio 0) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hzero : gaussianReal 0 1 {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hunion : Iio (0 : ℝ) ∪ ({0} ∪ Ioi 0) = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
  have hsum : gaussianReal 0 1 (Iio 0) + gaussianReal 0 1 (Ioi 0) = 1 := by
    have h1 : gaussianReal 0 1 univ = 1 := measure_univ
    rw [← hunion, measure_union, measure_union] at h1
    · rw [hzero, zero_add] at h1
      exact h1
    · simp
    · exact measurableSet_Ioi
    · rw [Set.disjoint_union_right]
      exact ⟨by simp, Set.disjoint_left.2 fun x hx1 hx2 => lt_asymm (mem_Iio.1 hx1) (mem_Ioi.1 hx2)⟩
    · exact (measurableSet_singleton 0).union measurableSet_Ioi
  rw [hIoi, ← two_mul] at hsum
  have h2 : (gaussianReal 0 1 (Iio 0)).toReal * 2 = 1 := by
    have := congr_arg ENNReal.toReal hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
    linarith
  unfold Φ
  linarith

private lemma Φ_mono : Monotone Φ := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

private lemma Φ_eq_add_intervalIntegral (y : ℝ) : Φ y = Φ 0 + ∫ t in (0 : ℝ)..y, φ t := by
  rw [Φ_eq_integral y, Φ_eq_integral 0]
  have hint : Integrable φ volume := integrable_gaussianPDFReal 0 1
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy]
    have hIco : ∫ t in Ioc (0 : ℝ) y, φ t = ∫ t in Ico (0 : ℝ) y, φ t :=
      setIntegral_congr_set Ico_ae_eq_Ioc.symm
    rw [hIco]
    have hunion : Iio (0 : ℝ) ∪ Ico 0 y = Iio y := Iio_union_Ico_eq_Iio hy
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ico 0 y) :=
      Set.disjoint_left.2 fun t ht1 ht2 => not_lt_of_ge ht2.1 ht1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico hint.integrableOn hint.integrableOn]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
    have hIco : ∫ t in Ioc y (0 : ℝ), φ t = ∫ t in Ico y (0 : ℝ), φ t :=
      setIntegral_congr_set Ico_ae_eq_Ioc.symm
    rw [hIco]
    have hunion : Iio y ∪ Ico y (0 : ℝ) = Iio 0 := Iio_union_Ico_eq_Iio hy
    have hdisj : Disjoint (Iio y) (Ico y (0 : ℝ)) :=
      Set.disjoint_left.2 fun t ht1 ht2 => not_lt_of_ge ht2.1 ht1
    have hsum := setIntegral_union hdisj measurableSet_Ico
      (hint.integrableOn (s := Iio y)) (hint.integrableOn (s := Ico y 0))
    rw [hunion] at hsum
    linarith

private lemma hasDerivAt_Φ (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have hderiv : HasDerivAt (fun y => Φ 0 + ∫ t in (0 : ℝ)..y, φ t) (φ x) x := by
    have hc : Continuous φ := by
      unfold φ gaussianPDFReal
      fun_prop
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x))
      hc.continuousAt).const_add (Φ 0)
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall Φ_eq_add_intervalIntegral)

private lemma φ_le_two_fifths (x : ℝ) : φ x ≤ 2 / 5 := by
  rw [φ_eq]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) (by norm_num)]
    linarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 2 / 5 := by linarith

private lemma Φ_le_seven_tenths {x : ℝ} (hx : x ≤ 1 / 2) : Φ x ≤ 7 / 10 := by
  have hhalf : Φ (1 / 2) ≤ 7 / 10 := by
    rw [Φ_eq_add_intervalIntegral (1 / 2), Φ_zero]
    have hc : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
    have hint : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), φ t ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (2 / 5 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ => φ_le_two_fifths t
    rw [intervalIntegral.integral_const] at hint
    norm_num at hint
    linarith
  exact (Φ_mono hx).trans hhalf

private lemma nat_mul_half_pow_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    have h1 : ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 - 1) =
        (((k + 1 : ℝ) / (2 * k)) * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1))) := by
      rw [show k + 1 - 1 = k by omega, hpow]
      push_cast
      field_simp
    rw [h1]
    have hratio : (k + 1 : ℝ) / (2 * k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ((k + 1 : ℝ) / (2 * k)) * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1))
        ≤ 1 * 1 := mul_le_mul hratio ih (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma nat_mul_seven_tenths_pow_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (7 / 10 : ℝ) ^ (n - 1) ≤ 3 / 2 := by
  by_cases h2 : n = 2
  · subst h2; norm_num
  · have hn3 : 3 ≤ n := by omega
    clear hn h2
    induction n, hn3 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow : (7 / 10 : ℝ) ^ k = (7 / 10 : ℝ) ^ (k - 1) * (7 / 10) := by
        conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
      have h1 : ((k + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) ^ (k + 1 - 1) =
          (((k + 1 : ℝ) * 7 / (10 * k)) * ((k : ℝ) * (7 / 10 : ℝ) ^ (k - 1))) := by
        rw [show k + 1 - 1 = k by omega, hpow]
        push_cast
        field_simp
      rw [h1]
      have hratio : (k + 1 : ℝ) * 7 / (10 * k) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc ((k + 1 : ℝ) * 7 / (10 * k)) * ((k : ℝ) * (7 / 10 : ℝ) ^ (k - 1))
          ≤ 1 * (3 / 2) := mul_le_mul hratio ih (by positivity) zero_le_one
        _ = 3 / 2 := one_mul _

private lemma fMax_nonneg (n : ℕ) (x : ℝ) : 0 ≤ fMax n x := by
  unfold fMax
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (φ_nonneg x)) (pow_nonneg (Φ_nonneg x) _)

private lemma fMax_le_of_nonpos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ 0) :
    fMax n x ≤ 2 / 5 := by
  unfold fMax
  have hΦ : Φ x ≤ 1 / 2 := by rw [← Φ_zero]; exact Φ_mono hx
  have h1 : (n : ℝ) * φ x ≤ (n : ℝ) * (2 / 5) :=
    mul_le_mul_of_nonneg_left (φ_le_two_fifths x) (Nat.cast_nonneg n)
  have h2 : Φ x ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (Φ_nonneg x) hΦ (n - 1)
  calc (n : ℝ) * φ x * Φ x ^ (n - 1)
      ≤ ((n : ℝ) * (2 / 5)) * (1 / 2) ^ (n - 1) :=
        mul_le_mul h1 h2 (pow_nonneg (Φ_nonneg x) _) (by positivity)
    _ = (2 / 5) * ((n : ℝ) * (1 / 2) ^ (n - 1)) := by ring
    _ ≤ (2 / 5) * 1 := mul_le_mul_of_nonneg_left (nat_mul_half_pow_le hn) (by norm_num)
    _ = 2 / 5 := mul_one _

private lemma fMax_le_of_le_half {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ 1 / 2) :
    fMax n x ≤ 3 / 5 := by
  unfold fMax
  have hΦ : Φ x ≤ 7 / 10 := Φ_le_seven_tenths hx
  have h1 : (n : ℝ) * φ x ≤ (n : ℝ) * (2 / 5) :=
    mul_le_mul_of_nonneg_left (φ_le_two_fifths x) (Nat.cast_nonneg n)
  have h2 : Φ x ^ (n - 1) ≤ (7 / 10 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (Φ_nonneg x) hΦ (n - 1)
  calc (n : ℝ) * φ x * Φ x ^ (n - 1)
      ≤ ((n : ℝ) * (2 / 5)) * (7 / 10) ^ (n - 1) :=
        mul_le_mul h1 h2 (pow_nonneg (Φ_nonneg x) _) (by positivity)
    _ = (2 / 5) * ((n : ℝ) * (7 / 10) ^ (n - 1)) := by ring
    _ ≤ (2 / 5) * (3 / 2) := mul_le_mul_of_nonneg_left (nat_mul_seven_tenths_pow_le hn) (by norm_num)
    _ = 3 / 5 := by norm_num

private lemma lintegral_fMax_Iic_zero {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (fMax n x) ≤ ENNReal.ofReal (1 / 4) := by
  have hderiv : ∀ x ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun t => Φ t ^ n) (fMax n x) (Iic 0) x := by
    intro x _
    have h := (hasDerivAt_Φ x).pow n
    have heq : (n : ℝ) * Φ x ^ (n - 1) * φ x = fMax n x := by unfold fMax; ring
    rw [heq] at h
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (fun t => Φ t ^ n) (Iic 0) :=
    fun a _ b _ hab => pow_le_pow_left₀ (Φ_nonneg a) (Φ_mono hab) n
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Iic hderiv hmono (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at hchg
  rw [← hchg]
  have hsub : (fun t => Φ t ^ n) '' Iic (0 : ℝ) ⊆ Icc 0 ((1 / 2 : ℝ) ^ n) := by
    rintro y ⟨t, ht, rfl⟩
    refine ⟨pow_nonneg (Φ_nonneg t) n, ?_⟩
    rw [← Φ_zero]
    exact pow_le_pow_left₀ (Φ_nonneg t) (Φ_mono ht) n
  calc volume ((fun t => Φ t ^ n) '' Iic (0 : ℝ))
      ≤ volume (Icc (0 : ℝ) ((1 / 2 : ℝ) ^ n)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by rw [Real.volume_Icc, sub_zero]
    _ ≤ ENNReal.ofReal (1 / 4) := by
        apply ENNReal.ofReal_le_ofReal
        calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
          _ = 1 / 4 := by norm_num

private lemma lintegral_fMax_le_one (n : ℕ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (fMax n x) ≤ 1 := by
  have hderiv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun t => Φ t ^ n) (fMax n x) univ x := by
    intro x _
    have h := (hasDerivAt_Φ x).pow n
    have heq : (n : ℝ) * Φ x ^ (n - 1) * φ x = fMax n x := by unfold fMax; ring
    rw [heq] at h
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (fun t => Φ t ^ n) univ :=
    fun a _ b _ hab => pow_le_pow_left₀ (Φ_nonneg a) (Φ_mono hab) n
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    MeasurableSet.univ hderiv hmono (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one, Measure.restrict_univ] at hchg
  rw [← hchg]
  have hsub : (fun t => Φ t ^ n) '' univ ⊆ Icc (0 : ℝ) 1 := by
    rintro y ⟨t, _, rfl⟩
    exact ⟨pow_nonneg (Φ_nonneg t) n, pow_le_one₀ (Φ_nonneg t) (Φ_le_one t)⟩
  calc volume ((fun t => Φ t ^ n) '' univ)
      ≤ volume (Icc (0 : ℝ) 1) := measure_mono hsub
    _ = 1 := by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma lintegral_t_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-c * t ^ 2)) =
      ENNReal.ofReal (1 / (2 * c)) := by
  let g : ℝ → ℝ := fun t => c * t ^ 2
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt g (2 * c * t) (Ioi 0) t := by
    intro t _
    have h := ((hasDerivAt_pow 2 t).const_mul c).hasDerivWithinAt (s := Ioi 0)
    have heq : c * ((2 : ℕ) * t ^ (2 - 1)) = 2 * c * t := by norm_num; ring
    rw [heq] at h
    exact h
  have hmono : MonotoneOn g (Ioi 0) := by
    intro a ha b hb hab
    dsimp [g]
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [ha.out, hb.out]
    exact mul_le_mul_of_nonneg_left hsq hc.le
  have himg : g '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi, g]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hy
      refine ⟨Real.sqrt (y / c), Real.sqrt_pos.2 (div_pos hy hc), ?_⟩
      rw [Real.sq_sqrt (div_nonneg hy.le hc.le), mul_div_cancel₀ _ hc.ne']
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hderiv hmono (fun u => ENNReal.ofReal (Real.exp (-u)))
  rw [himg] at hchg
  have h1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) = 1 := by
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun u => (Real.exp_pos _).le)]
    rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  rw [h1] at hchg
  have hrhs : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * c * t) * ENNReal.ofReal (Real.exp (-(c * t ^ 2))) =
      ENNReal.ofReal (2 * c) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-c * t ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [neg_mul]
    ring
  rw [hrhs] at hchg
  have h2c_ne0 : ENNReal.ofReal (2 * c) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2c_neTop : ENNReal.ofReal (2 * c) ≠ ∞ := ENNReal.ofReal_ne_top
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-c * t ^ 2))
      = (ENNReal.ofReal (2 * c))⁻¹ * (ENNReal.ofReal (2 * c) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-c * t ^ 2))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2c_ne0 h2c_neTop, one_mul]
    _ = (ENNReal.ofReal (2 * c))⁻¹ * 1 := by rw [← hchg]
    _ = ENNReal.ofReal (1 / (2 * c)) := by
        rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity), one_div]

private lemma lintegral_inv_sqrt_Ioo_half :
    ∫⁻ t in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / Real.sqrt t) =
      ENNReal.ofReal (Real.sqrt 2) := by
  let g : ℝ → ℝ := fun u => u ^ 2
  let s : Set ℝ := Ioo 0 (1 / Real.sqrt 2)
  have hderiv : ∀ u ∈ s, HasDerivWithinAt g (2 * u) s u := by
    intro u _
    have h := (hasDerivAt_pow 2 u).hasDerivWithinAt (s := s)
    have heq : ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u := by norm_num
    rw [heq] at h
    exact h
  have hmono : MonotoneOn g s := by
    intro a ha b hb hab
    dsimp [g]
    nlinarith [ha.1, hb.1]
  have himg : g '' s = Ioo (0 : ℝ) (1 / 2) := by
    ext y
    simp only [mem_image, mem_Ioo, g, s]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨sq_pos_of_pos hu0, ?_⟩
      have hsq : u ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    · rintro ⟨hy0, hy1⟩
      refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.2 hy0, ?_⟩, Real.sq_sqrt hy0.le⟩
      rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)), ← Real.sqrt_mul hy0.le]
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioo hderiv hmono (fun t => ENNReal.ofReal (1 / Real.sqrt t))
  rw [himg] at hchg
  rw [hchg]
  have hcongr : ∫⁻ u in s, ENNReal.ofReal (2 * u) * ENNReal.ofReal (1 / Real.sqrt (g u)) =
      ∫⁻ _ in s, ENNReal.ofReal 2 := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [g]
    rw [Real.sqrt_sq hu0.le]
    field_simp
  rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

private lemma lintegral_inv_sqrt_neg_Ioo_half :
    ∫⁻ t in Ioo (-1 / 2 : ℝ) 0, ENNReal.ofReal (1 / Real.sqrt (-t)) =
      ENNReal.ofReal (Real.sqrt 2) := by
  have hderiv : ∀ t ∈ Ioo (-1 / 2 : ℝ) 0,
      HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioo (-1 / 2) 0) t :=
    fun t _ => (hasDerivAt_id t).neg.hasDerivWithinAt
  have hanti : AntitoneOn (fun x : ℝ => -x) (Ioo (-1 / 2 : ℝ) 0) :=
    fun _ _ _ _ h => neg_le_neg h
  have himg : (fun x : ℝ => -x) '' Ioo (-1 / 2 : ℝ) 0 = Ioo 0 (1 / 2) := by
    ext y; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    measurableSet_Ioo hderiv hanti (fun u => ENNReal.ofReal (1 / Real.sqrt u))
  rw [himg, lintegral_inv_sqrt_Ioo_half] at hchg
  simpa using hchg.symm

private lemma measurable_fMax (n : ℕ) : Measurable (fMax n) := by
  unfold fMax
  have hΦ : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt
  have hφ : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  fun_prop

private lemma bound_main_integral {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) *
      ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) < 10 := by
  -- Define four factored nonnegative functions on ℝ × ℝ
  let g1 : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal 2 * (Iic (0 : ℝ)).indicator (fun x => ENNReal.ofReal (fMax n x)) p.1 *
      (Iic (0 : ℝ)).indicator (fun y => ENNReal.ofReal (fMax m y)) p.2
  let g2 : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (4 / (25 * Real.sqrt 2)) *
      (Ioo (-1 / 2 : ℝ) 0).indicator (fun x => ENNReal.ofReal (1 / Real.sqrt (-x))) p.1 *
      (Ioo (-1 / 2 : ℝ) 0).indicator (fun y => ENNReal.ofReal (1 / Real.sqrt (-y))) p.2
  let g3 : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal 2 * ENNReal.ofReal (fMax n p.1) * ENNReal.ofReal (fMax m p.2)
  let g4 : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (9 / (25 * Real.sqrt 2)) *
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun x => ENNReal.ofReal (1 / Real.sqrt x)) p.1 *
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun y => ENNReal.ofReal (1 / Real.sqrt y)) p.2
  have hpt : ∀ p : ℝ × ℝ,
      (if 0 < p.1 * p.2 then
        ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) ≤ g1 p + g2 p + g3 p + g4 p := by
    rintro ⟨x, y⟩
    split_ifs with hxy
    · have hfn := fMax_nonneg n x
      have hfm := fMax_nonneg m y
      rcases mul_pos_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · -- Positive quadrant: x > 0, y > 0
        by_cases hbig : 1 / 2 ≤ x ∨ 1 / 2 ≤ y
        · -- Bounded by g3
          refine le_trans ?_ (le_trans le_add_self (le_self_add))
          have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            rcases hbig with h | h <;> nlinarith
          have hdiv : fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2) ≤
              2 * fMax n x * fMax m y := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hfn hfm]
          calc ENNReal.ofReal (fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2))
              ≤ ENNReal.ofReal (2 * fMax n x * fMax m y) := ENNReal.ofReal_le_ofReal hdiv
            _ = g3 (x, y) := by
                simp only [g3]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        · -- Small positive square: 0 < x < 1/2, 0 < y < 1/2, bounded by g4
          push Not at hbig
          refine le_trans ?_ le_add_self
          have hfx : fMax n x ≤ 3 / 5 := fMax_le_of_le_half hn hbig.1.le
          have hfy : fMax m y ≤ 3 / 5 := fMax_le_of_le_half hm hbig.2.le
          have hamgm : Real.sqrt (2 * x * y) ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])
          have hsq_pos : 0 < Real.sqrt (2 * x * y) := Real.sqrt_pos.2 (by positivity)
          have hdiv : fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2) ≤
              (9 / (25 * Real.sqrt 2)) * (1 / Real.sqrt x) * (1 / Real.sqrt y) := by
            have hnum : fMax n x * fMax m y ≤ 9 / 25 := by nlinarith
            have hsplit : Real.sqrt (2 * x * y) = Real.sqrt 2 * Real.sqrt x * Real.sqrt y := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            calc fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2)
                ≤ (9 / 25) / Real.sqrt (2 * x * y) :=
                  div_le_div₀ (by norm_num) hnum hsq_pos hamgm
              _ = (9 / (25 * Real.sqrt 2)) * (1 / Real.sqrt x) * (1 / Real.sqrt y) := by
                  rw [hsplit]; field_simp
          calc ENNReal.ofReal (fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2))
              ≤ ENNReal.ofReal ((9 / (25 * Real.sqrt 2)) * (1 / Real.sqrt x) * (1 / Real.sqrt y)) :=
                ENNReal.ofReal_le_ofReal hdiv
            _ = g4 (x, y) := by
                simp only [g4, indicator_of_mem (show x ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hx, hbig.1⟩),
                  indicator_of_mem (show y ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hy, hbig.2⟩)]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      · -- Negative quadrant: x < 0, y < 0
        by_cases hbig : x ≤ -1 / 2 ∨ y ≤ -1 / 2
        · -- Bounded by g1
          refine le_trans ?_ (le_trans le_self_add (le_trans le_self_add le_self_add))
          have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            rcases hbig with h | h <;> nlinarith
          have hdiv : fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2) ≤
              2 * fMax n x * fMax m y := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hfn hfm]
          calc ENNReal.ofReal (fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2))
              ≤ ENNReal.ofReal (2 * fMax n x * fMax m y) := ENNReal.ofReal_le_ofReal hdiv
            _ = g1 (x, y) := by
                simp only [g1, indicator_of_mem (show x ∈ Iic (0 : ℝ) from hx.le),
                  indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy.le)]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        · -- Small negative square: -1/2 < x < 0, -1/2 < y < 0, bounded by g2
          push Not at hbig
          refine le_trans ?_ (le_trans le_add_self (le_trans le_self_add le_self_add))
          have hfx : fMax n x ≤ 2 / 5 := fMax_le_of_nonpos hn hx.le
          have hfy : fMax m y ≤ 2 / 5 := fMax_le_of_nonpos hm hy.le
          have hamgm : Real.sqrt (2 * (-x) * (-y)) ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])
          have hsq_pos : 0 < Real.sqrt (2 * (-x) * (-y)) := Real.sqrt_pos.2 (by nlinarith)
          have hdiv : fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2) ≤
              (4 / (25 * Real.sqrt 2)) * (1 / Real.sqrt (-x)) * (1 / Real.sqrt (-y)) := by
            have hnum : fMax n x * fMax m y ≤ 4 / 25 := by nlinarith
            have hsplit : Real.sqrt (2 * (-x) * (-y)) =
                Real.sqrt 2 * Real.sqrt (-x) * Real.sqrt (-y) := by
              rw [Real.sqrt_mul (by nlinarith), Real.sqrt_mul (by norm_num)]
            calc fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2)
                ≤ (4 / 25) / Real.sqrt (2 * (-x) * (-y)) :=
                  div_le_div₀ (by norm_num) hnum hsq_pos hamgm
              _ = (4 / (25 * Real.sqrt 2)) * (1 / Real.sqrt (-x)) * (1 / Real.sqrt (-y)) := by
                  rw [hsplit]; field_simp
          calc ENNReal.ofReal (fMax n x * fMax m y / Real.sqrt (x ^ 2 + y ^ 2))
              ≤ ENNReal.ofReal ((4 / (25 * Real.sqrt 2)) * (1 / Real.sqrt (-x)) *
                  (1 / Real.sqrt (-y))) := ENNReal.ofReal_le_ofReal hdiv
            _ = g2 (x, y) := by
                simp only [g2,
                  indicator_of_mem (show x ∈ Ioo (-1 / 2 : ℝ) 0 from ⟨hbig.1, hx⟩),
                  indicator_of_mem (show y ∈ Ioo (-1 / 2 : ℝ) 0 from ⟨hbig.2, hy⟩)]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    · exact bot_le
  have hm1 : Measurable g1 := by
    have h1 : Measurable (fun x => (Iic (0 : ℝ)).indicator (fun t => ENNReal.ofReal (fMax n t)) x) :=
      (measurable_fMax n).ennreal_ofReal.indicator measurableSet_Iic
    have h2 : Measurable (fun y => (Iic (0 : ℝ)).indicator (fun t => ENNReal.ofReal (fMax m t)) y) :=
      (measurable_fMax m).ennreal_ofReal.indicator measurableSet_Iic
    exact (measurable_const.mul (h1.comp measurable_fst)).mul (h2.comp measurable_snd)
  have hm2 : Measurable g2 := by
    have h1 : Measurable (fun x => (Ioo (-1 / 2 : ℝ) 0).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt (-t))) x) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
    exact (measurable_const.mul (h1.comp measurable_fst)).mul (h1.comp measurable_snd)
  have hm3 : Measurable g3 :=
    (measurable_const.mul ((measurable_fMax n).ennreal_ofReal.comp measurable_fst)).mul
      ((measurable_fMax m).ennreal_ofReal.comp measurable_snd)
  have hm4 : Measurable g4 := by
    have h1 : Measurable (fun x => (Ioo (0 : ℝ) (1 / 2)).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt t)) x) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
    exact (measurable_const.mul (h1.comp measurable_fst)).mul (h1.comp measurable_snd)
  have hI1 : ∫⁻ p : ℝ × ℝ, g1 p ≤ ENNReal.ofReal (1 / 8) := by
    have hfact : ∫⁻ p : ℝ × ℝ, g1 p =
        ENNReal.ofReal 2 *
          ((∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (fMax n x)) *
           (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (fMax m y))) := by
      simp only [g1, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [Measure.volume_eq_prod, lintegral_prod_mul
        ((measurable_fMax n).ennreal_ofReal.indicator measurableSet_Iic).aemeasurable
        ((measurable_fMax m).ennreal_ofReal.indicator measurableSet_Iic).aemeasurable]
      rw [lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Iic]
    rw [hfact]
    calc ENNReal.ofReal 2 *
            ((∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (fMax n x)) *
             (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (fMax m y)))
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 4)) := by
          gcongr
          · exact lintegral_fMax_Iic_zero hn
          · exact lintegral_fMax_Iic_zero hm
      _ = ENNReal.ofReal (1 / 8) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hI2 : ∫⁻ p : ℝ × ℝ, g2 p ≤ ENNReal.ofReal (6 / 25) := by
    have hm_ind : Measurable (fun x => (Ioo (-1 / 2 : ℝ) 0).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt (-t))) x) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
    have hfact : ∫⁻ p : ℝ × ℝ, g2 p =
        ENNReal.ofReal (4 / (25 * Real.sqrt 2)) *
          ((∫⁻ x in Ioo (-1 / 2 : ℝ) 0, ENNReal.ofReal (1 / Real.sqrt (-x))) *
           (∫⁻ y in Ioo (-1 / 2 : ℝ) 0, ENNReal.ofReal (1 / Real.sqrt (-y)))) := by
      simp only [g2, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [Measure.volume_eq_prod, lintegral_prod_mul hm_ind.aemeasurable hm_ind.aemeasurable]
      rw [lintegral_indicator measurableSet_Ioo]
    rw [hfact, lintegral_inv_sqrt_neg_Ioo_half,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsimp : 4 / (25 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) = 4 * Real.sqrt 2 / 25 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      field_simp
    rw [hsimp]
    linarith
  have hI3 : ∫⁻ p : ℝ × ℝ, g3 p ≤ ENNReal.ofReal 2 := by
    have hfact : ∫⁻ p : ℝ × ℝ, g3 p =
        ENNReal.ofReal 2 *
          ((∫⁻ x : ℝ, ENNReal.ofReal (fMax n x)) *
           (∫⁻ y : ℝ, ENNReal.ofReal (fMax m y))) := by
      simp only [g3, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [Measure.volume_eq_prod, lintegral_prod_mul
        (measurable_fMax n).ennreal_ofReal.aemeasurable
        (measurable_fMax m).ennreal_ofReal.aemeasurable]
    rw [hfact]
    calc ENNReal.ofReal 2 * ((∫⁻ x, ENNReal.ofReal (fMax n x)) * (∫⁻ y, ENNReal.ofReal (fMax m y)))
        ≤ ENNReal.ofReal 2 * (1 * 1) := by
          gcongr
          · exact lintegral_fMax_le_one n
          · exact lintegral_fMax_le_one m
      _ = ENNReal.ofReal 2 := by simp
  have hI4 : ∫⁻ p : ℝ × ℝ, g4 p ≤ ENNReal.ofReal (27 / 50) := by
    have hm_ind : Measurable (fun x => (Ioo (0 : ℝ) (1 / 2)).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt t)) x) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
    have hfact : ∫⁻ p : ℝ × ℝ, g4 p =
        ENNReal.ofReal (9 / (25 * Real.sqrt 2)) *
          ((∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / Real.sqrt x)) *
           (∫⁻ y in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / Real.sqrt y))) := by
      simp only [g4, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rw [Measure.volume_eq_prod, lintegral_prod_mul hm_ind.aemeasurable hm_ind.aemeasurable]
      rw [lintegral_indicator measurableSet_Ioo]
    rw [hfact, lintegral_inv_sqrt_Ioo_half,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsimp : 9 / (25 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) = 9 * Real.sqrt 2 / 25 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      field_simp
    rw [hsimp]
    linarith
  have hsum : ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) ≤ ENNReal.ofReal (581 / 200) := by
    calc ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
            ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
          else 0)
        ≤ ∫⁻ p : ℝ × ℝ, (g1 p + g2 p + g3 p + g4 p) := lintegral_mono hpt
      _ = (∫⁻ p, g1 p) + (∫⁻ p, g2 p) + (∫⁻ p, g3 p) + (∫⁻ p, g4 p) := by
          rw [lintegral_add_left (f := fun p => g1 p + g2 p + g3 p) ((hm1.add hm2).add hm3),
              lintegral_add_left (f := fun p => g1 p + g2 p) (hm1.add hm2),
              lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (6 / 25) + ENNReal.ofReal 2 +
            ENNReal.ofReal (27 / 50) := by gcongr
      _ = ENNReal.ofReal (581 / 200) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hc : 4 * Real.sqrt (2 / Real.pi) ≤ 16 / 5 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : Real.sqrt (2 / Real.pi) ≤ 4 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    linarith
  calc ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) *
        ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
          ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
        else 0)
      ≤ ENNReal.ofReal (16 / 5) * ENNReal.ofReal (581 / 200) := by
        gcongr
    _ = ENNReal.ofReal (1162 / 125) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ < ENNReal.ofReal 10 := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num
    _ = 10 := by norm_num

/-! ### Part 2: Symmetry and conditioning -/

private instance : IsProbabilityMeasure gauss2 := by
  unfold gauss2
  infer_instance

private lemma gauss2_linear_comb_general (c₁ c₂ : ℝ) :
    gauss2.map (fun p : ℝ × ℝ => c₁ * p.1 + c₂ * p.2) =
      gaussianReal 0 ⟨c₁ ^ 2 + c₂ ^ 2, by positivity⟩ := by
  have hind : IndepFun (fun p : ℝ × ℝ => c₁ * p.1) (fun p : ℝ × ℝ => c₂ * p.2) gauss2 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have h1 : gauss2.map (fun p : ℝ × ℝ => c₁ * p.1) = (gaussianReal 0 1).map (fun x => c₁ * x) := by
      unfold gauss2
      rw [← Function.comp_def (fun x => c₁ * x) Prod.fst,
          ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]
      simp
    have h2 : gauss2.map (fun p : ℝ × ℝ => c₂ * p.2) = (gaussianReal 0 1).map (fun x => c₂ * x) := by
      unfold gauss2
      rw [← Function.comp_def (fun x => c₂ * x) Prod.snd,
          ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
      simp
    rw [h1, h2]
    unfold gauss2
    exact (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      (f := fun x : ℝ => c₁ * x) (g := fun x : ℝ => c₂ * x) (by fun_prop) (by fun_prop)).symm
  let v₁ : ℝ≥0 := ⟨c₁ ^ 2, sq_nonneg c₁⟩
  let v₂ : ℝ≥0 := ⟨c₂ ^ 2, sq_nonneg c₂⟩
  have hlaw1 : gauss2.map (fun p : ℝ × ℝ => c₁ * p.1) = gaussianReal 0 v₁ := by
    unfold gauss2
    rw [← Function.comp_def (fun x => c₁ * x) Prod.fst,
        ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul]
    rw [gaussianReal_map_const_mul (μ := 0) (v := 1) c₁, mul_zero, mul_one]
    rfl
  have hlaw2 : gauss2.map (fun p : ℝ × ℝ => c₂ * p.2) = gaussianReal 0 v₂ := by
    unfold gauss2
    rw [← Function.comp_def (fun x => c₂ * x) Prod.snd,
        ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    rw [gaussianReal_map_const_mul (μ := 0) (v := 1) c₂, mul_zero, mul_one]
    rfl
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
  have hv : v₁ + v₂ = ⟨c₁ ^ 2 + c₂ ^ 2, by positivity⟩ := NNReal.eq rfl
  have h0 : (0 : ℝ) + 0 = 0 := zero_add 0
  rw [h0, hv] at hadd
  exact hadd

private lemma gauss2_dot_unit {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (c : ℝ) :
    gauss2 {x : ℝ × ℝ | dot2 x e < c} = ENNReal.ofReal (Φ c) := by
  have hmap : gauss2.map (fun x : ℝ × ℝ => dot2 x e) = gaussianReal 0 1 := by
    have hcomm : (fun x : ℝ × ℝ => dot2 x e) = (fun x : ℝ × ℝ => e.1 * x.1 + e.2 * x.2) := by
      ext x; simp [dot2, mul_comm]
    rw [hcomm, gauss2_linear_comb_general]
    have hv : (⟨e.1 ^ 2 + e.2 ^ 2, by positivity⟩ : ℝ≥0) = 1 := by ext; simp [he]
    rw [hv]
    rfl
  have hmeas : Measurable (fun x : ℝ × ℝ => dot2 x e) := by unfold dot2; fun_prop
  have heq : gauss2 {x : ℝ × ℝ | dot2 x e < c} = gaussianReal 0 1 (Iio c) := by
    rw [← hmap, Measure.map_apply hmeas measurableSet_Iio]
    rfl
  rw [heq]
  unfold Φ
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

private def PosSide {n m : ℕ} (A : Fin n → ℝ × ℝ) (B : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) : Prop :=
  (∀ k, k ≠ i → 0 < cross (A i) (B j) (A k)) ∧ (∀ l, l ≠ j → 0 < cross (A i) (B j) (B l))

private def NegSide {n m : ℕ} (A : Fin n → ℝ × ℝ) (B : Fin m → ℝ × ℝ)
    (i : Fin n) (j : Fin m) : Prop :=
  (∀ k, k ≠ i → cross (A i) (B j) (A k) < 0) ∧ (∀ l, l ≠ j → cross (A i) (B j) (B l) < 0)

private lemma measurableSet_posSide {n m : ℕ} (i : Fin n) (j : Fin m) :
    MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      PosSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) i j} := by
  have hcross : ∀ (f g h : ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) → ℝ × ℝ),
      Measurable f → Measurable g → Measurable h →
      Measurable (fun ω => cross (f ω) (g ω) (h ω)) := by
    intro f g h hf hg hh
    unfold cross
    fun_prop
  have hA : ∀ k, Measurable (fun ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ =>
      scale |ω.2.2.1| (ω.1 k)) := fun k => by unfold scale; fun_prop
  have hB : ∀ l, Measurable (fun ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ =>
      scale |ω.2.2.2| (ω.2.1 l)) := fun l => by unfold scale; fun_prop
  have h1 : MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      ∀ k, k ≠ i → 0 < cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
        (scale |ω.2.2.1| (ω.1 k))} := by
    have heq : {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
        ∀ k, k ≠ i → 0 < cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
          (scale |ω.2.2.1| (ω.1 k))} =
        ⋂ (k : Fin n) (_ : k ≠ i), {ω | 0 < cross (scale |ω.2.2.1| (ω.1 i))
          (scale |ω.2.2.2| (ω.2.1 j)) (scale |ω.2.2.1| (ω.1 k))} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hcross _ _ _ (hA i) (hB j) (hA k))
  have h2 : MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      ∀ l, l ≠ j → 0 < cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
        (scale |ω.2.2.2| (ω.2.1 l))} := by
    have heq : {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
        ∀ l, l ≠ j → 0 < cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
          (scale |ω.2.2.2| (ω.2.1 l))} =
        ⋂ (l : Fin m) (_ : l ≠ j), {ω | 0 < cross (scale |ω.2.2.1| (ω.1 i))
          (scale |ω.2.2.2| (ω.2.1 j)) (scale |ω.2.2.2| (ω.2.1 l))} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hcross _ _ _ (hA i) (hB j) (hB l))
  exact h1.inter h2

private lemma measurableSet_negSide {n m : ℕ} (i : Fin n) (j : Fin m) :
    MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      NegSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) i j} := by
  have hcross : ∀ (f g h : ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) → ℝ × ℝ),
      Measurable f → Measurable g → Measurable h →
      Measurable (fun ω => cross (f ω) (g ω) (h ω)) := by
    intro f g h hf hg hh
    unfold cross
    fun_prop
  have hA : ∀ k, Measurable (fun ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ =>
      scale |ω.2.2.1| (ω.1 k)) := fun k => by unfold scale; fun_prop
  have hB : ∀ l, Measurable (fun ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ =>
      scale |ω.2.2.2| (ω.2.1 l)) := fun l => by unfold scale; fun_prop
  have h1 : MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      ∀ k, k ≠ i → cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
        (scale |ω.2.2.1| (ω.1 k)) < 0} := by
    have heq : {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
        ∀ k, k ≠ i → cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
          (scale |ω.2.2.1| (ω.1 k)) < 0} =
        ⋂ (k : Fin n) (_ : k ≠ i), {ω | cross (scale |ω.2.2.1| (ω.1 i))
          (scale |ω.2.2.2| (ω.2.1 j)) (scale |ω.2.2.1| (ω.1 k)) < 0} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hcross _ _ _ (hA i) (hB j) (hA k)) measurable_const
  have h2 : MeasurableSet {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
      ∀ l, l ≠ j → cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
        (scale |ω.2.2.2| (ω.2.1 l)) < 0} := by
    have heq : {ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ |
        ∀ l, l ≠ j → cross (scale |ω.2.2.1| (ω.1 i)) (scale |ω.2.2.2| (ω.2.1 j))
          (scale |ω.2.2.2| (ω.2.1 l)) < 0} =
        ⋂ (l : Fin m) (_ : l ≠ j), {ω | cross (scale |ω.2.2.1| (ω.1 i))
          (scale |ω.2.2.2| (ω.2.1 j)) (scale |ω.2.2.2| (ω.2.1 l)) < 0} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hcross _ _ _ (hA i) (hB j) (hB l)) measurable_const
  exact h1.inter h2

private lemma posSide_law_eq_conditioned {n' m' : ℕ} (hn' : 1 ≤ n') (hm' : 1 ≤ m') :
    law (n' + 1) (m' + 1) {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k))
      (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} =
      ∫⁻ st : ℝ × ℝ,
        (if st.1 ≠ 0 ∧ st.2 ≠ 0 then Jval n' m' |st.1| |st.2| else 0)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  -- Split X : Fin (n'+1) → ℝ × ℝ into (u, X') and Y : Fin (m'+1) → ℝ × ℝ into (v, Y')
  let eX := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ × ℝ) 0
  let eY := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ × ℝ) 0
  have hmpX : MeasurePreserving eX (Measure.pi fun _ : Fin (n' + 1) => gauss2)
      (gauss2.prod (Measure.pi fun _ : Fin n' => gauss2)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) => gauss2) 0
  have hmpY : MeasurePreserving eY (Measure.pi fun _ : Fin (m' + 1) => gauss2)
      (gauss2.prod (Measure.pi fun _ : Fin m' => gauss2)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => gauss2) 0
  let μX' : Measure (Fin n' → ℝ × ℝ) := Measure.pi fun _ : Fin n' => gauss2
  let μY' : Measure (Fin m' → ℝ × ℝ) := Measure.pi fun _ : Fin m' => gauss2
  let μST : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let eAll := (eX.prodCongr (eY.prodCongr (MeasurableEquiv.refl (ℝ × ℝ))))
  have hmpAll : MeasurePreserving eAll (law (n' + 1) (m' + 1))
      ((gauss2.prod μX').prod ((gauss2.prod μY').prod μST)) :=
    hmpX.prod (hmpY.prod (MeasurePreserving.id μST))
  -- Define the transformed event on ((u, X'), (v, Y'), (s, t))
  let E : Set (((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) × ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ)) :=
    {z | (∀ k : Fin n', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.1| (z.1.2 k))) ∧
         (∀ l : Fin m', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.2| (z.2.1.2 l)))}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {z : ((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) ×
        ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ) |
        ∀ k : Fin n', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
          (scale |z.2.2.1| (z.1.2 k))} := by
      have heq : {z : ((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) ×
          ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ) |
          ∀ k : Fin n', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.1| (z.1.2 k))} =
          ⋂ k : Fin n', {z | 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.1| (z.1.2 k))} := by ext z; simp
      rw [heq]
      refine MeasurableSet.iInter fun k => measurableSet_lt measurable_const ?_
      unfold cross scale; fun_prop
    have h2 : MeasurableSet {z : ((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) ×
        ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ) |
        ∀ l : Fin m', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
          (scale |z.2.2.2| (z.2.1.2 l))} := by
      have heq : {z : ((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) ×
          ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ) |
          ∀ l : Fin m', 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.2| (z.2.1.2 l))} =
          ⋂ l : Fin m', {z | 0 < cross (scale |z.2.2.1| z.1.1) (scale |z.2.2.2| z.2.1.1)
            (scale |z.2.2.2| (z.2.1.2 l))} := by ext z; simp
      rw [heq]
      refine MeasurableSet.iInter fun l => measurableSet_lt measurable_const ?_
      unfold cross scale; fun_prop
    exact h1.inter h2
  have hpre : eAll ⁻¹' E = {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k))
      (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
    ext ⟨X, Y, s, t⟩
    simp only [mem_preimage, mem_ofPred_eq, E, PosSide, eAll, eX, eY,
      MeasurableEquiv.prodCongr, Equiv.prodCongr_apply, MeasurableEquiv.coe_mk,
      Prod.map_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk => ?_, fun l hl => ?_⟩
      · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
        exact h1 k'
      · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 hl
        exact h2 l'
    · rintro ⟨h1, h2⟩
      exact ⟨fun k => h1 k.succ (Fin.succ_ne_zero k), fun l => h2 l.succ (Fin.succ_ne_zero l)⟩
  rw [← hpre, hmpAll.measure_preimage hE_meas.nullMeasurableSet]
  -- Now rearrange via Tonelli so (s, t) is outermost, (u, v) next, (X', Y') innermost
  rw [← lintegral_indicator_one hE_meas]
  let fE : (((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) ×
      ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞ := E.indicator 1
  have hE_ind_meas : Measurable fE := measurable_const.indicator hE_meas
  change ∫⁻ z, fE z ∂((gauss2.prod μX').prod ((gauss2.prod μY').prod μST)) = _
  rw [lintegral_prod_symm _ hE_ind_meas.aemeasurable]
  have houter_meas : Measurable (fun y : ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × (ℝ × ℝ) =>
      ∫⁻ x : (ℝ × ℝ) × (Fin n' → ℝ × ℝ), fE (x, y) ∂(gauss2.prod μX')) :=
    (hE_ind_meas.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  rw [lintegral_prod_symm _ houter_meas.aemeasurable]
  refine lintegral_congr fun ⟨s, t⟩ => ?_
  -- Fix (s, t); now we integrate over (v, Y') and (u, X')
  have hst_meas : Measurable (fun z : ((ℝ × ℝ) × (Fin m' → ℝ × ℝ)) × ((ℝ × ℝ) × (Fin n' → ℝ × ℝ)) =>
      fE (z.2, z.1, (s, t))) :=
    hE_ind_meas.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  rw [lintegral_prod _ hst_meas.lintegral_prod_right'.aemeasurable]
  -- Swap ∫⁻ Y' inside ∫⁻ u
  have hinner_eq : ∀ v : ℝ × ℝ,
      ∫⁻ Y' : Fin m' → ℝ × ℝ,
        ∫⁻ uX' : (ℝ × ℝ) × (Fin n' → ℝ × ℝ),
          fE (uX', (v, Y'), (s, t)) ∂(gauss2.prod μX') ∂μY' =
      ∫⁻ u : ℝ × ℝ,
        (if s ≠ 0 ∧ t ≠ 0 ∧
            (|t| * v.1 - |s| * u.1 ≠ 0 ∨ |t| * v.2 - |s| * u.2 ≠ 0) then
          ENNReal.ofReal (Φ (dot2 u (unitNormal |s| |t| u v)) ^ n' *
            Φ (dot2 v (unitNormal |s| |t| u v)) ^ m')
        else 0) ∂gauss2 := by
    intro v
    have hmv : Measurable (fun p : (Fin m' → ℝ × ℝ) × (ℝ × ℝ) × (Fin n' → ℝ × ℝ) =>
        fE (p.2, (v, p.1), (s, t))) :=
      hE_ind_meas.comp (measurable_snd.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_const))
    have hsplit : ∀ Y' : Fin m' → ℝ × ℝ,
        ∫⁻ uX' : (ℝ × ℝ) × (Fin n' → ℝ × ℝ),
          fE (uX', (v, Y'), (s, t)) ∂(gauss2.prod μX') =
        ∫⁻ u : ℝ × ℝ, ∫⁻ X' : Fin n' → ℝ × ℝ,
          fE ((u, X'), (v, Y'), (s, t)) ∂μX' ∂gauss2 := fun Y' =>
      lintegral_prod _ (hmv.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hsplit]
    have hswap_meas : Measurable (Function.uncurry fun (Y' : Fin m' → ℝ × ℝ) (u : ℝ × ℝ) =>
        ∫⁻ X' : Fin n' → ℝ × ℝ, fE ((u, X'), (v, Y'), (s, t)) ∂μX') := by
      have hm' : Measurable (fun q : ((Fin m' → ℝ × ℝ) × (ℝ × ℝ)) × (Fin n' → ℝ × ℝ) =>
          fE ((q.1.2, q.2), (v, q.1.1), (s, t))) :=
        hE_ind_meas.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_const))
      exact hm'.lintegral_prod_right'
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    refine lintegral_congr fun u => ?_
    -- Compute inner integral over (Y', X') for fixed (s, t, u, v)
    by_cases hcond : s ≠ 0 ∧ t ≠ 0 ∧ (|t| * v.1 - |s| * u.1 ≠ 0 ∨ |t| * v.2 - |s| * u.2 ≠ 0)
    · rw [if_pos hcond]
      rcases hcond with ⟨hs0, ht0, hd0⟩
      have ha : 0 < |s| := abs_pos.2 hs0
      have hb : 0 < |t| := abs_pos.2 ht0
      let e := unitNormal |s| |t| u v
      have hd_sq_pos : 0 < (|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2 := by
        rcases hd0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
      have hr_pos : 0 < Real.sqrt ((|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2) :=
        Real.sqrt_pos.2 hd_sq_pos
      have he_unit : e.1 ^ 2 + e.2 ^ 2 = 1 := by
        simp only [e, unitNormal]
        rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hd_sq_pos.le]
        rw [add_comm, div_self hd_sq_pos.ne']
      have hcross_x : ∀ x : ℝ × ℝ,
          0 < cross (scale |s| u) (scale |t| v) (scale |s| x) ↔ dot2 x e < dot2 u e := by
        intro x
        have hident : cross (scale |s| u) (scale |t| v) (scale |s| x) =
            Real.sqrt ((|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2) *
              |s| * (dot2 u e - dot2 x e) := by
          simp only [cross, scale, dot2, e, unitNormal]
          have hr_ne : Real.sqrt ((|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2) ≠ 0 :=
            hr_pos.ne'
          field_simp
          ring
        rw [hident, mul_pos_iff_of_pos_left (mul_pos hr_pos ha), sub_pos]
      have hcross_y : ∀ y : ℝ × ℝ,
          0 < cross (scale |s| u) (scale |t| v) (scale |t| y) ↔ dot2 y e < dot2 v e := by
        intro y
        have hident : cross (scale |s| u) (scale |t| v) (scale |t| y) =
            Real.sqrt ((|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2) *
              |t| * (dot2 v e - dot2 y e) := by
          simp only [cross, scale, dot2, e, unitNormal]
          have hr_ne : Real.sqrt ((|t| * v.1 - |s| * u.1) ^ 2 + (|t| * v.2 - |s| * u.2) ^ 2) ≠ 0 :=
            hr_pos.ne'
          field_simp
          ring
        rw [hident, mul_pos_iff_of_pos_left (mul_pos hr_pos hb), sub_pos]
      let SX : Set (Fin n' → ℝ × ℝ) := univ.pi fun _ => {x : ℝ × ℝ | dot2 x e < dot2 u e}
      let SY : Set (Fin m' → ℝ × ℝ) := univ.pi fun _ => {y : ℝ × ℝ | dot2 y e < dot2 v e}
      have hSX_meas : MeasurableSet SX :=
        MeasurableSet.univ_pi fun _ => measurableSet_lt (by unfold dot2; fun_prop) measurable_const
      have hSY_meas : MeasurableSet SY :=
        MeasurableSet.univ_pi fun _ => measurableSet_lt (by unfold dot2; fun_prop) measurable_const
      have hind_split : ∀ (Y' : Fin m' → ℝ × ℝ) (X' : Fin n' → ℝ × ℝ),
          fE ((u, X'), (v, Y'), (s, t)) =
            SY.indicator 1 Y' * SX.indicator 1 X' := by
        intro Y' X'
        dsimp [fE]
        by_cases hY : Y' ∈ SY <;> by_cases hX : X' ∈ SX
        · have hmem : ((u, X'), (v, Y'), (s, t)) ∈ E := by
            refine ⟨fun k => (hcross_x (X' k)).2 (hX k (mem_univ k)),
                    fun l => (hcross_y (Y' l)).2 (hY l (mem_univ l))⟩
          simp [hmem, hY, hX]
        · have hmem : ((u, X'), (v, Y'), (s, t)) ∉ E := by
            intro h
            exact hX fun k _ => (hcross_x (X' k)).1 (h.1 k)
          simp [hmem, hY, hX]
        · have hmem : ((u, X'), (v, Y'), (s, t)) ∉ E := by
            intro h
            exact hY fun l _ => (hcross_y (Y' l)).1 (h.2 l)
          simp [hmem, hY, hX]
        · have hmem : ((u, X'), (v, Y'), (s, t)) ∉ E := by
            intro h
            exact hX fun k _ => (hcross_x (X' k)).1 (h.1 k)
          simp [hmem, hY, hX]
      simp_rw [hind_split]
      have hcalc : ∫⁻ Y', ∫⁻ X', SY.indicator 1 Y' * SX.indicator 1 X' ∂μX' ∂μY' =
          μY' SY * μX' SX := by
        have hX_inner : ∀ Y' : Fin m' → ℝ × ℝ,
            ∫⁻ X', SY.indicator 1 Y' * SX.indicator 1 X' ∂μX' = SY.indicator 1 Y' * μX' SX := by
          intro Y'
          have hne : SY.indicator (1 : (Fin m' → ℝ × ℝ) → ℝ≥0∞) Y' ≠ ∞ := by
            by_cases h : Y' ∈ SY <;> simp [h]
          rw [lintegral_const_mul' _ _ hne, lintegral_indicator_one hSX_meas]
        simp_rw [hX_inner]
        rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_indicator_one hSY_meas]
      rw [hcalc]
      have hμX : μX' SX = ENNReal.ofReal (Φ (dot2 u e)) ^ n' := by
        unfold μX' SX
        rw [Measure.pi_pi]
        simp [gauss2_dot_unit he_unit]
      have hμY : μY' SY = ENNReal.ofReal (Φ (dot2 v e)) ^ m' := by
        unfold μY' SY
        rw [Measure.pi_pi]
        simp [gauss2_dot_unit he_unit]
      rw [hμX, hμY, ← ENNReal.ofReal_pow (Φ_nonneg _), ← ENNReal.ofReal_pow (Φ_nonneg _),
          ← ENNReal.ofReal_mul (pow_nonneg (Φ_nonneg _) _), mul_comm (Φ (dot2 u e) ^ n')]
    · -- Degenerate case: indicator is identically 0 since n' ≥ 1 and m' ≥ 1
      rw [if_neg hcond]
      have hzero : ∀ (Y' : Fin m' → ℝ × ℝ) (X' : Fin n' → ℝ × ℝ),
          fE ((u, X'), (v, Y'), (s, t)) = 0 := by
        intro Y' X'
        dsimp [fE]
        rw [indicator_of_notMem]
        intro hmem
        have hk0 : Fin n' := ⟨0, by omega⟩
        have hl0 : Fin m' := ⟨0, by omega⟩
        have h1 := hmem.1 hk0
        have h2 := hmem.2 hl0
        push Not at hcond
        by_cases hs0 : s = 0
        · simp [hs0, scale, cross] at h1
        · by_cases ht0 : t = 0
          · simp [ht0, scale, cross] at h2; linarith
          · obtain ⟨hd1, hd2⟩ := hcond hs0 ht0
            simp only [cross, scale] at h1
            have : (|t| * v.1 - |s| * u.1) * (|s| * (X' hk0).2 - |s| * u.2) -
                (|t| * v.2 - |s| * u.2) * (|s| * (X' hk0).1 - |s| * u.1) = 0 := by
              rw [hd1, hd2]; ring
            linarith
      simp [hzero]
  simp_rw [hinner_eq]
  by_cases hst : s ≠ 0 ∧ t ≠ 0
  · rw [if_pos hst]
    unfold Jval
    have hsimp : ∀ v u : ℝ × ℝ,
        (if s ≠ 0 ∧ t ≠ 0 ∧ (|t| * v.1 - |s| * u.1 ≠ 0 ∨ |t| * v.2 - |s| * u.2 ≠ 0) then
          ENNReal.ofReal (Φ (dot2 u (unitNormal |s| |t| u v)) ^ n' *
            Φ (dot2 v (unitNormal |s| |t| u v)) ^ m')
        else 0) =
        (if |t| * v.1 - |s| * u.1 ≠ 0 ∨ |t| * v.2 - |s| * u.2 ≠ 0 then
          ENNReal.ofReal (Φ (dot2 u (unitNormal |s| |t| u v)) ^ n' *
            Φ (dot2 v (unitNormal |s| |t| u v)) ^ m')
        else 0) := fun v u => by simp [hst]
    simp_rw [hsimp]
    have hΦ_meas : Measurable Φ :=
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
    have hm_uv : Measurable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        if |t| * uv.2.1 - |s| * uv.1.1 ≠ 0 ∨ |t| * uv.2.2 - |s| * uv.1.2 ≠ 0 then
          ENNReal.ofReal (Φ (dot2 uv.1 (unitNormal |s| |t| uv.1 uv.2)) ^ n' *
            Φ (dot2 uv.2 (unitNormal |s| |t| uv.1 uv.2)) ^ m')
        else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
          (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      · have hdot1 : Measurable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
            dot2 uv.1 (unitNormal |s| |t| uv.1 uv.2)) := by
          unfold dot2 unitNormal; fun_prop
        have hdot2 : Measurable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
            dot2 uv.2 (unitNormal |s| |t| uv.1 uv.2)) := by
          unfold dot2 unitNormal; fun_prop
        exact Measurable.ennreal_ofReal (((hΦ_meas.comp hdot1).pow_const n').mul
          ((hΦ_meas.comp hdot2).pow_const m'))
    rw [lintegral_prod_symm _ hm_uv.aemeasurable]
  · rw [if_neg hst]
    have h0 : ∀ x u : ℝ × ℝ,
        (if s ≠ 0 ∧ t ≠ 0 ∧ (|t| * x.1 - |s| * u.1 ≠ 0 ∨ |t| * x.2 - |s| * u.2 ≠ 0) then
          ENNReal.ofReal (Φ (dot2 u (unitNormal |s| |t| u x)) ^ n' *
            Φ (dot2 x (unitNormal |s| |t| u x)) ^ m')
        else 0) = 0 := fun x u => if_neg (fun h => hst ⟨h.1, h.2.1⟩)
    simp_rw [h0]
    simp

private lemma expectation_le_conditioned {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∫⁻ ω, ((newEdges ω : ℕ) : ENNReal) ∂(law n m) ≤
      (2 * n * m : ENNReal) *
        ∫⁻ st : ℝ × ℝ,
          (if st.1 ≠ 0 ∧ st.2 ≠ 0 then Jval (n - 1) (m - 1) |st.1| |st.2| else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one] at hn hm ⊢
  have hn' : 1 ≤ n' := by omega
  have hm' : 1 ≤ m' := by omega
  -- Step 1: Expand newEdges as sum of indicators over Fin (n'+1) × Fin (m'+1)
  have hcard : ∀ ω : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ,
      ((newEdges ω : ℕ) : ENNReal) =
        ∑ ij : Fin (n' + 1) × Fin (m' + 1),
          ({ω' : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ |
            IsNewEdge (fun k => scale |ω'.2.2.1| (ω'.1 k))
              (fun l => scale |ω'.2.2.2| (ω'.2.1 l)) ij.1 ij.2}).indicator 1 ω := by
    intro ω
    classical
    unfold newEdges
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    by_cases h : IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
        (fun l => scale |ω.2.2.2| (ω.2.1 l)) ij.1 ij.2
    · simp [h]
    · simp [h]
  simp_rw [hcard]
  have hmeas_edge : ∀ ij : Fin (n' + 1) × Fin (m' + 1),
      MeasurableSet {ω : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ |
        IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
          (fun l => scale |ω.2.2.2| (ω.2.1 l)) ij.1 ij.2} := fun ij =>
    (measurableSet_posSide ij.1 ij.2).union (measurableSet_negSide ij.1 ij.2)
  have hsum_eq := lintegral_finsetSum (μ := law (n' + 1) (m' + 1)) Finset.univ
    (f := fun ij : Fin (n' + 1) × Fin (m' + 1) =>
      ({ω' : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ |
        IsNewEdge (fun k => scale |ω'.2.2.1| (ω'.1 k))
          (fun l => scale |ω'.2.2.2| (ω'.2.1 l)) ij.1 ij.2}).indicator 1)
    (fun ij _ => measurable_const.indicator (hmeas_edge ij))
  rw [hsum_eq]
  simp_rw [lintegral_indicator_one (hmeas_edge _)]
  -- Step 2: By permutation invariance, every (i, j) has the same measure as (0, 0)
  have hsymm : ∀ ij : Fin (n' + 1) × Fin (m' + 1),
      law (n' + 1) (m' + 1) {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
          (fun l => scale |ω.2.2.2| (ω.2.1 l)) ij.1 ij.2} =
      law (n' + 1) (m' + 1) {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
          (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
    rintro ⟨i, j⟩
    let σX := Equiv.swap (0 : Fin (n' + 1)) i
    let σY := Equiv.swap (0 : Fin (m' + 1)) j
    let eX := MeasurableEquiv.piCongrLeft (fun _ : Fin (n' + 1) => ℝ × ℝ) σX
    let eY := MeasurableEquiv.piCongrLeft (fun _ : Fin (m' + 1) => ℝ × ℝ) σY
    let eAll := eX.prodCongr (eY.prodCongr (MeasurableEquiv.refl (ℝ × ℝ)))
    have hmp : MeasurePreserving eAll (law (n' + 1) (m' + 1)) (law (n' + 1) (m' + 1)) :=
      (measurePreserving_piCongrLeft (fun _ => gauss2) σX).prod
        ((measurePreserving_piCongrLeft (fun _ => gauss2) σY).prod
          (MeasurePreserving.id _))
    have hpre : eAll ⁻¹' {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
          (fun l => scale |ω.2.2.2| (ω.2.1 l)) i j} =
        {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
          (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
      ext ⟨X, Y, s, t⟩
      have hX_apply : ∀ k, eX X k = X (σX k) := fun k => by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (n' + 1) => ℝ × ℝ) σX X (σX k)
        change Equiv.piCongrLeft (fun _ : Fin (n' + 1) => ℝ × ℝ) σX X k = X (σX k)
        rw [show σX (σX k) = k from Equiv.swap_apply_self 0 i k] at h
        exact h
      have hY_apply : ∀ l, eY Y l = Y (σY l) := fun l => by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m' + 1) => ℝ × ℝ) σY Y (σY l)
        change Equiv.piCongrLeft (fun _ : Fin (m' + 1) => ℝ × ℝ) σY Y l = Y (σY l)
        rw [show σY (σY l) = l from Equiv.swap_apply_self 0 j l] at h
        exact h
      have hX_i : eX X i = X 0 := by rw [hX_apply]; simp [σX]
      have hY_j : eY Y j = Y 0 := by rw [hY_apply]; simp [σY]
      simp only [mem_preimage, mem_ofPred_eq, eAll, MeasurableEquiv.prodCongr,
        Equiv.prodCongr_apply, MeasurableEquiv.coe_mk, Prod.map_apply, IsNewEdge]
      change (((∀ k, k ≠ i → 0 < cross (scale |s| (eX X i)) (scale |t| (eY Y j)) (scale |s| (eX X k))) ∧
               (∀ l, l ≠ j → 0 < cross (scale |s| (eX X i)) (scale |t| (eY Y j)) (scale |t| (eY Y l)))) ∨
              ((∀ k, k ≠ i → cross (scale |s| (eX X i)) (scale |t| (eY Y j)) (scale |s| (eX X k)) < 0) ∧
               (∀ l, l ≠ j → cross (scale |s| (eX X i)) (scale |t| (eY Y j)) (scale |t| (eY Y l)) < 0))) ↔ _
      simp_rw [hX_i, hY_j, hX_apply, hY_apply]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left
          refine ⟨fun k hk => ?_, fun l hl => ?_⟩
          · have := h1 (σX k) (by intro heq; exact hk (σX.injective (by simpa [σX] using heq)))
            simpa [σX] using this
          · have := h2 (σY l) (by intro heq; exact hl (σY.injective (by simpa [σY] using heq)))
            simpa [σY] using this
        · right
          refine ⟨fun k hk => ?_, fun l hl => ?_⟩
          · have := h1 (σX k) (by intro heq; exact hk (σX.injective (by simpa [σX] using heq)))
            simpa [σX] using this
          · have := h2 (σY l) (by intro heq; exact hl (σY.injective (by simpa [σY] using heq)))
            simpa [σY] using this
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left
          refine ⟨fun k hk => h1 (σX k) (by intro heq; exact hk (σX.injective (by simpa [σX] using heq))),
                  fun l hl => h2 (σY l) (by intro heq; exact hl (σY.injective (by simpa [σY] using heq)))⟩
        · right
          refine ⟨fun k hk => h1 (σX k) (by intro heq; exact hk (σX.injective (by simpa [σX] using heq))),
                  fun l hl => h2 (σY l) (by intro heq; exact hl (σY.injective (by simpa [σY] using heq)))⟩
    rw [← hmp.measure_preimage (hmeas_edge (i, j)).nullMeasurableSet, hpre]
  simp_rw [hsymm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  -- Step 3: Split IsNewEdge into PosSide ∪ NegSide and reflect to equate NegSide = PosSide
  have hunion : {ω : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ |
      IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} =
      {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} ∪
      {ω | NegSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := rfl
  have hrefl : law (n' + 1) (m' + 1)
      {ω | NegSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} =
      law (n' + 1) (m' + 1)
      {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
    let r2 : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
    have hr2_mp : MeasurePreserving r2 gauss2 gauss2 := by
      unfold gauss2
      have hneg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
        ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
      exact (MeasurePreserving.id _).prod hneg
    have hX_mp : MeasurePreserving (fun X : Fin (n' + 1) → ℝ × ℝ => fun k => r2 (X k))
        (Measure.pi fun _ => gauss2) (Measure.pi fun _ => gauss2) :=
      MeasureTheory.measurePreserving_pi _ _ (fun _ => hr2_mp)
    have hY_mp : MeasurePreserving (fun Y : Fin (m' + 1) → ℝ × ℝ => fun l => r2 (Y l))
        (Measure.pi fun _ => gauss2) (Measure.pi fun _ => gauss2) :=
      MeasureTheory.measurePreserving_pi _ _ (fun _ => hr2_mp)
    let rAll := fun ω : (Fin (n' + 1) → ℝ × ℝ) × (Fin (m' + 1) → ℝ × ℝ) × ℝ × ℝ =>
      ((fun k => r2 (ω.1 k)), (fun l => r2 (ω.2.1 l)), ω.2.2)
    have hrAll_mp : MeasurePreserving rAll (law (n' + 1) (m' + 1)) (law (n' + 1) (m' + 1)) :=
      hX_mp.prod (hY_mp.prod (MeasurePreserving.id _))
    have hpre : rAll ⁻¹' {ω | NegSide (fun k => scale |ω.2.2.1| (ω.1 k))
        (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} =
        {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k))
        (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
      ext ⟨X, Y, s, t⟩
      simp only [mem_preimage, mem_ofPred_eq, rAll, NegSide, PosSide, r2, cross, scale]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k hk => ?_, fun l hl => ?_⟩
      · have := h1 k hk; linarith
      · have := h2 l hl; linarith
      · have := h1 k hk; linarith
      · have := h2 l hl; linarith
    rw [← hrAll_mp.measure_preimage (measurableSet_negSide 0 0).nullMeasurableSet, hpre]
  have hle : law (n' + 1) (m' + 1)
      {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} ≤
      2 * law (n' + 1) (m' + 1)
      {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0} := by
    rw [hunion]
    calc law (n' + 1) (m' + 1) (_ ∪ _)
        ≤ law (n' + 1) (m' + 1) _ + law (n' + 1) (m' + 1) _ := measure_union_le _ _
      _ = 2 * law (n' + 1) (m' + 1) _ := by rw [hrefl, two_mul]
  calc ((n' + 1 : ℕ) : ENNReal) * ((m' + 1 : ℕ) : ENNReal) *
        law (n' + 1) (m' + 1)
          {ω | IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k))
            (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0}
      ≤ ((n' + 1 : ℕ) : ENNReal) * ((m' + 1 : ℕ) : ENNReal) *
        (2 * law (n' + 1) (m' + 1)
          {ω | PosSide (fun k => scale |ω.2.2.1| (ω.1 k))
            (fun l => scale |ω.2.2.2| (ω.2.1 l)) 0 0}) := by gcongr
    _ = (2 * ((n' + 1 : ℕ) : ENNReal) * ((m' + 1 : ℕ) : ENNReal)) *
        ∫⁻ st : ℝ × ℝ,
          (if st.1 ≠ 0 ∧ st.2 ≠ 0 then Jval (n' + 1 - 1) (m' + 1 - 1) |st.1| |st.2| else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, posSide_law_eq_conditioned hn' hm']
        ring

/-! ### Part 3: 4D Blaschke-Petkantschin change of variables -/

private lemma lintegral_max_linear_gauss2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ z : ℝ × ℝ, (if a * z.1 < b * z.2 then
      ENNReal.ofReal (b * z.2 - a * z.1) else 0) ∂gauss2 =
    ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (2 * Real.pi)) := by
  let L : ℝ × ℝ → ℝ := fun z => (-a) * z.1 + b * z.2
  let v : ℝ≥0 := ⟨a ^ 2 + b ^ 2, by positivity⟩
  have hv_val : (v : ℝ) = a ^ 2 + b ^ 2 := rfl
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congr_arg NNReal.toReal h
    rw [hv_val] at h0
    nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb]
  have hmap : gauss2.map L = gaussianReal 0 v := by
    have h := gauss2_linear_comb_general (-a) b
    have hsq : (⟨(-a) ^ 2 + b ^ 2, by positivity⟩ : ℝ≥0) = v := Subtype.ext (by simp [v])
    rw [hsq] at h
    exact h
  have hind : ∀ z : ℝ × ℝ,
      (if a * z.1 < b * z.2 then ENNReal.ofReal (b * z.2 - a * z.1) else 0) =
      (Ioi (0 : ℝ)).indicator (fun w => ENNReal.ofReal w) (L z) := by
    intro z
    by_cases h : a * z.1 < b * z.2
    · have hL : L z ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi, L]; linarith
      rw [if_pos h, indicator_of_mem hL]
      congr 1; dsimp [L]; ring
    · have hL : L z ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, L]; linarith
      rw [if_neg h, indicator_of_notMem hL]
  simp_rw [hind]
  have hmeas_ind : Measurable ((Ioi (0 : ℝ)).indicator (fun w => ENNReal.ofReal w)) :=
    (Measurable.ennreal_ofReal measurable_id).indicator measurableSet_Ioi
  have hL_meas : Measurable L := by dsimp [L]; fun_prop
  rw [← lintegral_map hmeas_ind hL_meas, hmap, lintegral_indicator measurableSet_Ioi]
  rw [gaussianReal_of_var_ne_zero 0 hv,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 v)
        (by fun_prop : Measurable fun w : ℝ => ENNReal.ofReal w) measurableSet_Ioi]
  simp only [Pi.mul_apply]
  have hfact : ∫⁻ w in Ioi (0 : ℝ), gaussianPDF 0 v w * ENNReal.ofReal w =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (a ^ 2 + b ^ 2)))⁻¹) *
        ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (w * Real.exp (-(1 / (2 * (a ^ 2 + b ^ 2))) * w ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    simp only [gaussianPDF, gaussianPDFReal, sub_zero]
    rw [hv_val, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have harg : -w ^ 2 / (2 * (a ^ 2 + b ^ 2)) = -(1 / (2 * (a ^ 2 + b ^ 2))) * w ^ 2 := by ring
    rw [harg]
    ring
  rw [hfact, lintegral_t_mul_exp_neg_sq (by positivity : (0 : ℝ) < 1 / (2 * (a ^ 2 + b ^ 2)))]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.sqrt_mul hpi.le, mul_inv]
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 :=
    Real.mul_self_sqrt hab.le
  have h1 : 1 / (2 * (1 / (2 * (a ^ 2 + b ^ 2)))) = a ^ 2 + b ^ 2 := by field_simp
  rw [h1]
  have hsq_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 hab).ne'
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  field_simp
  linarith [hsq]

private lemma lintegral_fin4 (h : (Fin 4 → ℝ) → ℝ≥0∞) (hm : Measurable h) :
    ∫⁻ x : Fin 4 → ℝ, h x =
      ∫⁻ x₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, ∫⁻ x₃ : ℝ, h ![x₀, x₁, x₂, x₃] := by
  have hstep : ∀ {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f),
      ∫⁻ x : Fin (k + 1) → ℝ, f x =
        ∫⁻ a : ℝ, ∫⁻ y : Fin k → ℝ, f (Fin.cons a y) := by
    intro k f hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
    have hinv : ∀ x : Fin (k + 1) → ℝ, f x = f (Fin.cons (α := fun _ => ℝ) (e x).1 (e x).2) := by
      intro x
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [e]
      · intro j; rfl
    have hmeas_cons : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 p.2)) := by
      have hm_c : Measurable (fun p : ℝ × (Fin k → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
        rw [measurable_pi_iff]
        intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]; exact measurable_fst
        · intro j; simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
      exact hf.comp hm_c
    calc ∫⁻ x : Fin (k + 1) → ℝ, f x
        = ∫⁻ x : Fin (k + 1) → ℝ, f (Fin.cons (α := fun _ => ℝ) (e x).1 (e x).2) :=
          lintegral_congr hinv
      _ = ∫⁻ p : ℝ × (Fin k → ℝ), f (Fin.cons (α := fun _ => ℝ) p.1 p.2) ∂(volume.prod volume) := by
          rw [← hmp.map_eq, lintegral_map hmeas_cons e.measurable]
      _ = ∫⁻ a : ℝ, ∫⁻ y : Fin k → ℝ, f (Fin.cons (α := fun _ => ℝ) a y) :=
          lintegral_prod _ hmeas_cons.aemeasurable
  rw [hstep h hm]
  refine lintegral_congr fun x₀ => ?_
  have hm1 : Measurable (fun y : Fin 3 → ℝ => h (Fin.cons x₀ y)) := by
    refine hm.comp ?_
    rw [measurable_pi_iff]; intro i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp only [Fin.cons_succ]; exact measurable_pi_apply j
  rw [hstep _ hm1]
  refine lintegral_congr fun x₁ => ?_
  have hm2 : Measurable (fun y : Fin 2 → ℝ => h (Fin.cons x₀ (Fin.cons x₁ y))) := by
    refine hm1.comp ?_
    rw [measurable_pi_iff]; intro i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp only [Fin.cons_succ]; exact measurable_pi_apply j
  rw [hstep _ hm2]
  refine lintegral_congr fun x₂ => ?_
  have hm3 : Measurable (fun y : Fin 1 → ℝ => h (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ y)))) := by
    refine hm2.comp ?_
    rw [measurable_pi_iff]; intro i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp only [Fin.cons_succ]; exact measurable_pi_apply j
  rw [hstep _ hm3]
  refine lintegral_congr fun x₃ => ?_
  have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim :=
    Measure.volume_pi_eq_dirac
  rw [hvol0, lintegral_dirac' _ (by fun_prop)]
  rfl

private lemma det_fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
               A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
               A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
               A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
               A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h0 : ∀ j : Fin 3, (0 : Fin 4).succAbove j = j.succ := fun _ => rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h0, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2,
    Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
  ring

private noncomputable def bpF (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(x 1 / a) * Real.cos (x 0) - x 2 * Real.sin (x 0),
    (x 1 / a) * Real.sin (x 0) + x 2 * Real.cos (x 0),
    (x 1 / b) * Real.cos (x 0) - x 3 * Real.sin (x 0),
    (x 1 / b) * Real.sin (x 0) + x 3 * Real.cos (x 0)]

private noncomputable def bpM (a b : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-(x 1 / a) * Real.sin (x 0) - x 2 * Real.cos (x 0), (1 / a) * Real.cos (x 0), -Real.sin (x 0), 0],
    ![ (x 1 / a) * Real.cos (x 0) - x 2 * Real.sin (x 0), (1 / a) * Real.sin (x 0),  Real.cos (x 0), 0],
    ![-(x 1 / b) * Real.sin (x 0) - x 3 * Real.cos (x 0), (1 / b) * Real.cos (x 0), 0, -Real.sin (x 0)],
    ![ (x 1 / b) * Real.cos (x 0) - x 3 * Real.sin (x 0), (1 / b) * Real.sin (x 0), 0,  Real.cos (x 0)]]

private lemma det_bpM {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : Fin 4 → ℝ) :
    (bpM a b x).det = -((b * x 3 - a * x 2) / (a * b)) := by
  let Rmat : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![Real.cos (x 0), -Real.sin (x 0), 0, 0],
      ![Real.sin (x 0),  Real.cos (x 0), 0, 0],
      ![0, 0, Real.cos (x 0), -Real.sin (x 0)],
      ![0, 0, Real.sin (x 0),  Real.cos (x 0)]]
  let Bmat : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![-x 2,     1 / a, 0, 0],
      ![x 1 / a,  0,     1, 0],
      ![-x 3,     1 / b, 0, 0],
      ![x 1 / b,  0,     0, 1]]
  have hmul : bpM a b x = Rmat * Bmat := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [bpM, Rmat, Bmat] <;> ring
  have hdetR : Rmat.det = 1 := by
    rw [det_fin4]
    dsimp only [Rmat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 + 1) * Real.sin_sq_add_cos_sq (x 0)
  have hdetB : Bmat.det = -((b * x 3 - a * x 2) / (a * b)) := by
    rw [det_fin4]
    dsimp only [Bmat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [ha, hb]
    ring
  rw [hmul, Matrix.det_mul, hdetR, one_mul, hdetB]

private lemma hasFDerivAt_bpF (a b : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (bpF a b) (Matrix.toLin' (bpM a b x)).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  intro i
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hp0
  have hsin := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hp0
  have hp1a := hp1.const_mul a⁻¹
  have hp1b := hp1.const_mul b⁻¹
  fin_cases i
  · change HasFDerivAt (fun y : Fin 4 → ℝ => bpF a b y 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap) x
    have h := (hp1a.mul hcos).sub (hp2.mul hsin)
    have hfun : (fun y : Fin 4 → ℝ => bpF a b y 0) =
        (((fun y : Fin 4 → ℝ => a⁻¹ * y 1) * (Real.cos ∘ fun z : Fin 4 → ℝ => z 0)) -
          (fun z : Fin 4 → ℝ => z 2) * (Real.sin ∘ fun z : Fin 4 → ℝ => z 0)) := by
      ext y; change (y 1 / a) * Real.cos (y 0) - y 2 * Real.sin (y 0) = _; simp [div_eq_inv_mul]
    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap =
        ((a⁻¹ * x 1) • ((-Real.sin (x 0)) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.cos ∘ fun z : Fin 4 → ℝ => z 0) x • (a⁻¹ • ContinuousLinearMap.proj (1 : Fin 4))) -
        (x 2 • (Real.cos (x 0) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.sin ∘ fun z : Fin 4 → ℝ => z 0) x • ContinuousLinearMap.proj (2 : Fin 4)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Function.comp_apply, smul_eq_mul]
      simp [bpM]
      ring
    rw [hfun, heq]
    exact h
  · change HasFDerivAt (fun y : Fin 4 → ℝ => bpF a b y 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap) x
    have h := (hp1a.mul hsin).add (hp2.mul hcos)
    have hfun : (fun y : Fin 4 → ℝ => bpF a b y 1) =
        (((fun y : Fin 4 → ℝ => a⁻¹ * y 1) * (Real.sin ∘ fun z : Fin 4 → ℝ => z 0)) +
          (fun z : Fin 4 → ℝ => z 2) * (Real.cos ∘ fun z : Fin 4 → ℝ => z 0)) := by
      ext y; change (y 1 / a) * Real.sin (y 0) + y 2 * Real.cos (y 0) = _; simp [div_eq_inv_mul]
    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap =
        ((a⁻¹ * x 1) • (Real.cos (x 0) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.sin ∘ fun z : Fin 4 → ℝ => z 0) x • (a⁻¹ • ContinuousLinearMap.proj (1 : Fin 4))) +
        (x 2 • ((-Real.sin (x 0)) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.cos ∘ fun z : Fin 4 → ℝ => z 0) x • ContinuousLinearMap.proj (2 : Fin 4)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Function.comp_apply, smul_eq_mul]
      simp [bpM]
      ring
    rw [hfun, heq]
    exact h
  · change HasFDerivAt (fun y : Fin 4 → ℝ => bpF a b y 2)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap) x
    have h := (hp1b.mul hcos).sub (hp3.mul hsin)
    have hfun : (fun y : Fin 4 → ℝ => bpF a b y 2) =
        (((fun y : Fin 4 → ℝ => b⁻¹ * y 1) * (Real.cos ∘ fun z : Fin 4 → ℝ => z 0)) -
          (fun z : Fin 4 → ℝ => z 3) * (Real.sin ∘ fun z : Fin 4 → ℝ => z 0)) := by
      ext y; change (y 1 / b) * Real.cos (y 0) - y 3 * Real.sin (y 0) = _; simp [div_eq_inv_mul]
    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap =
        ((b⁻¹ * x 1) • ((-Real.sin (x 0)) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.cos ∘ fun z : Fin 4 → ℝ => z 0) x • (b⁻¹ • ContinuousLinearMap.proj (1 : Fin 4))) -
        (x 3 • (Real.cos (x 0) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.sin ∘ fun z : Fin 4 → ℝ => z 0) x • ContinuousLinearMap.proj (3 : Fin 4)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Function.comp_apply, smul_eq_mul]
      simp [bpM]
      ring
    rw [hfun, heq]
    exact h
  · change HasFDerivAt (fun y : Fin 4 → ℝ => bpF a b y 3)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap) x
    have h := (hp1b.mul hsin).add (hp3.mul hcos)
    have hfun : (fun y : Fin 4 → ℝ => bpF a b y 3) =
        (((fun y : Fin 4 → ℝ => b⁻¹ * y 1) * (Real.sin ∘ fun z : Fin 4 → ℝ => z 0)) +
          (fun z : Fin 4 → ℝ => z 3) * (Real.cos ∘ fun z : Fin 4 → ℝ => z 0)) := by
      ext y; change (y 1 / b) * Real.sin (y 0) + y 3 * Real.cos (y 0) = _; simp [div_eq_inv_mul]
    have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
          (Matrix.toLin' (bpM a b x)).toContinuousLinearMap =
        ((b⁻¹ * x 1) • (Real.cos (x 0) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.sin ∘ fun z : Fin 4 → ℝ => z 0) x • (b⁻¹ • ContinuousLinearMap.proj (1 : Fin 4))) +
        (x 3 • ((-Real.sin (x 0)) • ContinuousLinearMap.proj (0 : Fin 4)) +
          (Real.cos ∘ fun z : Fin 4 → ℝ => z 0) x • ContinuousLinearMap.proj (3 : Fin 4)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Function.comp_apply, smul_eq_mul]
      simp [bpM]
      ring
    rw [hfun, heq]
    exact h

private lemma eval_z_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ z₁ : ℝ, ∫⁻ z₂ : ℝ,
      (if a * z₁ < b * z₂ then ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂) else 0) =
    ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (2 * Real.pi)) := by
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  rw [← lintegral_max_linear_gauss2 ha hb]
  have hdens : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (φ x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hm_z : Measurable (fun z : ℝ × ℝ =>
      if a * z.1 < b * z.2 then ENNReal.ofReal (b * z.2 - a * z.1) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (Measurable.ennreal_ofReal (by fun_prop)) measurable_const
  unfold gauss2
  rw [lintegral_prod _ hm_z.aemeasurable, hdens,
      lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_z.lintegral_prod_right']
  simp only [Pi.mul_apply]
  refine lintegral_congr fun z₁ => ?_
  have hm_z2 : Measurable (fun z₂ : ℝ =>
      if a * z₁ < b * z₂ then ENNReal.ofReal (b * z₂ - a * z₁) else 0) :=
    hm_z.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_z2]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z₂ => ?_
  split_ifs with h
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (φ_nonneg z₁),
        ← ENNReal.ofReal_mul (mul_nonneg (φ_nonneg z₁) (φ_nonneg z₂))]
    congr 1; ring
  · simp

private noncomputable def jIntegrand (n' m' : ℕ) (a b : ℝ) (y : Fin 4 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (φ (y 0) * φ (y 1) * φ (y 2) * φ (y 3)) *
    (if b * y 2 - a * y 0 ≠ 0 ∨ b * y 3 - a * y 1 ≠ 0 then
      ENNReal.ofReal (Φ (dot2 (y 0, y 1) (unitNormal a b (y 0, y 1) (y 2, y 3))) ^ n' *
        Φ (dot2 (y 2, y 3) (unitNormal a b (y 0, y 1) (y 2, y 3))) ^ m')
    else 0)

private def bpS (a b : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 0 ∈ Ioo (-Real.pi) Real.pi ∧ a * x 2 < b * x 3}

private lemma measurableSet_bpS (a b : ℝ) : MeasurableSet (bpS a b) :=
  (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_const.mul (measurable_pi_apply 2))
      (measurable_const.mul (measurable_pi_apply 3)))

private lemma Jval_eq_fin4 (n' m' : ℕ) (a b : ℝ) :
    Jval n' m' a b = ∫⁻ y : Fin 4 → ℝ, jIntegrand n' m' a b y := by
  have hΦ_meas : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  have hg4_meas : Measurable (jIntegrand n' m' a b) := by
    unfold jIntegrand
    refine Measurable.mul ?_ ?_
    · refine Measurable.ennreal_ofReal ?_
      have h0 : Measurable (fun y : Fin 4 → ℝ => φ (y 0)) := hφ_meas.comp (measurable_pi_apply 0)
      have h1 : Measurable (fun y : Fin 4 → ℝ => φ (y 1)) := hφ_meas.comp (measurable_pi_apply 1)
      have h2 : Measurable (fun y : Fin 4 → ℝ => φ (y 2)) := hφ_meas.comp (measurable_pi_apply 2)
      have h3 : Measurable (fun y : Fin 4 → ℝ => φ (y 3)) := hφ_meas.comp (measurable_pi_apply 3)
      exact ((h0.mul h1).mul h2).mul h3
    · refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
          (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      · have hdot1 : Measurable (fun y : Fin 4 → ℝ =>
            dot2 (y 0, y 1) (unitNormal a b (y 0, y 1) (y 2, y 3))) := by
          unfold dot2 unitNormal; fun_prop
        have hdot2 : Measurable (fun y : Fin 4 → ℝ =>
            dot2 (y 2, y 3) (unitNormal a b (y 0, y 1) (y 2, y 3))) := by
          unfold dot2 unitNormal; fun_prop
        exact Measurable.ennreal_ofReal (((hΦ_meas.comp hdot1).pow_const n').mul
          ((hΦ_meas.comp hdot2).pow_const m'))
  rw [lintegral_fin4 (jIntegrand n' m' a b) hg4_meas]
  unfold Jval
  have hdens : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (φ x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  let h_uv : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun uv =>
    if b * uv.2.1 - a * uv.1.1 ≠ 0 ∨ b * uv.2.2 - a * uv.1.2 ≠ 0 then
      ENNReal.ofReal (Φ (dot2 uv.1 (unitNormal a b uv.1 uv.2)) ^ n' *
        Φ (dot2 uv.2 (unitNormal a b uv.1 uv.2)) ^ m')
    else 0
  have hm_uv : Measurable h_uv := by
    dsimp [h_uv]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
        (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    · have hdot1 : Measurable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
          dot2 uv.1 (unitNormal a b uv.1 uv.2)) := by unfold dot2 unitNormal; fun_prop
      have hdot2 : Measurable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
          dot2 uv.2 (unitNormal a b uv.1 uv.2)) := by unfold dot2 unitNormal; fun_prop
      exact Measurable.ennreal_ofReal (((hΦ_meas.comp hdot1).pow_const n').mul
        ((hΦ_meas.comp hdot2).pow_const m'))
  change ∫⁻ uv, h_uv uv ∂(gauss2.prod gauss2) = _
  rw [lintegral_prod _ hm_uv.aemeasurable]
  unfold gauss2
  rw [lintegral_prod _ hm_uv.lintegral_prod_right'.aemeasurable]
  rw [hdens, lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal
    (hm_uv.lintegral_prod_right'.lintegral_prod_right')]
  simp only [Pi.mul_apply]
  refine lintegral_congr fun u₁ => ?_
  have hm_u2 : Measurable (fun u₂ : ℝ =>
      ∫⁻ v : ℝ × ℝ, h_uv ((u₁, u₂), v) ∂((volume.withDensity fun x => ENNReal.ofReal (φ x)).prod
        (volume.withDensity fun x => ENNReal.ofReal (φ x)))) :=
    hm_uv.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_u2]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u₂ => ?_
  have hm_v : Measurable (fun v : ℝ × ℝ => h_uv ((u₁, u₂), v)) :=
    hm_uv.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hm_v.aemeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_v.lintegral_prod_right']
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v₁ => ?_
  have hm_v2 : Measurable (fun v₂ : ℝ => h_uv ((u₁, u₂), (v₁, v₂))) :=
    hm_v.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_v2]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v₂ => ?_
  simp only [jIntegrand, h_uv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (φ_nonneg u₁),
      ← ENNReal.ofReal_mul (mul_nonneg (φ_nonneg u₁) (φ_nonneg u₂)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (φ_nonneg u₁) (φ_nonneg u₂)) (φ_nonneg v₁))]

private lemma bpF_ae_univ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bpF a b '' bpS a b =ᵐ[volume] univ := by
  let S := bpS a b
  let F := bpF a b
  rw [ae_eq_univ]
  let K : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (((LinearMap.proj (2 : Fin 4)).smulRight b) -
      ((LinearMap.proj (0 : Fin 4)).smulRight a))
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ K := by rw [htop]; trivial
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, zero_mul, one_mul, zero_sub, neg_eq_zero] at hmem
    exact ha.ne' hmem
  have hK_zero : volume (K : Set (Fin 4 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  refine measure_mono_null ?_ hK_zero
  intro y hy
  simp only [SetLike.mem_coe, K, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]
  by_contra hd1_raw
  have hd1 : b * y 2 - a * y 0 ≠ 0 := fun h => hd1_raw (by linarith)
  apply hy
  -- Construct preimage x ∈ S with F x = y
  let d₁ : ℝ := b * y 2 - a * y 0
  let d₂ : ℝ := b * y 3 - a * y 1
  have hd_sq : 0 < d₁ ^ 2 + d₂ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd1) (sq_nonneg d₂)
  let L : ℝ := Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.2 hd_sq
  let z : ℂ := ⟨d₂ / L, -d₁ / L⟩
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    have hL2 : L ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt hd_sq.le
    field_simp [hL_pos.ne']
    nlinarith [hL2]
  have hz_norm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z, hz_norm_sq]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let θ : ℝ := z.arg
  have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := by
    refine ⟨Complex.neg_pi_lt_arg z, ?_⟩
    rw [Complex.arg_lt_pi_iff]
    right
    dsimp [z]
    exact div_ne_zero (neg_ne_zero.2 hd1) hL_pos.ne'
  have hcos : Real.cos θ = d₂ / L := by
    dsimp [θ]; rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin θ = -d₁ / L := by
    dsimp [θ]; rw [Complex.sin_arg, hz_norm, div_one]
  let p : ℝ := a * (y 0 * Real.cos θ + y 1 * Real.sin θ)
  let z₁ : ℝ := -y 0 * Real.sin θ + y 1 * Real.cos θ
  let z₂ : ℝ := -y 2 * Real.sin θ + y 3 * Real.cos θ
  refine ⟨![θ, p, z₁, z₂], ?_, ?_⟩
  · refine ⟨hθ_mem, ?_⟩
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hdiff : b * z₂ - a * z₁ = L := by
      dsimp [z₁, z₂]
      have hlin : b * (-y 2 * Real.sin θ + y 3 * Real.cos θ) -
          a * (-y 0 * Real.sin θ + y 1 * Real.cos θ) = -d₁ * Real.sin θ + d₂ * Real.cos θ := by
        dsimp [d₁, d₂]; ring
      rw [hlin, hsin, hcos]
      have hL2 : L ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt hd_sq.le
      field_simp [hL_pos.ne']
      nlinarith [hL2]
    linarith
  · have hp_b : p / b = y 2 * Real.cos θ + y 3 * Real.sin θ := by
      have hzero : b * (y 2 * Real.cos θ + y 3 * Real.sin θ) - p = 0 := by
        dsimp [p]
        have hlin : b * (y 2 * Real.cos θ + y 3 * Real.sin θ) -
            a * (y 0 * Real.cos θ + y 1 * Real.sin θ) = d₁ * Real.cos θ + d₂ * Real.sin θ := by
          dsimp [d₁, d₂]; ring
        rw [hlin, hcos, hsin]
        ring
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp [hb_ne]
      linarith
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i
    · simp only [bpF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      dsimp [p, z₁]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      linear_combination y 0 * hsc
    · simp only [bpF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      dsimp [p, z₁]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      linear_combination y 1 * hsc
    · simp only [bpF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      rw [hp_b]
      dsimp [z₂]
      linear_combination y 2 * hsc
    · simp only [bpF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      rw [hp_b]
      dsimp [z₂]
      linear_combination y 3 * hsc

private lemma bpF_injOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InjOn (bpF a b) (bpS a b) := by
  intro x hx y hy hxy
  have h0 : bpF a b x 0 = bpF a b y 0 := congr_fun hxy 0
  have h1 : bpF a b x 1 = bpF a b y 1 := congr_fun hxy 1
  have h2 : bpF a b x 2 = bpF a b y 2 := congr_fun hxy 2
  have h3 : bpF a b x 3 = bpF a b y 3 := congr_fun hxy 3
  simp only [bpF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 h3
  let Lx : ℝ := b * x 3 - a * x 2
  let Ly : ℝ := b * y 3 - a * y 2
  have hLx : 0 < Lx := sub_pos.2 hx.2
  have hLy : 0 < Ly := sub_pos.2 hy.2
  have hd1 : -Lx * Real.sin (x 0) = -Ly * Real.sin (y 0) := by
    have hx1 : b * ((x 1 / b) * Real.cos (x 0) - x 3 * Real.sin (x 0)) -
        a * ((x 1 / a) * Real.cos (x 0) - x 2 * Real.sin (x 0)) = -Lx * Real.sin (x 0) := by
      dsimp [Lx]; field_simp [ha.ne', hb.ne']; ring
    have hy1 : b * ((y 1 / b) * Real.cos (y 0) - y 3 * Real.sin (y 0)) -
        a * ((y 1 / a) * Real.cos (y 0) - y 2 * Real.sin (y 0)) = -Ly * Real.sin (y 0) := by
      dsimp [Ly]; field_simp [ha.ne', hb.ne']; ring
    rw [← hx1, ← hy1, h2, h0]
  have hd2 : Lx * Real.cos (x 0) = Ly * Real.cos (y 0) := by
    have hx2 : b * ((x 1 / b) * Real.sin (x 0) + x 3 * Real.cos (x 0)) -
        a * ((x 1 / a) * Real.sin (x 0) + x 2 * Real.cos (x 0)) = Lx * Real.cos (x 0) := by
      dsimp [Lx]; field_simp [ha.ne', hb.ne']; ring
    have hy2 : b * ((y 1 / b) * Real.sin (y 0) + y 3 * Real.cos (y 0)) -
        a * ((y 1 / a) * Real.sin (y 0) + y 2 * Real.cos (y 0)) = Ly * Real.cos (y 0) := by
      dsimp [Ly]; field_simp [ha.ne', hb.ne']; ring
    rw [← hx2, ← hy2, h3, h1]
  have hL_eq : Lx = Ly := by
    have hsq : Lx ^ 2 = Ly ^ 2 := by
      calc Lx ^ 2 = (-Lx * Real.sin (x 0)) ^ 2 + (Lx * Real.cos (x 0)) ^ 2 := by
            linear_combination -Lx ^ 2 * Real.sin_sq_add_cos_sq (x 0)
        _ = (-Ly * Real.sin (y 0)) ^ 2 + (Ly * Real.cos (y 0)) ^ 2 := by rw [hd1, hd2]
        _ = Ly ^ 2 := by linear_combination Ly ^ 2 * Real.sin_sq_add_cos_sq (y 0)
    nlinarith
  have hcos_eq : Real.cos (x 0) = Real.cos (y 0) := by
    rw [hL_eq] at hd2
    exact mul_left_cancel₀ hLy.ne' hd2
  have hsin_eq : Real.sin (x 0) = Real.sin (y 0) := by
    rw [hL_eq] at hd1
    exact mul_left_cancel₀ (neg_ne_zero.2 hLy.ne') hd1
  have hx0_eq : x 0 = y 0 := by
    have harg_x := Complex.arg_cos_add_sin_mul_I (⟨hx.1.1, hx.1.2.le⟩ : x 0 ∈ Ioc (-Real.pi) Real.pi)
    have harg_y := Complex.arg_cos_add_sin_mul_I (⟨hy.1.1, hy.1.2.le⟩ : y 0 ∈ Ioc (-Real.pi) Real.pi)
    rw [← harg_x, ← harg_y]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
  rw [← hx0_eq] at h0 h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq (x 0)
  have hx1_eq : x 1 = y 1 := by
    have heq : x 1 / a = y 1 / a := by
      linear_combination Real.cos (x 0) * h0 + Real.sin (x 0) * h1 + (y 1 / a - x 1 / a) * hsc
    exact (div_left_inj' ha.ne').1 heq
  have hx2_eq : x 2 = y 2 := by
    linear_combination -Real.sin (x 0) * h0 + Real.cos (x 0) * h1 + (y 2 - x 2) * hsc
  have hx3_eq : x 3 = y 3 := by
    linear_combination -Real.sin (x 0) * h2 + Real.cos (x 0) * h3 + (y 3 - x 3) * hsc
  ext i; fin_cases i <;> assumption

private lemma eval_Jval {n' m' : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Jval n' m' a b =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.sqrt (a ^ 2 + b ^ 2) / (a * b)) *
        ∫⁻ p : ℝ, ENNReal.ofReal
          (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') := by
  have hΦ_meas : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  rw [Jval_eq_fin4]
  let S := bpS a b
  let F := bpF a b
  let g4 := jIntegrand n' m' a b
  have hS_meas : MeasurableSet S := measurableSet_bpS a b
  let DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fun x =>
    (Matrix.toLin' (bpM a b x)).toContinuousLinearMap
  have hDF : ∀ x ∈ S, HasFDerivWithinAt F (DF x) S x := fun x _ =>
    (hasFDerivAt_bpF a b x).hasFDerivWithinAt
  have hdet : ∀ x ∈ S, |(DF x).det| = (b * x 3 - a * x 2) / (a * b) := by
    intro x hx
    have hdet_eq : (DF x).det = (bpM a b x).det := by
      change LinearMap.det (Matrix.toLin' (bpM a b x)) = (bpM a b x).det
      exact LinearMap.det_toLin' (bpM a b x)
    rw [hdet_eq, det_bpM ha.ne' hb.ne' x, abs_neg,
        abs_of_pos (div_pos (sub_pos.2 hx.2) (mul_pos ha hb))]
  -- Step 3: Apply the 4D change-of-variables formula
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas hDF (bpF_injOn ha hb) g4
  rw [← setLIntegral_univ, ← setLIntegral_congr (bpF_ae_univ ha hb), hchg]
  -- Simplify the integrand on S
  have hintegrand : ∀ x ∈ S,
      ENNReal.ofReal |(DF x).det| * g4 (F x) =
      ENNReal.ofReal (1 / (a * b)) *
        ENNReal.ofReal (φ (x 1 / a) * Φ (x 1 / a) ^ n' * φ (x 1 / b) * Φ (x 1 / b) ^ m') *
        ENNReal.ofReal ((b * x 3 - a * x 2) * φ (x 2) * φ (x 3)) := by
    intro x hx
    rw [hdet x hx]
    have hL_pos : 0 < b * x 3 - a * x 2 := sub_pos.2 hx.2
    have hsc := Real.sin_sq_add_cos_sq (x 0)
    have hF0 : F x 0 = (x 1 / a) * Real.cos (x 0) - x 2 * Real.sin (x 0) := rfl
    have hF1 : F x 1 = (x 1 / a) * Real.sin (x 0) + x 2 * Real.cos (x 0) := rfl
    have hF2 : F x 2 = (x 1 / b) * Real.cos (x 0) - x 3 * Real.sin (x 0) := rfl
    have hF3 : F x 3 = (x 1 / b) * Real.sin (x 0) + x 3 * Real.cos (x 0) := rfl
    have hd1 : b * F x 2 - a * F x 0 = -(b * x 3 - a * x 2) * Real.sin (x 0) := by
      rw [hF0, hF2]; field_simp [ha.ne', hb.ne']; ring
    have hd2 : b * F x 3 - a * F x 1 = (b * x 3 - a * x 2) * Real.cos (x 0) := by
      rw [hF1, hF3]; field_simp [ha.ne', hb.ne']; ring
    have hne : b * F x 2 - a * F x 0 ≠ 0 ∨ b * F x 3 - a * F x 1 ≠ 0 := by
      by_contra h
      push Not at h
      have hsq : (b * x 3 - a * x 2) ^ 2 = 0 := by
        calc (b * x 3 - a * x 2) ^ 2
            = (-(b * x 3 - a * x 2) * Real.sin (x 0)) ^ 2 +
              ((b * x 3 - a * x 2) * Real.cos (x 0)) ^ 2 := by
                linear_combination -(b * x 3 - a * x 2) ^ 2 * hsc
          _ = (b * F x 2 - a * F x 0) ^ 2 + (b * F x 3 - a * F x 1) ^ 2 := by rw [hd1, hd2]
          _ = 0 := by rw [h.1, h.2]; norm_num
      nlinarith
    have hnorm : Real.sqrt ((b * F x 2 - a * F x 0) ^ 2 + (b * F x 3 - a * F x 1) ^ 2) =
        b * x 3 - a * x 2 := by
      rw [hd1, hd2]
      have heq : (-(b * x 3 - a * x 2) * Real.sin (x 0)) ^ 2 +
          ((b * x 3 - a * x 2) * Real.cos (x 0)) ^ 2 = (b * x 3 - a * x 2) ^ 2 := by
        linear_combination (b * x 3 - a * x 2) ^ 2 * hsc
      rw [heq, Real.sqrt_sq hL_pos.le]
    have hunit : unitNormal a b (F x 0, F x 1) (F x 2, F x 3) =
        (Real.cos (x 0), Real.sin (x 0)) := by
      unfold unitNormal
      dsimp only
      rw [hnorm, hd1, hd2]
      ext <;> dsimp <;> field_simp [hL_pos.ne']
    have hdot_u : dot2 (F x 0, F x 1) (Real.cos (x 0), Real.sin (x 0)) = x 1 / a := by
      unfold dot2; rw [hF0, hF1]; linear_combination (x 1 / a) * hsc
    have hdot_v : dot2 (F x 2, F x 3) (Real.cos (x 0), Real.sin (x 0)) = x 1 / b := by
      unfold dot2; rw [hF2, hF3]; linear_combination (x 1 / b) * hsc
    have hφ_prod : φ (F x 0) * φ (F x 1) * φ (F x 2) * φ (F x 3) =
        φ (x 1 / a) * φ (x 2) * φ (x 1 / b) * φ (x 3) := by
      have hu_sq : F x 0 ^ 2 + F x 1 ^ 2 = (x 1 / a) ^ 2 + x 2 ^ 2 := by
        rw [hF0, hF1]; linear_combination ((x 1 / a) ^ 2 + x 2 ^ 2) * hsc
      have hv_sq : F x 2 ^ 2 + F x 3 ^ 2 = (x 1 / b) ^ 2 + x 3 ^ 2 := by
        rw [hF2, hF3]; linear_combination ((x 1 / b) ^ 2 + x 3 ^ 2) * hsc
      simp only [φ_eq]
      have hexp : Real.exp (-(F x 0) ^ 2 / 2) * Real.exp (-(F x 1) ^ 2 / 2) *
          (Real.exp (-(F x 2) ^ 2 / 2) * Real.exp (-(F x 3) ^ 2 / 2)) =
          Real.exp (-(x 1 / a) ^ 2 / 2) * Real.exp (-(x 2) ^ 2 / 2) *
          (Real.exp (-(x 1 / b) ^ 2 / 2) * Real.exp (-(x 3) ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        linarith [hu_sq, hv_sq]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(F x 0) ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(F x 1) ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(F x 2) ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(F x 3) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ ^ 4 *
            (Real.exp (-(F x 0) ^ 2 / 2) * Real.exp (-(F x 1) ^ 2 / 2) *
              (Real.exp (-(F x 2) ^ 2 / 2) * Real.exp (-(F x 3) ^ 2 / 2))) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 4 *
            (Real.exp (-(x 1 / a) ^ 2 / 2) * Real.exp (-(x 2) ^ 2 / 2) *
              (Real.exp (-(x 1 / b) ^ 2 / 2) * Real.exp (-(x 3) ^ 2 / 2))) := by rw [hexp]
        _ = _ := by ring
    dsimp [g4, jIntegrand]
    rw [if_pos hne, hunit, hdot_u, hdot_v, hφ_prod]
    have hnn1 : 0 ≤ (b * x 3 - a * x 2) / (a * b) := div_nonneg hL_pos.le (mul_nonneg ha.le hb.le)
    have hnn2 : 0 ≤ φ (x 1 / a) * φ (x 2) * φ (x 1 / b) * φ (x 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (φ_nonneg _) (φ_nonneg _)) (φ_nonneg _)) (φ_nonneg _)
    have hnn3 : 0 ≤ φ (x 1 / a) * Φ (x 1 / a) ^ n' * φ (x 1 / b) * Φ (x 1 / b) ^ m' :=
      mul_nonneg (mul_nonneg (mul_nonneg (φ_nonneg _) (pow_nonneg (Φ_nonneg _) _)) (φ_nonneg _))
        (pow_nonneg (Φ_nonneg _) _)
    rw [← ENNReal.ofReal_mul hnn2, ← ENNReal.ofReal_mul hnn1,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (a * b)),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hnn3)]
    congr 1
    ring
  rw [setLIntegral_congr_fun hS_meas hintegrand]
  -- Step 4: Rewrite the set integral over S as a 4-fold iterated integral via lintegral_fin4
  rw [← lintegral_indicator hS_meas]
  have hm_a : Measurable (fun x : Fin 4 → ℝ =>
      ENNReal.ofReal (φ (x 1 / a) * Φ (x 1 / a) ^ n' * φ (x 1 / b) * Φ (x 1 / b) ^ m')) := by
    refine Measurable.ennreal_ofReal ?_
    have h1 : Measurable (fun x : Fin 4 → ℝ => φ (x 1 / a)) := hφ_meas.comp (by fun_prop)
    have h2 : Measurable (fun x : Fin 4 → ℝ => Φ (x 1 / a) ^ n') :=
      (hΦ_meas.comp (by fun_prop)).pow_const n'
    have h3 : Measurable (fun x : Fin 4 → ℝ => φ (x 1 / b)) := hφ_meas.comp (by fun_prop)
    have h4 : Measurable (fun x : Fin 4 → ℝ => Φ (x 1 / b) ^ m') :=
      (hΦ_meas.comp (by fun_prop)).pow_const m'
    exact ((h1.mul h2).mul h3).mul h4
  have hm_b : Measurable (fun x : Fin 4 → ℝ =>
      ENNReal.ofReal ((b * x 3 - a * x 2) * φ (x 2) * φ (x 3))) := by
    refine Measurable.ennreal_ofReal ?_
    have h1 : Measurable (fun x : Fin 4 → ℝ => b * x 3 - a * x 2) := by fun_prop
    have h2 : Measurable (fun x : Fin 4 → ℝ => φ (x 2)) := hφ_meas.comp (measurable_pi_apply 2)
    have h3 : Measurable (fun x : Fin 4 → ℝ => φ (x 3)) := hφ_meas.comp (measurable_pi_apply 3)
    exact (h1.mul h2).mul h3
  have hm_ind : Measurable (S.indicator fun x : Fin 4 → ℝ =>
      ENNReal.ofReal (1 / (a * b)) *
        ENNReal.ofReal (φ (x 1 / a) * Φ (x 1 / a) ^ n' * φ (x 1 / b) * Φ (x 1 / b) ^ m') *
        ENNReal.ofReal ((b * x 3 - a * x 2) * φ (x 2) * φ (x 3))) :=
    ((measurable_const.mul hm_a).mul hm_b).indicator hS_meas
  rw [lintegral_fin4 _ hm_ind]
  -- Factor out θ ∈ Ioo (-π) π, p ∈ ℝ, and (z₁, z₂)
  have hfactor : ∀ θ p z₁ z₂ : ℝ,
      S.indicator (fun x : Fin 4 → ℝ =>
        ENNReal.ofReal (1 / (a * b)) *
          ENNReal.ofReal (φ (x 1 / a) * Φ (x 1 / a) ^ n' * φ (x 1 / b) * Φ (x 1 / b) ^ m') *
          ENNReal.ofReal ((b * x 3 - a * x 2) * φ (x 2) * φ (x 3))) ![θ, p, z₁, z₂] =
      (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
        (ENNReal.ofReal (1 / (a * b)) *
          (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
            (if a * z₁ < b * z₂ then
              ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂)
            else 0))) := by
    intro θ p z₁ z₂
    have hmem : (![θ, p, z₁, z₂] : Fin 4 → ℝ) ∈ S ↔ θ ∈ Ioo (-Real.pi) Real.pi ∧ a * z₁ < b * z₂ := by
      simp [S, bpS]
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi <;> by_cases hz : a * z₁ < b * z₂
    · rw [indicator_of_mem (hmem.2 ⟨hθ, hz⟩), indicator_of_mem hθ, if_pos hz, one_mul]
      simp [mul_assoc]
    · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_mem hθ, if_neg hz]; simp
    · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_notMem hθ]; simp
    · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_notMem hθ]; simp
  simp_rw [hfactor]
  -- Pull constants out of each iterated integral and evaluate z₁, z₂ via eval_z_integral
  have hp_pull : ∀ θ : ℝ,
      ∫⁻ p : ℝ, ∫⁻ z₁ : ℝ, ∫⁻ z₂ : ℝ,
        (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
          (ENNReal.ofReal (1 / (a * b)) *
            (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
              (if a * z₁ < b * z₂ then ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂) else 0))) =
      (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
        (ENNReal.ofReal (1 / (a * b)) *
          ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (2 * Real.pi)) *
          ∫⁻ p : ℝ, ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m')) := by
    intro θ
    have hne1 : (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ ≠ ∞ := by
      by_cases h : θ ∈ Ioo (-Real.pi) Real.pi <;> simp [h]
    have hstep1 : ∀ p : ℝ,
        ∫⁻ z₁ : ℝ, ∫⁻ z₂ : ℝ,
          (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
            (ENNReal.ofReal (1 / (a * b)) *
              (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
                (if a * z₁ < b * z₂ then ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂) else 0))) =
        (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
          (ENNReal.ofReal (1 / (a * b)) *
            (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
              ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (2 * Real.pi)))) := by
      intro p
      have hinner : ∀ z₁ : ℝ,
          ∫⁻ z₂ : ℝ,
            (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
              (ENNReal.ofReal (1 / (a * b)) *
                (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
                  (if a * z₁ < b * z₂ then ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂) else 0))) =
          (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) θ *
            (ENNReal.ofReal (1 / (a * b)) *
              (ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m') *
                ∫⁻ z₂ : ℝ, if a * z₁ < b * z₂ then
                  ENNReal.ofReal ((b * z₂ - a * z₁) * φ z₁ * φ z₂) else 0)) := fun z₁ => by
        rw [lintegral_const_mul' _ _ hne1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ hne1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eval_z_integral ha hb]
    simp_rw [hstep1]
    rw [lintegral_const_mul' _ _ hne1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [mul_assoc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        mul_comm (∫⁻ p : ℝ, ENNReal.ofReal (φ (p / a) * Φ (p / a) ^ n' * φ (p / b) * Φ (p / b) ^ m'))]
  simp_rw [hp_pull]
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioo)]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul, Real.volume_Ioo]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (by linarith [Real.pi_pos]),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith [Real.pi_pos]) (by positivity))]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  calc (Real.pi - -Real.pi) * (1 / (a * b)) * (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (2 * Real.pi))
      = (2 * Real.pi) * Real.sqrt (a ^ 2 + b ^ 2) / (a * b * Real.sqrt (2 * Real.pi)) := by
        field_simp [ha.ne', hb.ne', hsq_ne]; ring
    _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * Real.sqrt (a ^ 2 + b ^ 2) /
          (a * b * Real.sqrt (2 * Real.pi)) := by rw [hsq]
    _ = Real.sqrt (2 * Real.pi) * Real.sqrt (a ^ 2 + b ^ 2) / (a * b) := by
        field_simp [ha.ne', hb.ne', hsq_ne]

/-! ### Part 4: Integrating out (s, t, p) -/

private lemma lintegral_univ_eq_Ioi_add_Iio (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x = (∫⁻ x in Ioi (0 : ℝ), f x) + (∫⁻ x in Iio (0 : ℝ), f x) := by
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio 0) :=
    Set.disjoint_left.2 fun x hx1 hx2 => lt_asymm (mem_Ioi.1 hx1) (mem_Iio.1 hx2)
  have hae : (Ioi (0 : ℝ) ∪ Iio 0 : Set ℝ) =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    have hsub : (Ioi (0 : ℝ) ∪ Iio 0)ᶜ = {0} := by
      ext x; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff]
      push Not
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
    rw [hsub, Real.volume_singleton]
  rw [← setLIntegral_univ, ← setLIntegral_congr hae,
      Measure.restrict_union hdisj measurableSet_Iio, lintegral_add_measure]

private lemma lintegral_Iio_eq_Ioi_neg (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Iio (0 : ℝ), f x = ∫⁻ x in Ioi (0 : ℝ), f (-x) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioi 0) x :=
    fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt
  have hanti : AntitoneOn (fun t : ℝ => -t) (Ioi (0 : ℝ)) := fun _ _ _ _ h => neg_le_neg h
  have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio 0 := by
    ext y; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨x, hx, hxy⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    measurableSet_Ioi hderiv hanti f
  rw [himg] at hchg
  simpa using hchg

private lemma lintegral_even_eq_two_mul_Ioi {f : ℝ → ℝ≥0∞} (heven : ∀ x, f (-x) = f x) :
    ∫⁻ x : ℝ, f x = 2 * ∫⁻ x in Ioi (0 : ℝ), f x := by
  rw [lintegral_univ_eq_Ioi_add_Iio, lintegral_Iio_eq_Ioi_neg]
  simp_rw [heven]
  rw [two_mul]

private noncomputable def quadG (n' m' : ℕ) (σ u v r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * Real.pi)) *
    (φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' *
      (Real.sqrt (u ^ 2 + v ^ 2) / (u ^ 2 * v ^ 2))) *
    (r * Real.exp (-((u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 2)) * r ^ 2)))

private lemma quadrant_integral_eval {n' m' : ℕ} (σ : ℝ) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
      ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (φ (σ * r / a) * Φ (σ * r / a) ^ n' *
            φ (σ * r / b) * Φ (σ * r / b) ^ m') =
    ENNReal.ofReal (1 / (2 * Real.pi)) *
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (φ (σ * u) * Φ (σ * u) ^ n' *
          φ (σ * v) * Φ (σ * v) ^ m' / Real.sqrt (u ^ 2 + v ^ 2)) := by
  have hΦ_meas : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  -- Combine into a triple integral over (a, b, r) ∈ Ioi 0 × Ioi 0 × Ioi 0
  let F : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b r =>
    ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b)) *
      (φ (σ * r / a) * Φ (σ * r / a) ^ n' * φ (σ * r / b) * Φ (σ * r / b) ^ m'))
  have hF_meas3 : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) := by
    dsimp [F]
    refine Measurable.ennreal_ofReal ?_
    have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ => φ p.1.1 * φ p.1.2 *
        (Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) / (p.1.1 * p.1.2))) := by fun_prop
    have h2 : Measurable (fun p : (ℝ × ℝ) × ℝ => φ (σ * p.2 / p.1.1)) :=
      hφ_meas.comp (by fun_prop)
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ => Φ (σ * p.2 / p.1.1) ^ n') :=
      (hΦ_meas.comp (by fun_prop)).pow_const n'
    have h4 : Measurable (fun p : (ℝ × ℝ) × ℝ => φ (σ * p.2 / p.1.2)) :=
      hφ_meas.comp (by fun_prop)
    have h5 : Measurable (fun p : (ℝ × ℝ) × ℝ => Φ (σ * p.2 / p.1.2) ^ m') :=
      (hΦ_meas.comp (by fun_prop)).pow_const m'
    exact h1.mul (((h2.mul h3).mul h4).mul h5)
  have hlhs_eq : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
      ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (φ (σ * r / a) * Φ (σ * r / a) ^ n' *
            φ (σ * r / b) * Φ (σ * r / b) ^ m') =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), F a b r := by
    have h1 : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (φ (σ * r / a) * Φ (σ * r / a) ^ n' *
              φ (σ * r / b) * Φ (σ * r / b) ^ m') =
        ∫⁻ r in Ioi (0 : ℝ), F a b r := by
      intro a ha b hb
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [← ENNReal.ofReal_mul]
      exact mul_nonneg (mul_nonneg (φ_nonneg a) (φ_nonneg b))
        (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg ha.out.le hb.out.le))
    have h2 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (φ (σ * r / a) * Φ (σ * r / a) ^ n' *
              φ (σ * r / b) * Φ (σ * r / b) ^ m') =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), F a b r :=
      setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
        setLIntegral_congr_fun measurableSet_Ioi fun b hb => h1 a ha b hb
    rw [h2]
    -- Swap r to the outside using lintegral_lintegral_swap twice
    have hswap1 : ∀ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), F a b r =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), F a b r := fun a =>
      lintegral_lintegral_swap
        (hF_meas3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    simp_rw [hswap1]
    have hmeas_ar : Measurable (Function.uncurry fun a r : ℝ => ∫⁻ b in Ioi (0 : ℝ), F a b r) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.2 q.1.2) :=
        hF_meas3.comp ((measurable_fst.comp measurable_fst |>.prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
      exact hm.lintegral_prod_right'
    exact lintegral_lintegral_swap hmeas_ar.aemeasurable
  rw [hlhs_eq]
  -- For each fixed r > 0, substitute a = r / u and b = r / v
  have hinner_r : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), F a b r =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), quadG n' m' σ u v r := by
    intro r hr
    have hr0 : 0 < r := hr
    -- First substitute a = r / u on Ioi 0
    have hderiv_r : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => r / t) (-r / u ^ 2) (Ioi 0) u := by
      intro u hu
      have hu0 : u ≠ 0 := hu.out.ne'
      have h := (hasDerivAt_const u r).div (hasDerivAt_id u) hu0
      dsimp only [id] at h
      have heq : (0 * u - r * 1) / u ^ 2 = -r / u ^ 2 := by ring
      rw [heq] at h
      exact h.hasDerivWithinAt
    have hanti_r : AntitoneOn (fun t : ℝ => r / t) (Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      exact div_le_div_of_nonneg_left hr0.le hx.out hxy
    have himg_r : (fun t : ℝ => r / t) '' Ioi (0 : ℝ) = Ioi 0 := by
      ext y; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, huy⟩ => by rw [← huy]; positivity,
        fun hy => ⟨r / y, div_pos hr0 hy, div_div_cancel₀ hr0.ne'⟩⟩
    have hchg_a := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      measurableSet_Ioi hderiv_r hanti_r (fun a => ∫⁻ b in Ioi (0 : ℝ), F a b r)
    rw [himg_r] at hchg_a
    rw [hchg_a]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    -- Next substitute b = r / v on Ioi 0
    have hchg_b := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      measurableSet_Ioi hderiv_r hanti_r (fun b => F (r / u) b r)
    rw [himg_r] at hchg_b
    rw [hchg_b, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    simp only [F, quadG, neg_div, neg_neg]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    -- Pure algebraic identity for r, u, v > 0
    have hdiv_u : σ * r / (r / u) = σ * u := by field_simp
    have hdiv_v : σ * r / (r / v) = σ * v := by field_simp
    rw [hdiv_u, hdiv_v, φ_eq (r / u), φ_eq (r / v)]
    have hsqrt_ab : Real.sqrt ((r / u) ^ 2 + (r / v) ^ 2) =
        r * Real.sqrt (u ^ 2 + v ^ 2) / (u * v) := by
      have heq : (r / u) ^ 2 + (r / v) ^ 2 = (r / (u * v)) ^ 2 * (u ^ 2 + v ^ 2) := by
        field_simp; ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hpi_inv : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        1 / (2 * Real.pi) := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    have hexp_mul : Real.exp (-(r / u) ^ 2 / 2) * Real.exp (-(r / v) ^ 2 / 2) =
        Real.exp (-((u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 2)) * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hsqrt_ab]
    calc r / u ^ 2 * (r / v ^ 2 *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r / u) ^ 2 / 2) *
           ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r / v) ^ 2 / 2)) *
           (r * Real.sqrt (u ^ 2 + v ^ 2) / (u * v) / (r / u * (r / v))) *
           (φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m')))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' *
            (Real.sqrt (u ^ 2 + v ^ 2) / (u ^ 2 * v ^ 2))) *
          (r * (Real.exp (-(r / u) ^ 2 / 2) * Real.exp (-(r / v) ^ 2 / 2))) := by
          field_simp
      _ = 1 / (2 * Real.pi) *
          (φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' *
            (Real.sqrt (u ^ 2 + v ^ 2) / (u ^ 2 * v ^ 2))) *
          (r * Real.exp (-((u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 2)) * r ^ 2)) := by
          rw [hpi_inv, hexp_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_r]
  -- Swap r back inside (u, v) and evaluate the elementary r integral!
  have hG_meas3 : Measurable (fun p : (ℝ × ℝ) × ℝ => quadG n' m' σ p.1.1 p.1.2 p.2) := by
    unfold quadG
    refine Measurable.ennreal_ofReal ?_
    have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ => φ (σ * p.1.1)) := hφ_meas.comp (by fun_prop)
    have h2 : Measurable (fun p : (ℝ × ℝ) × ℝ => Φ (σ * p.1.1) ^ n') :=
      (hΦ_meas.comp (by fun_prop)).pow_const n'
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ => φ (σ * p.1.2)) := hφ_meas.comp (by fun_prop)
    have h4 : Measurable (fun p : (ℝ × ℝ) × ℝ => Φ (σ * p.1.2) ^ m') :=
      (hΦ_meas.comp (by fun_prop)).pow_const m'
    have h5 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) / (p.1.1 ^ 2 * p.1.2 ^ 2)) := by fun_prop
    have h6 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        p.2 * Real.exp (-((p.1.1 ^ 2 + p.1.2 ^ 2) / (2 * p.1.1 ^ 2 * p.1.2 ^ 2)) * p.2 ^ 2)) := by
      fun_prop
    exact (measurable_const.mul ((((h1.mul h2).mul h3).mul h4).mul h5)).mul h6
  have hswap_back1 : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        quadG n' m' σ u v r =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), quadG n' m' σ u v r := by
    have hperm : Measurable (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.2), q.1.1)) := by fun_prop
    have heq : (fun q : (ℝ × ℝ) × ℝ => quadG n' m' σ q.1.2 q.2 q.1.1) =
        (fun p : (ℝ × ℝ) × ℝ => quadG n' m' σ p.1.1 p.1.2 p.2) ∘
          (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.2), q.1.1)) := rfl
    have hm' : Measurable (fun q : (ℝ × ℝ) × ℝ => quadG n' m' σ q.1.2 q.2 q.1.1) := by
      rw [heq]; exact hG_meas3.comp hperm
    have hm : Measurable (fun ru : ℝ × ℝ => ∫⁻ v in Ioi (0 : ℝ), quadG n' m' σ ru.2 v ru.1) :=
      hm'.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  have hswap_back2 : ∀ u : ℝ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), quadG n' m' σ u v r =
      ∫⁻ v in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), quadG n' m' σ u v r := by
    intro u
    have hperm2 : Measurable (fun rv : ℝ × ℝ => ((u, rv.2), rv.1)) := by fun_prop
    have heq : (fun rv : ℝ × ℝ => quadG n' m' σ u rv.2 rv.1) =
        (fun p : (ℝ × ℝ) × ℝ => quadG n' m' σ p.1.1 p.1.2 p.2) ∘
          (fun rv : ℝ × ℝ => ((u, rv.2), rv.1)) := rfl
    have hm' : Measurable (fun rv : ℝ × ℝ => quadG n' m' σ u rv.2 rv.1) := by
      rw [heq]; exact hG_meas3.comp hperm2
    exact lintegral_lintegral_swap hm'.aemeasurable
  rw [hswap_back1]
  simp_rw [hswap_back2]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hc_pos : 0 < (u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 2) := by positivity
  have hpull : ∫⁻ r in Ioi (0 : ℝ), quadG n' m' σ u v r =
      ENNReal.ofReal ((1 / (2 * Real.pi)) *
        (φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' *
          (Real.sqrt (u ^ 2 + v ^ 2) / (u ^ 2 * v ^ 2)))) *
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r * Real.exp (-((u ^ 2 + v ^ 2) / (2 * u ^ 2 * v ^ 2)) * r ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    unfold quadG
    rw [ENNReal.ofReal_mul]
    have hnn : 0 ≤ φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' :=
      mul_nonneg (mul_nonneg (mul_nonneg (φ_nonneg _) (pow_nonneg (Φ_nonneg _) _)) (φ_nonneg _))
        (pow_nonneg (Φ_nonneg _) _)
    exact mul_nonneg (by positivity) (mul_nonneg hnn (by positivity))
  rw [hpull, lintegral_t_mul_exp_neg_sq hc_pos, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul]
  · congr 1
    have hsq : Real.sqrt (u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
    rw [hsq]
  · positivity
  · have hnn : 0 ≤ φ (σ * u) * Φ (σ * u) ^ n' * φ (σ * v) * Φ (σ * v) ^ m' :=
      mul_nonneg (mul_nonneg (mul_nonneg (φ_nonneg _) (pow_nonneg (Φ_nonneg _) _)) (φ_nonneg _))
        (pow_nonneg (Φ_nonneg _) _)
    exact mul_nonneg (by positivity) (mul_nonneg hnn (by positivity))

private noncomputable def splitTerm (n m : ℕ) (σ a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
      (φ (σ * r / a) * Φ (σ * r / a) ^ (n - 1) *
        φ (σ * r / b) * Φ (σ * r / b) ^ (m - 1))

private lemma measurable_splitTerm (n m : ℕ) (σ : ℝ) :
    Measurable (fun ab : ℝ × ℝ => splitTerm n m σ ab.1 ab.2) := by
  have hΦ_meas : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  unfold splitTerm
  refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (φ (σ * q.2 / q.1.1) * Φ (σ * q.2 / q.1.1) ^ (n - 1) *
        φ (σ * q.2 / q.1.2) * Φ (σ * q.2 / q.1.2) ^ (m - 1))) := by
    refine Measurable.ennreal_ofReal ?_
    have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => φ (σ * q.2 / q.1.1)) :=
      hφ_meas.comp (by fun_prop)
    have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ => Φ (σ * q.2 / q.1.1) ^ (n - 1)) :=
      (hΦ_meas.comp (by fun_prop)).pow_const (n - 1)
    have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ => φ (σ * q.2 / q.1.2)) :=
      hφ_meas.comp (by fun_prop)
    have h4 : Measurable (fun q : (ℝ × ℝ) × ℝ => Φ (σ * q.2 / q.1.2) ^ (m - 1)) :=
      (hΦ_meas.comp (by fun_prop)).pow_const (m - 1)
    exact ((h1.mul h2).mul h3).mul h4
  exact hm.lintegral_prod_right'

private lemma reduce_to_main_integral {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (2 * n * m : ENNReal) *
      ∫⁻ st : ℝ × ℝ,
        (if st.1 ≠ 0 ∧ st.2 ≠ 0 then Jval (n - 1) (m - 1) |st.1| |st.2| else 0)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
    ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) *
      ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) := by
  have hΦ_meas : Measurable Φ :=
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_Φ x).continuousAt).measurable
  have hφ_meas : Measurable φ := by unfold φ gaussianPDFReal; fun_prop
  -- Step 1: Substitute eval_Jval into the st integral
  have hst_congr : ∀ st : ℝ × ℝ,
      (if st.1 ≠ 0 ∧ st.2 ≠ 0 then Jval (n - 1) (m - 1) |st.1| |st.2| else 0) =
      (if st.1 ≠ 0 ∧ st.2 ≠ 0 then
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
          Real.sqrt (|st.1| ^ 2 + |st.2| ^ 2) / (|st.1| * |st.2|)) *
          ∫⁻ p : ℝ, ENNReal.ofReal
            (φ (p / |st.1|) * Φ (p / |st.1|) ^ (n - 1) *
              φ (p / |st.2|) * Φ (p / |st.2|) ^ (m - 1))
      else 0) := by
    intro st
    split_ifs with h
    · exact eval_Jval (abs_pos.2 h.1) (abs_pos.2 h.2)
    · rfl
  simp_rw [hst_congr]
  -- Expand product of gaussianReal 0 1 as Lebesgue density φ(s) φ(t)
  have hm_st : Measurable (fun st : ℝ × ℝ =>
      if st.1 ≠ 0 ∧ st.2 ≠ 0 then
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
          Real.sqrt (|st.1| ^ 2 + |st.2| ^ 2) / (|st.1| * |st.2|)) *
          ∫⁻ p : ℝ, ENNReal.ofReal
            (φ (p / |st.1|) * Φ (p / |st.1|) ^ (n - 1) *
              φ (p / |st.2|) * Φ (p / |st.2|) ^ (m - 1))
      else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl
    · refine (Measurable.ennreal_ofReal (by fun_prop)).mul ?_
      have hm_stp : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (φ (q.2 / |q.1.1|) * Φ (q.2 / |q.1.1|) ^ (n - 1) *
            φ (q.2 / |q.1.2|) * Φ (q.2 / |q.1.2|) ^ (m - 1))) := by
        refine Measurable.ennreal_ofReal ?_
        have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => φ (q.2 / |q.1.1|)) :=
          hφ_meas.comp (by fun_prop)
        have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ => Φ (q.2 / |q.1.1|) ^ (n - 1)) :=
          (hΦ_meas.comp (by fun_prop)).pow_const (n - 1)
        have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ => φ (q.2 / |q.1.2|)) :=
          hφ_meas.comp (by fun_prop)
        have h4 : Measurable (fun q : (ℝ × ℝ) × ℝ => Φ (q.2 / |q.1.2|) ^ (m - 1)) :=
          (hΦ_meas.comp (by fun_prop)).pow_const (m - 1)
        exact ((h1.mul h2).mul h3).mul h4
      exact hm_stp.lintegral_prod_right'
  rw [lintegral_prod _ hm_st.aemeasurable]
  have hdens : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (φ x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  rw [hdens, lintegral_withDensity_eq_lintegral_mul _ (hφ_meas.ennreal_ofReal)
    hm_st.lintegral_prod_right']
  simp only [Pi.mul_apply]
  have hdens_t : ∀ s : ℝ,
      ∫⁻ t : ℝ,
        (if s ≠ 0 ∧ t ≠ 0 then
          ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
            Real.sqrt (|s| ^ 2 + |t| ^ 2) / (|s| * |t|)) *
            ∫⁻ p : ℝ, ENNReal.ofReal
              (φ (p / |s|) * Φ (p / |s|) ^ (n - 1) *
                φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
        else 0) ∂(volume.withDensity fun x => ENNReal.ofReal (φ x)) =
      ∫⁻ t : ℝ, ENNReal.ofReal (φ t) *
        (if s ≠ 0 ∧ t ≠ 0 then
          ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
            Real.sqrt (|s| ^ 2 + |t| ^ 2) / (|s| * |t|)) *
            ∫⁻ p : ℝ, ENNReal.ofReal
              (φ (p / |s|) * Φ (p / |s|) ^ (n - 1) *
                φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
        else 0) := fun s => by
    have hm_t : Measurable (fun t : ℝ =>
        if s ≠ 0 ∧ t ≠ 0 then
          ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
            Real.sqrt (|s| ^ 2 + |t| ^ 2) / (|s| * |t|)) *
            ∫⁻ p : ℝ, ENNReal.ofReal
              (φ (p / |s|) * Φ (p / |s|) ^ (n - 1) *
                φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
        else 0) := hm_st.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hφ_meas.ennreal_ofReal hm_t]
    simp only [Pi.mul_apply]
  simp_rw [hdens_t]
  -- Use even symmetry in s and t
  have heven_s : ∀ s : ℝ,
      ENNReal.ofReal (φ (-s)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (φ t) *
          (if -s ≠ 0 ∧ t ≠ 0 then
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
              Real.sqrt (|-s| ^ 2 + |t| ^ 2) / (|-s| * |t|)) *
              ∫⁻ p : ℝ, ENNReal.ofReal
                (φ (p / |-s|) * Φ (p / |-s|) ^ (n - 1) *
                  φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
          else 0) =
      ENNReal.ofReal (φ s) *
        ∫⁻ t : ℝ, ENNReal.ofReal (φ t) *
          (if s ≠ 0 ∧ t ≠ 0 then
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
              Real.sqrt (|s| ^ 2 + |t| ^ 2) / (|s| * |t|)) *
              ∫⁻ p : ℝ, ENNReal.ofReal
                (φ (p / |s|) * Φ (p / |s|) ^ (n - 1) *
                  φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
          else 0) := fun s => by simp [φ_neg, abs_neg]
  rw [lintegral_even_eq_two_mul_Ioi heven_s]
  have heven_t : ∀ a ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (φ a) *
        ∫⁻ t : ℝ, ENNReal.ofReal (φ t) *
          (if a ≠ 0 ∧ t ≠ 0 then
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
              Real.sqrt (|a| ^ 2 + |t| ^ 2) / (|a| * |t|)) *
              ∫⁻ p : ℝ, ENNReal.ofReal
                (φ (p / |a|) * Φ (p / |a|) ^ (n - 1) *
                  φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
          else 0) =
      2 * ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
        ∫⁻ b in Ioi (0 : ℝ),
          ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
            ∫⁻ p : ℝ, ENNReal.ofReal
              (φ (p / a) * Φ (p / a) ^ (n - 1) * φ (p / b) * Φ (p / b) ^ (m - 1)) := by
    intro a ha
    have ha0 : 0 < a := ha
    have heven_t' : ∀ t : ℝ,
        ENNReal.ofReal (φ (-t)) *
          (if a ≠ 0 ∧ -t ≠ 0 then
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
              Real.sqrt (|a| ^ 2 + |-t| ^ 2) / (|a| * |-t|)) *
              ∫⁻ p : ℝ, ENNReal.ofReal
                (φ (p / |a|) * Φ (p / |a|) ^ (n - 1) *
                  φ (p / |-t|) * Φ (p / |-t|) ^ (m - 1))
          else 0) =
        ENNReal.ofReal (φ t) *
          (if a ≠ 0 ∧ t ≠ 0 then
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
              Real.sqrt (|a| ^ 2 + |t| ^ 2) / (|a| * |t|)) *
              ∫⁻ p : ℝ, ENNReal.ofReal
                (φ (p / |a|) * Φ (p / |a|) ^ (n - 1) *
                  φ (p / |t|) * Φ (p / |t|) ^ (m - 1))
          else 0) := fun t => by simp [φ_neg, abs_neg]
    rw [lintegral_even_eq_two_mul_Ioi heven_t']
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (φ a)) 2, mul_assoc]
    rw [mul_assoc 2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
    have hb0 : 0 < b := hb
    rw [if_pos ⟨ha0.ne', hb0.ne'⟩, abs_of_pos ha0, abs_of_pos hb0]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (φ_nonneg a),
        ← ENNReal.ofReal_mul (mul_nonneg (φ_nonneg a) (φ_nonneg b)),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi heven_t]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
  -- Split the inner p integral into p > 0 and p < 0
  have hp_split : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
        ∫⁻ p : ℝ, ENNReal.ofReal
          (φ (p / a) * Φ (p / a) ^ (n - 1) * φ (p / b) * Φ (p / b) ^ (m - 1)) =
      splitTerm n m 1 a b + splitTerm n m (-1) a b := by
    intro a _ b _
    unfold splitTerm
    rw [lintegral_univ_eq_Ioi_add_Iio, lintegral_Iio_eq_Ioi_neg, mul_add]
    simp only [one_mul, neg_one_mul]
  have hsplit_all :
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal (φ a * φ b * (Real.sqrt (a ^ 2 + b ^ 2) / (a * b))) *
          ∫⁻ p : ℝ, ENNReal.ofReal
            (φ (p / a) * Φ (p / a) ^ (n - 1) * φ (p / b) * Φ (p / b) ^ (m - 1)) =
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), splitTerm n m 1 a b) +
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), splitTerm n m (-1) a b) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
          setLIntegral_congr_fun measurableSet_Ioi fun b hb => hp_split a ha b hb]
    have hadd_b : ∀ a : ℝ,
        ∫⁻ b in Ioi (0 : ℝ), (splitTerm n m 1 a b + splitTerm n m (-1) a b) =
        (∫⁻ b in Ioi (0 : ℝ), splitTerm n m 1 a b) +
        (∫⁻ b in Ioi (0 : ℝ), splitTerm n m (-1) a b) := fun a => by
      have h1 : (fun b : ℝ => splitTerm n m 1 a b) =
          (fun ab : ℝ × ℝ => splitTerm n m 1 ab.1 ab.2) ∘ (fun b => (a, b)) := rfl
      have hm_b : Measurable (fun b : ℝ => splitTerm n m 1 a b) := by
        rw [h1]; exact (measurable_splitTerm n m 1).comp (measurable_const.prodMk measurable_id')
      exact lintegral_add_left hm_b _
    simp_rw [hadd_b]
    exact lintegral_add_left (measurable_splitTerm n m 1).lintegral_prod_right' _
  rw [hsplit_all]
  simp only [splitTerm]
  rw [quadrant_integral_eval 1, quadrant_integral_eval (-1)]
  rw [← mul_add]
  -- Recombine positive and negative quadrants into ∫⁻ p : ℝ × ℝ, if 0 < p.1 * p.2 then ... else 0
  have hrecomb :
      (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (φ (1 * u) * Φ (1 * u) ^ (n - 1) *
          φ (1 * v) * Φ (1 * v) ^ (m - 1) / Real.sqrt (u ^ 2 + v ^ 2))) +
      (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (φ ((-1) * u) * Φ ((-1) * u) ^ (n - 1) *
          φ ((-1) * v) * Φ ((-1) * v) ^ (m - 1) / Real.sqrt (u ^ 2 + v ^ 2))) =
      ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (φ p.1 * Φ p.1 ^ (n - 1) *
          φ p.2 * Φ p.2 ^ (m - 1) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) := by
    have hm_xy : Measurable (fun p : ℝ × ℝ =>
        if 0 < p.1 * p.2 then
          ENNReal.ofReal (φ p.1 * Φ p.1 ^ (n - 1) *
            φ p.2 * Φ p.2 ^ (m - 1) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
        else 0) := by
      refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
      refine Measurable.ennreal_ofReal ?_
      have h1 : Measurable (fun p : ℝ × ℝ => φ p.1) := hφ_meas.comp measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ => Φ p.1 ^ (n - 1)) :=
        (hΦ_meas.comp measurable_fst).pow_const (n - 1)
      have h3 : Measurable (fun p : ℝ × ℝ => φ p.2) := hφ_meas.comp measurable_snd
      have h4 : Measurable (fun p : ℝ × ℝ => Φ p.2 ^ (m - 1)) :=
        (hΦ_meas.comp measurable_snd).pow_const (m - 1)
      exact (((h1.mul h2).mul h3).mul h4).div (by fun_prop)
    rw [Measure.volume_eq_prod, lintegral_prod _ hm_xy.aemeasurable]
    rw [lintegral_univ_eq_Ioi_add_Iio]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [lintegral_univ_eq_Ioi_add_Iio]
      have hzero : ∫⁻ v in Iio (0 : ℝ), (if 0 < u * v then
          ENNReal.ofReal (φ u * Φ u ^ (n - 1) *
            φ v * Φ v ^ (m - 1) / Real.sqrt (u ^ 2 + v ^ 2))
        else 0) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Iio fun v hv =>
          if_neg (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.out.le hv.out.le))]
        simp
      rw [hzero, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [if_pos (mul_pos hu.out hv.out), one_mul, one_mul]
    · rw [lintegral_Iio_eq_Ioi_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [lintegral_univ_eq_Ioi_add_Iio]
      have hzero : ∫⁻ v in Ioi (0 : ℝ), (if 0 < (-u) * v then
          ENNReal.ofReal (φ (-u) * Φ (-u) ^ (n - 1) *
            φ v * Φ v ^ (m - 1) / Real.sqrt ((-u) ^ 2 + v ^ 2))
        else 0) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv =>
          if_neg (not_lt_of_ge (by nlinarith [hu.out, hv.out]))]
        simp
      rw [hzero, zero_add, lintegral_Iio_eq_Ioi_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [if_pos (by nlinarith [hu.out, hv.out])]
      simp
  rw [hrecomb]
  -- Move (n : ENNReal) * (m : ENNReal) inside the integral to form fMax n and fMax m, and simplify constants
  have hnm : (n : ENNReal) * (m : ENNReal) *
      ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (φ p.1 * Φ p.1 ^ (n - 1) *
          φ p.2 * Φ p.2 ^ (m - 1) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) =
      ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
        ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      else 0) := by
    have hnm_ofReal : (n : ENNReal) * (m : ENNReal) = ENNReal.ofReal ((n : ℝ) * (m : ℝ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hnm_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold fMax
      ring
    · simp
  have hconst : (2 : ENNReal) * 2 * 2 * ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
      ENNReal.ofReal (1 / (2 * Real.pi)) = ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) := by
    have h8 : (2 : ENNReal) * 2 * 2 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) _
    have hsq2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    rw [hsq, hsq2]
    have h1 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    field_simp
    linarith [h1]
  calc (2 * (n : ENNReal) * (m : ENNReal)) *
        (2 * (2 * ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
          (ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
              ENNReal.ofReal (φ p.1 * Φ p.1 ^ (n - 1) *
                φ p.2 * Φ p.2 ^ (m - 1) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
            else 0))))
      = ((2 : ENNReal) * 2 * 2 * ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
          ENNReal.ofReal (1 / (2 * Real.pi))) *
        ((n : ENNReal) * (m : ENNReal) *
          ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
            ENNReal.ofReal (φ p.1 * Φ p.1 ^ (n - 1) *
              φ p.2 * Φ p.2 ^ (m - 1) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
          else 0)) := by ring
    _ = ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) *
        ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
          ENNReal.ofReal (fMax n p.1 * fMax m p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
        else 0) := by rw [hconst, hnm]

end OMA_mo_375939

theorem OMA.solution : type_of% @OMA.S_mo_375939.main := by
  intro n m hn hm
  calc ∫⁻ ω, ((OMA.S_mo_375939.newEdges ω : ℕ) : ENNReal) ∂(OMA.S_mo_375939.law n m)
      ≤ (2 * n * m : ENNReal) *
          ∫⁻ st : ℝ × ℝ,
            (if st.1 ≠ 0 ∧ st.2 ≠ 0 then
              OMA_mo_375939.Jval (n - 1) (m - 1) |st.1| |st.2|
            else 0)
          ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) :=
        OMA_mo_375939.expectation_le_conditioned hn hm
    _ = ENNReal.ofReal (4 * Real.sqrt (2 / Real.pi)) *
          ∫⁻ p : ℝ × ℝ, (if 0 < p.1 * p.2 then
            ENNReal.ofReal (OMA_mo_375939.fMax n p.1 * OMA_mo_375939.fMax m p.2 /
              Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
          else 0) :=
        OMA_mo_375939.reduce_to_main_integral hn hm
    _ < 10 := OMA_mo_375939.bound_main_integral hn hm
