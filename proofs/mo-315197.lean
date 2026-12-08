import OMAStatements.S_mo_315197

open Filter MeasureTheory Set
open scoped Topology

namespace OMAMo315197

open OMA.S_mo_315197

private lemma cosh_ge_one (u : ℝ) : 1 ≤ Real.cosh u := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hp : 0 < Real.exp u := Real.exp_pos u
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp u ≤ Real.exp u * Real.exp u + 1 := by nlinarith
  have := (div_le_div_iff_of_pos_right hp).mpr hmul
  field_simp at this ⊢
  nlinarith

private lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hderiv : ∀ x, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh x - 1) x := fun x =>
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hmono : Monotone (fun x => Real.sinh x - x) :=
    monotone_of_deriv_nonneg (fun x => (hderiv x).differentiableAt) fun x => by
      rw [(hderiv x).deriv]
      linarith [cosh_ge_one x]
  have h0 := hmono hu
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

private lemma cosh_ge_quad (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ Real.cosh x by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (neg_nonneg.mpr hu)
      rwa [Real.cosh_neg, neg_sq] at this
  intro x hx
  have hderiv : ∀ t, HasDerivAt (fun t => Real.cosh t - 1 - t ^ 2 / 2) (Real.sinh t - t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub
      ((hasDerivAt_pow 2 t).div_const 2)
    exact h1.congr_deriv (by norm_num)
  have hmono : MonotoneOn (fun t => Real.cosh t - 1 - t ^ 2 / 2) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici, mem_Ioi] at ht
        rw [(hderiv t).deriv]
        linarith [sinh_ge_self (le_of_lt ht)])
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

private lemma cosh_ge_self (u : ℝ) : u ≤ Real.cosh u := by
  nlinarith [cosh_ge_quad u, sq_nonneg (u - 1)]

private lemma cosh_le_cosh_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u ≤ Real.cosh 1 := by
  have hderiv : ∀ t, HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh
  have hmono : MonotoneOn Real.cosh (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      Real.continuous_cosh.continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici, mem_Ioi] at ht
        rw [(hderiv t).deriv]
        linarith [sinh_ge_self (le_of_lt ht)])
  exact hmono hu0 (by norm_num) hu1

private lemma sinh_le_mul_cosh_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sinh u ≤ Real.cosh 1 * u := by
  have hderiv : ∀ t, HasDerivAt (fun t => Real.cosh 1 * t - Real.sinh t)
      (Real.cosh 1 - Real.cosh t) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul (Real.cosh 1)).sub (Real.hasDerivAt_sinh t)
    exact h1.congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => Real.cosh 1 * t - Real.sinh t) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [cosh_le_cosh_one (le_of_lt ht.1) (le_of_lt ht.2)])
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [mul_zero, Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 ≤ Real.cosh 1 / 2 * u ^ 2 := by
  have hderiv : ∀ t, HasDerivAt (fun t => Real.cosh 1 / 2 * t ^ 2 - (Real.cosh t - 1))
      (Real.cosh 1 * t - Real.sinh t) t := by
    intro t
    have h1 := ((hasDerivAt_pow 2 t).const_mul (Real.cosh 1 / 2)).sub
      ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1))
    exact h1.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun t => Real.cosh 1 / 2 * t ^ 2 - (Real.cosh t - 1)) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [sinh_le_mul_cosh_one (le_of_lt ht.1) (le_of_lt ht.2)])
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.cosh_zero,
    sub_self] at h0
  linarith

private lemma sinh_sub_self_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sinh u - u ≤ Real.cosh 1 / 6 * u ^ 3 := by
  have hderiv : ∀ t, HasDerivAt (fun t => Real.cosh 1 / 6 * t ^ 3 - (Real.sinh t - t))
      (Real.cosh 1 / 2 * t ^ 2 - (Real.cosh t - 1)) t := by
    intro t
    have h1 := ((hasDerivAt_pow 3 t).const_mul (Real.cosh 1 / 6)).sub
      ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    exact h1.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun t => Real.cosh 1 / 6 * t ^ 3 - (Real.sinh t - t)) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [cosh_sub_one_le (le_of_lt ht.1) (le_of_lt ht.2)])
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.sinh_zero,
    sub_self] at h0
  linarith

private lemma cosh_sub_quad_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 - u ^ 2 / 2 ≤ Real.cosh 1 / 24 * u ^ 4 := by
  have hderiv : ∀ t, HasDerivAt (fun t => Real.cosh 1 / 24 * t ^ 4 - (Real.cosh t - 1 - t ^ 2 / 2))
      (Real.cosh 1 / 6 * t ^ 3 - (Real.sinh t - t)) t := by
    intro t
    have h1 := ((hasDerivAt_pow 4 t).const_mul (Real.cosh 1 / 24)).sub
      (((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub
        ((hasDerivAt_pow 2 t).div_const 2))
    exact h1.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun t => Real.cosh 1 / 24 * t ^ 4 - (Real.cosh t - 1 - t ^ 2 / 2))
      (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [sinh_sub_self_le (le_of_lt ht.1) (le_of_lt ht.2)])
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.cosh_zero,
    sub_self, zero_div] at h0
  linarith

private lemma abs_sinh_sub_self_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.sinh w - w| ≤ Real.cosh 1 / 6 * |w| ^ 3 := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [sinh_ge_self h])]
    exact sinh_sub_self_le h (by rwa [abs_of_nonneg h] at hw)
  · have hn : 0 ≤ -w := neg_nonneg.mpr h
    have hn1 : -w ≤ 1 := by rwa [abs_of_nonpos h] at hw
    have h1 := sinh_sub_self_le hn hn1
    have h2 := sinh_ge_self hn
    rw [Real.sinh_neg] at h1 h2
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith

private lemma abs_cosh_sub_quad_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.cosh w - 1 - w ^ 2 / 2| ≤ Real.cosh 1 / 24 * w ^ 4 := by
  rw [abs_of_nonneg (by linarith [cosh_ge_quad w])]
  rcases le_total 0 w with h | h
  · exact cosh_sub_quad_le h (by rwa [abs_of_nonneg h] at hw)
  · have hn : 0 ≤ -w := neg_nonneg.mpr h
    have hn1 : -w ≤ 1 := by rwa [abs_of_nonpos h] at hw
    have h1 := cosh_sub_quad_le hn hn1
    have h4 : (-w) ^ 4 = w ^ 4 := by ring
    rwa [Real.cosh_neg, neg_sq, h4] at h1

private lemma exp_neg_half_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div (by norm_num) hp).mpr hlt

private lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma exp_neg_add_sub_ge_sq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    z ^ 2 / 4 ≤ Real.exp (-z) - 1 + z := by
  have hderiv1 : ∀ t, HasDerivAt (fun t => 1 - Real.exp (-t) - t / 2)
      (Real.exp (-t) - 1 / 2) t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := ((hasDerivAt_const t 1).sub he).sub ((hasDerivAt_id t).div_const 2)
    exact h1.congr_deriv (by ring)
  have hmono1 : MonotoneOn (fun t => 1 - Real.exp (-t) - t / 2) (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (continuous_iff_continuousAt.mpr fun t => (hderiv1 t).continuousAt).continuousOn
      (fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv1 t).deriv]
        have hle : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        linarith [exp_neg_half_ge])
  have hderiv2 : ∀ t, HasDerivAt (fun t => Real.exp (-t) - 1 + t - t ^ 2 / 4)
      (1 - Real.exp (-t) - t / 2) t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := (((he.sub (hasDerivAt_const t 1)).add (hasDerivAt_id t)).sub
      ((hasDerivAt_pow 2 t).div_const 4))
    exact h1.congr_deriv (by norm_num; ring)
  have hmono2 : MonotoneOn (fun t => Real.exp (-t) - 1 + t - t ^ 2 / 4) (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (continuous_iff_continuousAt.mpr fun t => (hderiv2 t).continuousAt).continuousOn
      (fun t _ => (hderiv2 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv2 t).deriv]
        have h0 := hmono1 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
        simp at h0
        linarith)
  have h0 := hmono2 ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
  simp at h0
  linarith

private lemma exp_neg_add_sub_ge_lin {z : ℝ} (hz : 1 / 2 ≤ z) :
    z / 8 ≤ Real.exp (-z) - 1 + z := by
  have hderiv : ∀ t, HasDerivAt (fun t => Real.exp (-t) - 1 + t - t / 8)
      (7 / 8 - Real.exp (-t)) t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := ((he.sub (hasDerivAt_const t 1)).add (hasDerivAt_id t)).sub
      ((hasDerivAt_id t).div_const 8)
    exact h1.congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => Real.exp (-t) - 1 + t - t / 8) (Ici (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2))
      (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici, mem_Ioi] at ht
        rw [(hderiv t).deriv]
        have hle : Real.exp (-t) ≤ Real.exp (-(1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [exp_neg_half_le])
  have hbase : (0 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) - 1 + 1 / 2 - (1 / 2) / 8 := by
    have hsq := exp_neg_add_sub_ge_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  linarith

private lemma radius_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < radius a y :=
  Real.sqrt_pos.mpr (by positivity)

private lemma le_radius (a y : ℝ) : y ≤ radius a y := by
  rw [radius]
  exact le_trans (le_abs_self y) (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith))

private lemma radius_le_add {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) : radius a y ≤ y + a := by
  rw [radius]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma mul_sinh_saddle {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a * Real.sinh (saddle a y) = y := by
  rw [saddle, Real.sinh_arsinh, mul_div_cancel₀ _ ha.ne']

private lemma mul_cosh_saddle {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a * Real.cosh (saddle a y) = radius a y := by
  have h1 : 0 ≤ a * Real.cosh (saddle a y) := mul_nonneg ha.le (Real.cosh_pos _).le
  have h2 : 0 ≤ radius a y := Real.sqrt_nonneg _
  have hsq : (a * Real.cosh (saddle a y)) ^ 2 = (radius a y) ^ 2 := by
    rw [radius, Real.sq_sqrt (by positivity)]
    have hcs : Real.cosh (saddle a y) ^ 2 = 1 + Real.sinh (saddle a y) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (saddle a y)]
    calc (a * Real.cosh (saddle a y)) ^ 2
        = a ^ 2 * (1 + Real.sinh (saddle a y) ^ 2) := by rw [mul_pow, hcs]
      _ = a ^ 2 + (a * Real.sinh (saddle a y)) ^ 2 := by ring
      _ = a ^ 2 + y ^ 2 := by rw [mul_sinh_saddle ha y]
  nlinarith [sq_nonneg (a * Real.cosh (saddle a y) - radius a y)]

private lemma saddle_nonneg {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) : 0 ≤ saddle a y := by
  have h : 0 ≤ Real.sinh (saddle a y) := by
    rw [saddle, Real.sinh_arsinh]
    exact div_nonneg hy ha.le
  rw [Real.sinh_eq] at h
  have h1 : Real.exp (-(saddle a y)) ≤ Real.exp (saddle a y) := by linarith
  linarith [Real.exp_le_exp.mp h1]

private lemma log_lt_saddle {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Real.log (2 * y / a) < saddle a y := by
  have hsinh : Real.sinh (saddle a y) = y / a := by
    rw [saddle, Real.sinh_arsinh]
  rw [Real.sinh_eq] at hsinh
  have hlt : 2 * y / a < Real.exp (saddle a y) := by
    have hp := Real.exp_pos (-(saddle a y))
    have h2 : 2 * (y / a) = 2 * y / a := by ring
    linarith
  have hlog := Real.log_lt_log (by positivity) hlt
  rwa [Real.log_exp] at hlog

private lemma tendsto_mul_atTop {f g : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun y => f y * g y) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf hg ⊢
  intro b
  obtain ⟨M1, hM1⟩ := hf (max 1 b)
  obtain ⟨M2, hM2⟩ := hg 1
  refine ⟨max M1 M2, fun y hy => ?_⟩
  have h1 : max 1 b ≤ f y := hM1 y (le_trans (le_max_left _ _) hy)
  have h2 : 1 ≤ g y := hM2 y (le_trans (le_max_right _ _) hy)
  nlinarith [le_max_left (1 : ℝ) b, le_max_right (1 : ℝ) b]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun y hy => ?_⟩
  have h0 : 0 ≤ max 0 b := le_max_left 0 b
  calc b ≤ max 0 b := le_max_right 0 b
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy

private lemma tendsto_radius_atTop (a : ℝ) : Tendsto (radius a) atTop atTop :=
  tendsto_atTop_mono (le_radius a) tendsto_id

private lemma tendsto_saddle_atTop {a : ℝ} (ha : 0 < a) : Tendsto (saddle a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (a * Real.exp b), fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : a * Real.exp b ≤ y := le_trans (le_max_right _ _) hy
  have hlt : Real.exp b < 2 * y / a := by
    rw [lt_div_iff₀ ha]
    linarith [Real.exp_pos b]
  have hlog := Real.log_lt_log (Real.exp_pos b) hlt
  rw [Real.log_exp] at hlog
  exact le_of_lt (lt_trans hlog (log_lt_saddle ha (by linarith)))

private lemma integrable_bound : Integrable (fun v : ℝ => Real.exp (1 - |v| / 8)) := by
  have hpos : IntegrableOn (fun v : ℝ => Real.exp (1 - |v| / 8)) (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp 1 * Real.exp (-(1 / 8) * v)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0).const_mul (Real.exp 1)
    exact h1.congr_fun (fun v hv => by
      simp only [mem_Ioi] at hv
      dsimp only
      rw [← Real.exp_add, abs_of_pos hv]
      ring_nf) measurableSet_Ioi
  have hneg : IntegrableOn (fun v : ℝ => Real.exp (1 - |v| / 8)) (Iic 0) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp 1 * Real.exp ((1 / 8) * v)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 8) 0).const_mul (Real.exp 1)
    exact h1.congr_fun (fun v hv => by
      simp only [mem_Iic] at hv
      dsimp only
      rw [← Real.exp_add, abs_of_nonpos hv]
      ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hneg.union hpos

private lemma exponent_le_bound {a y v : ℝ} (hy : 1 ≤ y) :
    -radius a y * (Real.cosh (v / Real.sqrt (radius a y)) - 1) -
      y * (Real.sinh (v / Real.sqrt (radius a y)) - v / Real.sqrt (radius a y))
      ≤ 1 - |v| / 8 := by
  set r := radius a y
  have hr1 : 1 ≤ r := le_trans hy (le_radius a y)
  have hrpos : 0 < r := by linarith
  have hsqr1 : 1 ≤ Real.sqrt r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hr1
  have hsqrpos : 0 < Real.sqrt r := by linarith
  have hyr : y ≤ r := le_radius a y
  set w := v / Real.sqrt r
  have hwsq : r * w ^ 2 = v ^ 2 := by
    dsimp only [w]
    rw [div_pow, Real.sq_sqrt hrpos.le, mul_div_cancel₀ _ hrpos.ne']
  rcases le_total 0 v with hv | hv
  · have hw0 : 0 ≤ w := div_nonneg hv hsqrpos.le
    have hsinh : 0 ≤ Real.sinh w - w := by linarith [sinh_ge_self hw0]
    have hcosh : w ^ 2 / 2 ≤ Real.cosh w - 1 := by linarith [cosh_ge_quad w]
    have h1 : -r * (Real.cosh w - 1) ≤ -(v ^ 2 / 2) := by nlinarith
    have h2 : -y * (Real.sinh w - w) ≤ 0 := by nlinarith
    rw [abs_of_nonneg hv]
    nlinarith [sq_nonneg (v - 1 / 8)]
  · set z := -w
    have hz0 : 0 ≤ z := div_nonneg (neg_nonneg.mpr hv) hsqrpos.le |>.trans_eq (by dsimp [z, w]; ring)
    have hsinh : 0 ≤ Real.sinh z - z := by linarith [sinh_ge_self hz0]
    have hstep1 : -r * (Real.cosh w - 1) - y * (Real.sinh w - w) ≤
        -r * (Real.exp (-z) - 1 + z) := by
      have hwz : w = -z := by dsimp [z]; ring
      rw [hwz, Real.cosh_neg, Real.sinh_neg]
      have hexp : Real.cosh z - Real.sinh z = Real.exp (-z) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      nlinarith
    rw [abs_of_nonpos hv]
    rcases le_total z (1 / 2) with hz1 | hz1
    · have hsq := exp_neg_add_sub_ge_sq hz0 hz1
      have hzsq : r * z ^ 2 = v ^ 2 := by
        have : z ^ 2 = w ^ 2 := by dsimp [z]; ring
        rw [this, hwsq]
      nlinarith [sq_nonneg (v + 1 / 4)]
    · have hlin := exp_neg_add_sub_ge_lin hz1
      have hrz : r * z = Real.sqrt r * (-v) := by
        dsimp only [z, w]
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hrpos.le
        field_simp [hsqrpos.ne']
        nlinarith
      nlinarith

private lemma tendsto_rescaled_integral {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ =>
      Real.sqrt (radius a y) *
        ∫ u in Ioi (-saddle a y),
          Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let F : ℝ → ℝ → ℝ := fun y v =>
    (Ioi (-saddle a y * Real.sqrt (radius a y))).indicator
      (fun v => Real.exp
        (-radius a y * (Real.cosh (v / Real.sqrt (radius a y)) - 1) -
          y * (Real.sinh (v / Real.sqrt (radius a y)) - v / Real.sqrt (radius a y)))) v
  have hrewrite : ∀ y : ℝ,
      Real.sqrt (radius a y) *
        ∫ u in Ioi (-saddle a y),
          Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u)) =
      ∫ v : ℝ, F y v := by
    intro y
    have hrpos : 0 < radius a y := radius_pos ha y
    have hsqrpos : 0 < Real.sqrt (radius a y) := Real.sqrt_pos.mpr hrpos
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := MeasureTheory.Measure.integral_comp_div
      ((Ioi (-saddle a y)).indicator
        (fun u => Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u))))
      (Real.sqrt (radius a y))
    rw [abs_of_pos hsqrpos, smul_eq_mul] at hcomp
    rw [← hcomp]
    congr 1
    ext v
    dsimp only [F]
    by_cases hv : -saddle a y * Real.sqrt (radius a y) < v
    · have hv' : -saddle a y < v / Real.sqrt (radius a y) := (lt_div_iff₀ hsqrpos).mpr hv
      simp only [Set.indicator, Set.mem_Ioi, hv, hv', ↓reduceIte]
    · have hv' : ¬ (-saddle a y < v / Real.sqrt (radius a y)) := by
        rwa [lt_div_iff₀ hsqrpos]
      simp only [Set.indicator, Set.mem_Ioi, hv, hv', ↓reduceIte]
  simp_rw [hrewrite]
  have hgauss : ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  rw [← hgauss]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun v => Real.exp (1 - |v| / 8)) ?_ ?_ integrable_bound ?_
  · refine Eventually.of_forall fun y => ?_
    exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioi
  · refine eventually_atTop.mpr ⟨1, fun y hy => Eventually.of_forall fun v => ?_⟩
    dsimp only [F]
    by_cases hv : v ∈ Ioi (-saddle a y * Real.sqrt (radius a y))
    · rw [Set.indicator_of_mem hv, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (exponent_le_bound hy)
    · rw [Set.indicator_of_notMem hv, norm_zero]
      exact (Real.exp_pos _).le
  · refine Eventually.of_forall fun v => ?_
    have hprod : Tendsto (fun y => saddle a y * Real.sqrt (radius a y)) atTop atTop :=
      tendsto_mul_atTop (tendsto_saddle_atTop ha) (tendsto_sqrt_atTop.comp (tendsto_radius_atTop a))
    have hmem : ∀ᶠ y in atTop, v ∈ Ioi (-saddle a y * Real.sqrt (radius a y)) := by
      filter_upwards [hprod.eventually_gt_atTop (-v)] with y hy
      simp only [mem_Ioi]
      linarith
    have heq : (fun y => Real.exp
        (-radius a y * (Real.cosh (v / Real.sqrt (radius a y)) - 1) -
          y * (Real.sinh (v / Real.sqrt (radius a y)) - v / Real.sqrt (radius a y))))
        =ᶠ[atTop] (fun y => F y v) := by
      filter_upwards [hmem] with y hy
      dsimp only [F]
      rw [Set.indicator_of_mem hy]
    refine Tendsto.congr' heq ?_
    refine (Real.continuous_exp.continuousAt.tendsto).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ y in atTop,
        ‖(-radius a y * (Real.cosh (v / Real.sqrt (radius a y)) - 1) -
            y * (Real.sinh (v / Real.sqrt (radius a y)) - v / Real.sqrt (radius a y))) -
          (-(1 / 2 : ℝ) * v ^ 2)‖ ≤
          Real.cosh 1 / 24 * v ^ 4 / radius a y +
          Real.cosh 1 / 6 * |v| ^ 3 / Real.sqrt (radius a y) := by
      refine eventually_atTop.mpr ⟨max 1 (v ^ 2), fun y hy => ?_⟩
      have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
      have hyv : v ^ 2 ≤ y := le_trans (le_max_right _ _) hy
      set r := radius a y
      have hr : y ≤ r := le_radius a y
      have hrpos : 0 < r := by linarith
      have hsqrpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
      set w := v / Real.sqrt r
      have hwle : |w| ≤ 1 := by
        dsimp only [w]
        rw [abs_div, abs_of_pos hsqrpos, div_le_one hsqrpos]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have hwsq : r * (w ^ 2 / 2) = 1 / 2 * v ^ 2 := by
        dsimp only [w]
        rw [div_pow, Real.sq_sqrt hrpos.le]
        field_simp [hrpos.ne']
      have hdiff : (-r * (Real.cosh w - 1) - y * (Real.sinh w - w)) - (-(1 / 2 : ℝ) * v ^ 2) =
          -(r * (Real.cosh w - 1 - w ^ 2 / 2)) - y * (Real.sinh w - w) := by
        linarith
      rw [hdiff, Real.norm_eq_abs]
      have htri : |-(r * (Real.cosh w - 1 - w ^ 2 / 2)) - y * (Real.sinh w - w)| ≤
          |r * (Real.cosh w - 1 - w ^ 2 / 2)| + |y * (Real.sinh w - w)| := by
        have := abs_add_le (-(r * (Real.cosh w - 1 - w ^ 2 / 2))) (-(y * (Real.sinh w - w)))
        simpa [sub_eq_add_neg, abs_neg] using this
      have ht1 : |r * (Real.cosh w - 1 - w ^ 2 / 2)| ≤ Real.cosh 1 / 24 * v ^ 4 / r := by
        rw [abs_mul, abs_of_pos hrpos]
        have h1 := abs_cosh_sub_quad_le hwle
        have hw4 : w ^ 4 = v ^ 4 / r ^ 2 := by
          dsimp only [w]
          rw [div_pow, show (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hrpos.le]
        rw [hw4] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
        have hEq : r * (Real.cosh 1 / 24 * (v ^ 4 / r ^ 2)) = Real.cosh 1 / 24 * v ^ 4 / r := by
          field_simp [hrpos.ne']
        linarith
      have ht2 : |y * (Real.sinh w - w)| ≤ Real.cosh 1 / 6 * |v| ^ 3 / Real.sqrt r := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ y)]
        have h1 := abs_sinh_sub_self_le hwle
        have hw3 : |w| ^ 3 = |v| ^ 3 / (r * Real.sqrt r) := by
          dsimp only [w]
          rw [abs_div, abs_of_pos hsqrpos, div_pow,
            show (Real.sqrt r) ^ 3 = (Real.sqrt r) ^ 2 * Real.sqrt r by ring,
            Real.sq_sqrt hrpos.le]
        rw [hw3] at h1
        have h2 : y * |Real.sinh w - w| ≤ r * (Real.cosh 1 / 6 * (|v| ^ 3 / (r * Real.sqrt r))) :=
          mul_le_mul hr h1 (abs_nonneg _) hrpos.le
        have hEq : r * (Real.cosh 1 / 6 * (|v| ^ 3 / (r * Real.sqrt r))) =
            Real.cosh 1 / 6 * |v| ^ 3 / Real.sqrt r := by
          field_simp [hrpos.ne', hsqrpos.ne']
        linarith
      linarith
    have hzero : Tendsto (fun y =>
        Real.cosh 1 / 24 * v ^ 4 / radius a y +
        Real.cosh 1 / 6 * |v| ^ 3 / Real.sqrt (radius a y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y => Real.cosh 1 / 24 * v ^ 4 / radius a y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_radius_atTop a)
      have h2 : Tendsto (fun y => Real.cosh 1 / 6 * |v| ^ 3 / Real.sqrt (radius a y)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_radius_atTop a))
      simpa using h1.add h2
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero

private lemma tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hint_lim : Tendsto (fun z : ℝ => ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2)))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have hgauss : ∫ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-(t ^ 2))) t =
        Real.sqrt Real.pi / 2 := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi]
      have h1 := integral_gaussian_Ioi (1 : ℝ)
      simp only [neg_mul, one_mul, div_one] at h1
      exact h1
    rw [← hgauss]
    have heq : (fun z : ℝ => ∫ t : ℝ, (Ioc 0 z).indicator (fun t => Real.exp (-(t ^ 2))) t)
        =ᶠ[atTop] (fun z : ℝ => ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))) := by
      refine eventually_atTop.mpr ⟨0, fun z hz => ?_⟩
      dsimp only
      rw [intervalIntegral.integral_of_le hz, MeasureTheory.integral_indicator measurableSet_Ioc]
    refine Tendsto.congr' heq ?_
    have hdom : Integrable (fun t : ℝ => Real.exp (-1 * t ^ 2)) :=
      integrable_exp_neg_mul_sq one_pos
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (-1 * t ^ 2)) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun z =>
        (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc
    · refine Eventually.of_forall fun z => Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Ioc 0 z
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [neg_mul, one_mul, le_refl]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact (Real.exp_pos _).le
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : 0 < t
      · have hev : (fun _ : ℝ => Real.exp (-(t ^ 2))) =ᶠ[atTop]
            (fun z => (Ioc 0 z).indicator (fun t => Real.exp (-(t ^ 2))) t) := by
          refine eventually_atTop.mpr ⟨t, fun z hz => ?_⟩
          dsimp only
          rw [Set.indicator_of_mem (show t ∈ Ioc 0 z from ⟨ht, hz⟩)]
        rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
        exact tendsto_const_nhds.congr' hev
      · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop]
            (fun z => (Ioc 0 z).indicator (fun t => Real.exp (-(t ^ 2))) t) := by
          refine Eventually.of_forall fun z => ?_
          dsimp only
          rw [Set.indicator_of_notMem (fun h : t ∈ Ioc 0 z => ht h.1)]
        rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
        exact tendsto_const_nhds.congr' hev
  have hmul : Tendsto (fun z => 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2)))
      atTop (𝓝 (2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2))) :=
    tendsto_const_nhds.mul hint_lim
  have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
    have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hp]
  rwa [h1] at hmul

private lemma erf_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ erf z := by
  unfold erf
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hz fun t _ => (Real.exp_pos _).le

private lemma tendsto_error_term {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ =>
      Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t))
      atTop (𝓝 0) := by
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-a * Real.cosh t)) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [cosh_ge_self t])
  set C := ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t)
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hnn : ∀ᶠ y in atTop,
      0 ≤ Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t) := by
    refine Eventually.of_forall fun y => ?_
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hle : ∀ᶠ y in atTop,
      Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t)) ≤
        C * Real.exp (2 * a - 2 * y) := by
    refine eventually_atTop.mpr ⟨max 1 (a * Real.exp 4), fun y hy => ?_⟩
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
    have hy4 : a * Real.exp 4 ≤ y := le_trans (le_max_right _ _) hy
    have hint_y : IntegrableOn (fun t : ℝ => Real.exp (-a * Real.cosh t - y * t)) (Ioi 0) := by
      refine hint0.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hE_le : ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t) ≤ C := by
      refine setIntegral_mono_on hint_y hint0 measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hr1 : 1 ≤ radius a y := le_trans hy1 (le_radius a y)
    have hsqr_le : Real.sqrt (radius a y) ≤ radius a y :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hr_le : radius a y ≤ y + a := radius_le_add ha (by linarith)
    have hya_exp : y + a ≤ Real.exp (y + a) := by linarith [Real.add_one_le_exp (y + a)]
    have hlt4 : Real.exp 4 < 2 * y / a := by
      rw [lt_div_iff₀ ha]
      linarith [Real.exp_pos 4]
    have hs4 : 4 < saddle a y := by
      have hlog := Real.log_lt_log (Real.exp_pos 4) hlt4
      rw [Real.log_exp] at hlog
      exact lt_trans hlog (log_lt_saddle ha (by linarith))
    have hexp_le : Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) ≤
        Real.exp (2 * a - 2 * y) := by
      calc Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y)
          ≤ Real.exp (y + a) * Real.exp (a - 3 * y) := by
            refine mul_le_mul (le_trans (le_trans hsqr_le hr_le) hya_exp)
              (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * a - 2 * y) := by
            rw [← Real.exp_add]; congr 1; ring
    have hpos_lhs : 0 ≤ Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
          (∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t))
        ≤ Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) * C :=
          mul_le_mul_of_nonneg_left hE_le hpos_lhs
      _ ≤ Real.exp (2 * a - 2 * y) * C := mul_le_mul_of_nonneg_right hexp_le hC
      _ = C * Real.exp (2 * a - 2 * y) := mul_comm _ _
  have hlim : Tendsto (fun y : ℝ => C * Real.exp (2 * a - 2 * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => 2 * a - 2 * y) atTop atBot := by
      have hm : Tendsto (fun y : ℝ => (-2 : ℝ) * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      have ha' := tendsto_atBot_add_const_left atTop (2 * a) hm
      exact ha'.congr fun y => by ring
    have h2 : Tendsto (fun y : ℝ => Real.exp (2 * a - 2 * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using tendsto_const_nhds.mul h2
  exact squeeze_zero' hnn hle hlim

private lemma besselK_split_and_shift {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    besselK a y =
      1 / 2 * Real.exp (-radius a y + y * saddle a y) *
        (∫ u in Ioi (-saddle a y),
          Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u))) +
      1 / 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t) := by
  have hintJ : IntegrableOn (fun t : ℝ => Real.exp (-a * Real.cosh t + y * t)) (Ioi 0) := by
    have hdom : IntegrableOn
        (fun t : ℝ => Real.exp ((y + 1) ^ 2 / (2 * a)) * Real.exp ((-1 : ℝ) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq := cosh_ge_quad t
    have hsq : 0 ≤ a / 2 * (t - (y + 1) / a) ^ 2 := by positivity
    have hsq' : (y + 1) * t - a / 2 * t ^ 2 ≤ (y + 1) ^ 2 / (2 * a) := by
      have : a / 2 * (t - (y + 1) / a) ^ 2 =
          a / 2 * t ^ 2 - (y + 1) * t + (y + 1) ^ 2 / (2 * a) := by
        field_simp [ha.ne']
        ring
      linarith
    nlinarith
  have hintE : IntegrableOn (fun t : ℝ => Real.exp (-a * Real.cosh t - y * t)) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [cosh_ge_self t])
  unfold besselK
  have hfun : (fun t : ℝ => Real.exp (-a * Real.cosh t) * Real.cosh (y * t)) =
      fun t => 1 / 2 * Real.exp (-a * Real.cosh t + y * t) +
        1 / 2 * Real.exp (-a * Real.cosh t - y * t) := by
    ext t
    rw [Real.cosh_eq (y * t), Real.exp_add, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfun, MeasureTheory.integral_add (hintJ.const_mul _) (hintE.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  congr 1
  rw [mul_assoc]
  congr 1
  -- Shift t = s + u
  set s := saddle a y
  set r := radius a y
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_left_eq_self _ s,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_const_mul]
  congr 1
  ext u
  by_cases hu : -s < u
  · have hu' : 0 < s + u := by linarith
    simp only [Set.indicator, Set.mem_Ioi, hu, hu', ↓reduceIte]
    rw [← Real.exp_add]
    congr 1
    rw [Real.cosh_add]
    have hcs : a * Real.cosh s = r := mul_cosh_saddle ha y
    have hss : a * Real.sinh s = y := mul_sinh_saddle ha y
    calc -a * (Real.cosh s * Real.cosh u + Real.sinh s * Real.sinh u) + y * (s + u)
        = -(a * Real.cosh s) * Real.cosh u - (a * Real.sinh s) * Real.sinh u + y * (s + u) := by
          ring
      _ = -r * Real.cosh u - y * Real.sinh u + y * (s + u) := by rw [hcs, hss]
      _ = -r + y * s + (-r * (Real.cosh u - 1) - y * (Real.sinh u - u)) := by ring
  · have hu' : ¬ (0 < s + u) := by linarith
    simp only [Set.indicator, Set.mem_Ioi, hu, hu', ↓reduceIte, mul_zero]

private lemma tendsto_ratio_real {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => besselK a y / approximation a y) atTop (𝓝 1) := by
  have heq : (fun y : ℝ =>
      (Real.sqrt (radius a y) *
          (∫ u in Ioi (-saddle a y),
            Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u))) +
        Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
          (∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t))) /
      (Real.sqrt (Real.pi / 2) * (1 + erf (Real.sqrt (radius a y / 2) * saddle a y))))
      =ᶠ[atTop] (fun y : ℝ => besselK a y / approximation a y) := by
    refine eventually_atTop.mpr ⟨0, fun y hy => ?_⟩
    dsimp only
    rw [besselK_split_and_shift ha hy]
    unfold approximation
    dsimp only
    set r := radius a y
    set s := saddle a y
    have hrpos : 0 < r := radius_pos ha y
    have hsqrpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
    have hsqrt_div : Real.sqrt (Real.pi / (2 * r)) = Real.sqrt (Real.pi / 2) / Real.sqrt r := by
      rw [show Real.pi / (2 * r) = (Real.pi / 2) / r by ring,
        Real.sqrt_div (by positivity)]
    rw [hsqrt_div]
    have hexp_inv : Real.exp (-r + y * s) * Real.exp (r - y * s) = 1 := by
      rw [← Real.exp_add]
      have : (-r + y * s) + (r - y * s) = 0 := by ring
      rw [this, Real.exp_zero]
    have hfac_ne : (1 / 2 * Real.exp (-r + y * s) / Real.sqrt r) ≠ 0 := by positivity
    set I := ∫ u in Ioi (-s), Real.exp (-r * (Real.cosh u - 1) - y * (Real.sinh u - u))
    set E := ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t)
    set D := Real.sqrt (Real.pi / 2) * (1 + erf (Real.sqrt (r / 2) * s))
    have hnum : 1 / 2 * Real.exp (-r + y * s) * I + 1 / 2 * E =
        (1 / 2 * Real.exp (-r + y * s) / Real.sqrt r) *
          (Real.sqrt r * I + Real.sqrt r * Real.exp (r - y * s) * E) := by
      have h1 : 1 / 2 * Real.exp (-r + y * s) / Real.sqrt r * (Real.sqrt r * I) =
          1 / 2 * Real.exp (-r + y * s) * I := by
        field_simp [hsqrpos.ne']
      have h2 : 1 / 2 * Real.exp (-r + y * s) / Real.sqrt r *
          (Real.sqrt r * Real.exp (r - y * s) * E) = 1 / 2 * E := by
        calc 1 / 2 * Real.exp (-r + y * s) / Real.sqrt r *
              (Real.sqrt r * Real.exp (r - y * s) * E)
            = 1 / 2 * (Real.exp (-r + y * s) * Real.exp (r - y * s)) *
              (Real.sqrt r / Real.sqrt r) * E := by ring
          _ = 1 / 2 * 1 * 1 * E := by rw [hexp_inv, div_self hsqrpos.ne']
          _ = 1 / 2 * E := by ring
      linarith
    have hden : 1 / 2 * Real.exp (-r + y * s) * (Real.sqrt (Real.pi / 2) / Real.sqrt r) *
          (1 + erf (Real.sqrt (r / 2) * s)) =
        (1 / 2 * Real.exp (-r + y * s) / Real.sqrt r) * D := by
      dsimp only [D]
      ring
    rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]
  refine Tendsto.congr' heq ?_
  have hnum : Tendsto (fun y : ℝ =>
      Real.sqrt (radius a y) *
        (∫ u in Ioi (-saddle a y),
          Real.exp (-radius a y * (Real.cosh u - 1) - y * (Real.sinh u - u))) +
      Real.sqrt (radius a y) * Real.exp (radius a y - y * saddle a y) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t - y * t)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) + 0)) :=
    (tendsto_rescaled_integral ha).add (tendsto_error_term ha)
  have harg : Tendsto (fun y : ℝ => Real.sqrt (radius a y / 2) * saddle a y) atTop atTop := by
    have hr2 : Tendsto (fun y : ℝ => radius a y / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun y hy => by have := le_radius a y; linarith⟩
    exact tendsto_mul_atTop (tendsto_sqrt_atTop.comp hr2) (tendsto_saddle_atTop ha)
  have hden : Tendsto (fun y : ℝ =>
      Real.sqrt (Real.pi / 2) * (1 + erf (Real.sqrt (radius a y / 2) * saddle a y)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) * (1 + 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_erf_atTop.comp harg))
  have hden_ne : Real.sqrt (Real.pi / 2) * (1 + 1) ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hval : (Real.sqrt (2 * Real.pi) + 0) / (Real.sqrt (Real.pi / 2) * (1 + 1)) = 1 := by
    rw [add_zero, div_eq_one_iff_eq hden_ne]
    have hp1 : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    have hp2 : 0 ≤ Real.sqrt (Real.pi / 2) * (1 + 1) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (2 * Real.pi) - Real.sqrt (Real.pi / 2) * (1 + 1)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  rwa [hval] at hdiv

end OMAMo315197

theorem OMA.solution : type_of% @OMA.S_mo_315197.main := by
  intro a ha
  have hy : Tendsto (fun x : ℕ => (x : ℝ) - 1 / 2) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_natCast_atTop_atTop).congr
      fun x => by ring
  exact (OMAMo315197.tendsto_ratio_real ha).comp hy
