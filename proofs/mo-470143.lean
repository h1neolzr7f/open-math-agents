import OMAStatements.S_mo_470143

-- Problem: Lower bound on exit masses of a 1-D centered random walk inside
-- the square-root boundary |W_k| <= sqrt(k) (MathOverflow 470143)
-- Disproof: Let mu = (1/2) delta_{-1/sqrt(2)} + (1/2) delta_{1/sqrt(2)}.
-- Then mu is a symmetric probability measure supported on [-1, 1] with
-- mean 0 and variance 1/2. For every n = 2 r^2 + 2 (r >= 1), any walk
-- supported on {-1/sqrt(2), 1/sqrt(2)}^n has integer scaled sum S_{n-1}
-- of odd parity n - 1 = 2 r^2 + 1; survival through step n - 1 gives
-- S_{n-1}^2 <= 2(n - 1) = 4 r^2 + 2 < (2r + 1)^2, so |S_{n-1}| <= 2r - 1
-- by parity, hence |S_n| <= 2r and S_n^2 <= 4 r^2 < 2n. Thus every surviving
-- walk at step n - 1 also survives step n, giving loss mu n = 0 for
-- infinitely many n.
-- Credit: @h1neolzr7f

namespace OMA.Mo470143Disproof

open MeasureTheory Set Filter OMA.S_mo_470143
open scoped ENNReal Topology

private noncomputable def c : ℝ := (Real.sqrt 2)⁻¹

private lemma c_pos : 0 < c := by
  unfold c
  positivity

private lemma c_sq : c ^ 2 = 1 / 2 := by
  unfold c
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma c_le_one : c ≤ 1 := by
  unfold c
  rw [inv_le_one_iff₀]
  right
  have h : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact h

private noncomputable def μ : Measure ℝ :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac (-c) + ((1 : ℝ≥0∞) / 2) • Measure.dirac c

private lemma isProb_μ : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma map_neg_μ : Measure.map (fun x : ℝ => -x) μ = μ := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_neg
  unfold μ
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac (f := fun x : ℝ => -x) (-c),
    Measure.map_dirac (f := fun x : ℝ => -x) c, neg_neg, add_comm]

private lemma ae_abs_le_one : ∀ᵐ x ∂μ, |x| ≤ 1 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : ℝ | ¬ |x| ≤ 1} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.compl
  simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas]
  have h1 : (-c) ∉ {x : ℝ | ¬ |x| ≤ 1} := by
    intro h
    apply h
    rw [abs_neg, abs_of_pos c_pos]
    exact c_le_one
  have h2 : c ∉ {x : ℝ | ¬ |x| ≤ 1} := by
    intro h
    apply h
    rw [abs_of_pos c_pos]
    exact c_le_one
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp

private lemma integral_μ (f : ℝ → ℝ) : ∫ x, f x ∂μ = (1 / 2 : ℝ) * f (-c) + (1 / 2 : ℝ) * f c := by
  have hint1 : Integrable f (((1 : ℝ≥0∞) / 2) • Measure.dirac (-c)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint2 : Integrable f (((1 : ℝ≥0∞) / 2) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold μ
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma mean_μ : (∫ x, x ∂μ) = 0 := by
  rw [integral_μ]
  ring

private lemma var_μ : (∫ x, x ^ 2 ∂μ) = 1 / 2 := by
  rw [integral_μ]
  have : (-c) ^ 2 = c ^ 2 := by ring
  rw [this, c_sq]
  ring

private lemma μ_pair : μ ({-c, c} : Set ℝ) = 1 := by
  have hmeas : MeasurableSet ({-c, c} : Set ℝ) :=
    (Set.toFinite ({-c, c} : Set ℝ)).measurableSet
  simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas]
  have h1 : (-c) ∈ ({-c, c} : Set ℝ) := by simp
  have h2 : c ∈ ({-c, c} : Set ℝ) := by simp
  simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma survives_step_eq (r : ℕ) (hr : 1 ≤ r) :
    let n := 2 * r ^ 2 + 2
    ∀ w : Fin n → ℝ, (∀ i : Fin n, w i ∈ ({-c, c} : Set ℝ)) →
      w ∈ survives (n - 1) → w ∈ survives n := by
  intro n w hw hsurv j hjpos hjn
  by_cases hlt : j ≤ n - 1
  · exact hsurv j hjpos hlt
  · have hj : j = n := by omega
    subst hj
    let s : Fin n → ℤ := fun i => if w i = c then 1 else -1
    have hws : ∀ i : Fin n, w i = (s i : ℝ) * c := by
      intro i
      rcases hw i with hneg | hpos
      · have hne : w i ≠ c := by
          rw [hneg]
          linarith [c_pos]
        simp [s, hneg]
      · rw [Set.mem_singleton_iff] at hpos
        simp [s, hpos]
    let A : ℤ := ∑ i ∈ Finset.range (n - 1), if h : i < n then s ⟨i, h⟩ else 0
    have hpos_prev : position w (n - 1) = (A : ℝ) * c := by
      unfold position
      simp only [A, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact hws ⟨i, h⟩
      · simp
    have hn_lt : n - 1 < n := by omega
    have hpos_n : position w n = ((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ) * c := by
      unfold position
      have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, Finset.range_add_one]
      rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
      simp only [hn_lt, ↓reduceDIte]
      have htail : (∑ i ∈ Finset.range (n - 1), if h : i < n then w ⟨i, h⟩ else 0) =
          (A : ℝ) * c := hpos_prev
      rw [htail, hws ⟨n - 1, hn_lt⟩]
      push_cast
      ring
    have hn1_nat : n - 1 = 2 * r ^ 2 + 1 := by omega
    have hn1_int : ((n - 1 : ℕ) : ℤ) = 2 * (r : ℤ) ^ 2 + 1 := by
      rw [hn1_nat]
      push_cast
      ring
    have hodd : Odd A := by
      have heven_diff : Even (A - (n - 1 : ℕ)) := by
        have hsum : A - (n - 1 : ℕ) =
            ∑ i ∈ Finset.range (n - 1), ((if h : i < n then s ⟨i, h⟩ else 0) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
          simp [A]
        rw [hsum]
        refine Finset.even_sum _ fun i hi => ?_
        have hi_lt : i < n := by
          rw [Finset.mem_range] at hi
          omega
        simp only [hi_lt, ↓reduceDIte, s]
        split_ifs
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
      rcases heven_diff with ⟨q, hq⟩
      refine ⟨q + (r : ℤ) ^ 2, ?_⟩
      linarith
    have hprev_bd : |position w (n - 1)| ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) :=
      hsurv (n - 1) (by omega) (le_refl _)
    rw [hpos_prev] at hprev_bd
    have hAsq_real : ((A : ℝ) * c) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have h1 : |((A : ℝ) * c)| ^ 2 ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hprev_bd)
      rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
      exact h1
    have hAsq_int : A ^ 2 ≤ 2 * ((n - 1 : ℕ) : ℤ) := by
      have h1 : (A : ℝ) ^ 2 * (1 / 2) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [← c_sq, ← mul_pow]
        exact hAsq_real
      have h2 : (A : ℝ) ^ 2 ≤ 2 * ((n - 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    have hA_le_2r : |A| ≤ 2 * (r : ℤ) := by
      have hlt_sq : A ^ 2 < (2 * (r : ℤ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_abs A, abs_nonneg A]
    have hA_ne_2r : |A| ≠ 2 * (r : ℤ) := by
      intro heq
      have hEvenA : Even A := by
        rcases abs_cases A with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨(r : ℤ), by linarith⟩
        · exact ⟨-(r : ℤ), by linarith⟩
      exact (Int.not_even_iff_odd.mpr hodd) hEvenA
    have hA_le : |A| ≤ 2 * (r : ℤ) - 1 := by omega
    have hs_bd : |s ⟨n - 1, hn_lt⟩| ≤ 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hAn_le : |A + s ⟨n - 1, hn_lt⟩| ≤ 2 * (r : ℤ) := by
      calc |A + s ⟨n - 1, hn_lt⟩| ≤ |A| + |s ⟨n - 1, hn_lt⟩| := abs_add_le _ _
        _ ≤ (2 * (r : ℤ) - 1) + 1 := by linarith
        _ = 2 * (r : ℤ) := by ring
    rw [hpos_n, abs_mul, abs_of_pos c_pos]
    have hsq_final : (|((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ)| * c) ^ 2 ≤ (n : ℝ) := by
      rw [mul_pow, sq_abs, c_sq]
      have hInt : (A + s ⟨n - 1, hn_lt⟩) ^ 2 ≤ 4 * (r : ℤ) ^ 2 := by
        nlinarith [sq_abs (A + s ⟨n - 1, hn_lt⟩), abs_nonneg (A + s ⟨n - 1, hn_lt⟩)]
      have hReal : ((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by
        exact_mod_cast hInt
      have hn_real : (n : ℝ) = 2 * (r : ℝ) ^ 2 + 2 := by
        dsimp only [n]
        push_cast
        ring
      linarith
    have hnonneg : 0 ≤ |((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ)| * c :=
      mul_nonneg (abs_nonneg _) c_pos.le
    calc |((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ)| * c
        = Real.sqrt ((|((A + s ⟨n - 1, hn_lt⟩ : ℤ) : ℝ)| * c) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq_final

private lemma loss_eq_zero (r : ℕ) (hr : 1 ≤ r) : loss μ (2 * r ^ 2 + 2) = 0 := by
  let n := 2 * r ^ 2 + 2
  have : IsProbabilityMeasure μ := isProb_μ
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let S : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => ({-c, c} : Set ℝ))
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ => (Set.toFinite ({-c, c} : Set ℝ)).measurableSet
  have hS_prob : ν S = 1 := by
    simp only [ν, S, Measure.pi_pi, μ_pair, Finset.prod_const_one]
  have hS_compl : ν Sᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top ν S), measure_univ, hS_prob, tsub_self]
  have hae : survives (n := n) (n - 1) =ᵐ[ν] survives (n := n) n := by
    change ∀ᵐ w ∂ν, (w ∈ survives (n := n) (n - 1)) = (w ∈ survives (n := n) n)
    rw [ae_iff]
    refine measure_mono_null ?_ hS_compl
    intro w hw hwS
    apply hw
    apply propext
    constructor
    · exact survives_step_eq r hr w (fun i => hwS i (Set.mem_univ i))
    · intro h j hjpos hjle
      exact h j hjpos (by omega)
  have hmeq : ν (survives (n := n) (n - 1)) = ν (survives (n := n) n) :=
    measure_congr hae
  unfold loss
  change (ν (survives (n := n) (n - 1))).toReal - (ν (survives (n := n) n)).toReal = 0
  rw [hmeq, sub_self]

theorem disproof_proof : ¬ (∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
    Measure.map (fun x : ℝ => -x) μ = μ →
    (∀ᵐ x ∂μ, |x| ≤ 1) →
    (∫ x, x ∂μ) = 0 →
    (∫ x, x ^ 2 ∂μ) = 1 / 2 →
    ∃ (g : ℕ → ℝ) (n₀ : ℕ), Tendsto g atTop (𝓝 0) ∧
      ∀ n ≥ n₀, 0 < g n ∧ g n ≤ loss μ n) := by
  intro hmain
  rcases hmain μ isProb_μ map_neg_μ ae_abs_le_one mean_μ var_μ with ⟨g, n₀, _, hbd⟩
  let r := n₀ + 1
  have hr : 1 ≤ r := by omega
  have hr_eq : r = n₀ + 1 := rfl
  have hn_ge : 2 * r ^ 2 + 2 ≥ n₀ := by nlinarith
  rcases hbd (2 * r ^ 2 + 2) hn_ge with ⟨hpos, hle⟩
  rw [loss_eq_zero r hr] at hle
  linarith

end OMA.Mo470143Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) :=
  OMA.Mo470143Disproof.disproof_proof
