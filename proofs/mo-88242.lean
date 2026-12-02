import OMAStatements.S_mo_88242

open Polynomial

namespace Sub1Mo88242

private lemma exists_sqrt_two_in_K2 :
    ∃ x ∈ OMA.S_mo_88242.K 2, x ^ 2 = (2 : ℂ) := by
  let ζ : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hζ2 : ζ ^ 2 = Complex.I := by
    apply Complex.ext
    · simp only [sq, ζ, Complex.mul_re, Complex.I_re]
      ring
    · simp only [sq, ζ, Complex.mul_im, Complex.I_im]
      nlinarith [hsq2]
  have hζ8 : ζ ^ (2 ^ 3) = 1 := by
    have : ζ ^ (2 ^ 3) = (ζ ^ 2) ^ 4 := by ring
    rw [this, hζ2]
    norm_num
  have hζK : ζ ∈ OMA.S_mo_88242.K 2 :=
    IntermediateField.subset_adjoin ℚ _ ⟨3, hζ8⟩
  refine ⟨ζ - ζ ^ 3, sub_mem hζK (pow_mem hζK 3), ?_⟩
  have hζ3 : ζ ^ 3 = ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩ := by
    have : ζ ^ 3 = ζ ^ 2 * ζ := by ring
    rw [this, hζ2]
    apply Complex.ext <;> simp [ζ]
  have hx : ζ - ζ ^ 3 = ⟨Real.sqrt 2, 0⟩ := by
    rw [hζ3]
    apply Complex.ext
    · simp [ζ]
    · simp [ζ]
  rw [hx]
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.re_ofNat]
    nlinarith [hsq2]
  · simp [sq]

private lemma star_eq_inv_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    star z = z⁻¹ := by
  have hnorm_pow : ‖z‖ ^ n = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm : ‖z‖ = 1 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have h1 : (1 : ℝ) ^ n = 1 := one_pow n
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnn (Nat.ne_of_gt hn)
      linarith
    · have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt (by norm_num) (Nat.ne_of_gt hn)
      linarith
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hns, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma star_aeval_rat (P : ℚ[X]) (z : ℂ) :
    star (Polynomial.aeval z P) = Polynomial.aeval (star z) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial]

private lemma not_exists_rat_pow_eq_prime {p : ℕ} (hp : p.Prime) :
    ¬ ∃ q : ℚ, q ^ p = (p : ℚ) := by
  rintro ⟨q, hq⟩
  have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hpow_rat : (q.num : ℚ) ^ p = (p : ℚ) * (q.den : ℚ) ^ p := by
    rw [hq_eq, mul_pow, hq]
  have hpow_int : q.num ^ p = (p : ℤ) * (q.den : ℤ) ^ p := by
    exact_mod_cast hpow_rat
  have hpow_nat : q.num.natAbs ^ p = p * q.den ^ p := by
    have h1 := congrArg Int.natAbs hpow_int
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have hdvd_num : p ∣ q.num.natAbs :=
    hp.dvd_of_dvd_pow ⟨q.den ^ p, hpow_nat⟩
  obtain ⟨a, ha⟩ := hdvd_num
  have hpp : p * p ^ (p - 1) = p ^ p := by
    cases p with
    | zero => exact (hp.ne_zero rfl).elim
    | succ m => simp [pow_succ']
  have h2 : p * (p ^ (p - 1) * a ^ p) = p * q.den ^ p := by
    calc p * (p ^ (p - 1) * a ^ p)
        = (p * p ^ (p - 1)) * a ^ p := by ring
      _ = p ^ p * a ^ p := by rw [hpp]
      _ = (p * a) ^ p := by rw [mul_pow]
      _ = q.num.natAbs ^ p := by rw [← ha]
      _ = p * q.den ^ p := hpow_nat
  have h3 : p ^ (p - 1) * a ^ p = q.den ^ p :=
    Nat.eq_of_mul_eq_mul_left hp.pos h2
  have hdvd_pow : p ∣ q.den ^ p := by
    have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have : p ∣ p ^ (p - 1) := dvd_pow_self p (by omega)
    rw [← h3]
    exact dvd_mul_of_dvd_left this _
  have hdvd_den : p ∣ q.den := hp.dvd_of_dvd_pow hdvd_pow
  have hdvd_one : p ∣ 1 := by
    rw [← q.reduced.gcd_eq_one]
    exact Nat.dvd_gcd (by rw [ha]; exact dvd_mul_right p a) hdvd_den
  exact hp.not_dvd_one hdvd_one

private lemma mem_K_iff_exists_cyclotomic (p : ℕ) (hp : p.Prime) {x : ℂ}
    (hx : x ∈ OMA.S_mo_88242.K p) :
    ∃ k : ℕ, x ∈ IntermediateField.adjoin ℚ
      {Complex.exp (2 * Real.pi * Complex.I / ((p ^ k : ℕ) : ℂ))} := by
  let ζ : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I / ((p ^ k : ℕ) : ℂ))
  let L : ℕ → IntermediateField ℚ ℂ := fun k => IntermediateField.adjoin ℚ {ζ k}
  have hprim : ∀ k : ℕ, IsPrimitiveRoot (ζ k) (p ^ k) := by
    intro k
    have hpos : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    exact Complex.isPrimitiveRoot_exp (p ^ k) hpos
  have hmono : Monotone L := by
    intro a b hab
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hpow : (ζ a) ^ (p ^ b) = 1 := by
      have hdiv : p ^ a ∣ p ^ b := pow_dvd_pow p hab
      obtain ⟨m, hm⟩ := hdiv
      rw [hm, pow_mul, (hprim a).pow_eq_one, one_pow]
    have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
    obtain ⟨m, _, hm⟩ := (hprim b).eq_pow_of_pow_eq_one hpow
    rw [← hm]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ b)) m
  let U : IntermediateField ℚ ℂ :=
    { carrier := ⋃ k : ℕ, (L k : Set ℂ)
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (L 0).zero_mem⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, (L 0).one_mem⟩
      add_mem' := by
        rintro a b ha hb
        obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp ha
        obtain ⟨k2, hk2⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max k1 k2,
          (L (max k1 k2)).add_mem (hmono (le_max_left k1 k2) hk1) (hmono (le_max_right k1 k2) hk2)⟩
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨k1, hk1⟩ := Set.mem_iUnion.mp ha
        obtain ⟨k2, hk2⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max k1 k2,
          (L (max k1 k2)).mul_mem (hmono (le_max_left k1 k2) hk1) (hmono (le_max_right k1 k2) hk2)⟩
      inv_mem' := by
        rintro a ha
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨k, (L k).inv_mem hk⟩
      algebraMap_mem' := fun q => Set.mem_iUnion.mpr ⟨0, (L 0).algebraMap_mem q⟩ }
  have hle : OMA.S_mo_88242.K p ≤ U := by
    rw [OMA.S_mo_88242.K, IntermediateField.adjoin_le_iff]
    rintro z ⟨k, hk⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    obtain ⟨m, _, hm⟩ := (hprim k).eq_pow_of_pow_eq_one hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [← hm]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ k)) m
  exact Set.mem_iUnion.mp (hle hx)

private lemma no_odd_prime_root (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ∃ x ∈ OMA.S_mo_88242.K p, x ^ p = (p : ℂ) := by
  rintro ⟨x, hxK, hxp⟩
  let r_real : ℝ := (p : ℝ) ^ ((p : ℝ)⁻¹)
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr_pow_real : r_real ^ p = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos_real),
      inv_mul_cancel₀ (ne_of_gt hp_pos_real), Real.rpow_one]
  let r : ℂ := (r_real : ℂ)
  have hr_pow : r ^ p = (p : ℂ) := by
    simp only [r, ← Complex.ofReal_pow, hr_pow_real, Complex.ofReal_natCast]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hr_pow
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hr_pow.symm
  let ω : ℂ := x / r
  have hωp : ω ^ p = 1 := by
    rw [div_pow, hxp, hr_pow, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hωK : ω ∈ OMA.S_mo_88242.K p :=
    IntermediateField.subset_adjoin ℚ _ ⟨1, by simpa using hωp⟩
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hωp
    exact zero_ne_one hωp
  have hrK : r ∈ OMA.S_mo_88242.K p := by
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hxp
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hxp.symm
    have : r = x / ω := by
      simp only [ω]
      field_simp [hr0, hx0]
    rw [this]
    exact div_mem hxK hωK
  obtain ⟨k, hrL⟩ := mem_K_iff_exists_cyclotomic p hp hrK
  set n : ℕ := p ^ k
  have hn_pos : 0 < n := pow_pos hp.pos k
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  set L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hζL_mem : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  let ζL : L := ⟨ζ, hζL_mem⟩
  have hζ_int : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn_ne, ?_⟩
    simp [hζ.pow_eq_one]
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hζ_int
  have hζL_prim : IsPrimitiveRoot ζL n := by
    rw [IsPrimitiveRoot.iff_def] at hζ ⊢
    refine ⟨Subtype.ext (by simpa [ζL] using hζ.1), fun l hl => hζ.2 l ?_⟩
    exact congrArg Subtype.val hl
  have hsplit : Polynomial.IsSplittingField ℚ L (Polynomial.X ^ n - 1 : ℚ[X]) := by
    refine ⟨?_, ?_⟩
    · have hmap : (Polynomial.X ^ n - 1 : ℚ[X]).map (algebraMap ℚ L) =
          (Polynomial.X ^ n - 1 : L[X]) := by simp
      rw [hmap, Polynomial.X_pow_sub_one_eq_prod hn_pos hζL_prim]
      exact Polynomial.Splits.prod fun a _ => Polynomial.Splits.X_sub_C a
    · rw [eq_top_iff]
      intro y _
      have hy_sub : (y : ℂ) ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra := y.2
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hy_sub
      obtain ⟨P, hP⟩ := hy_sub
      change Polynomial.aeval ζ P = (y : ℂ) at hP
      have hyP : y = Polynomial.aeval ζL P := by
        apply Subtype.ext
        have hval : (Polynomial.aeval ζL P : ℂ) = Polynomial.aeval ζ P := by
          simpa [ζL] using (Polynomial.aeval_algHom_apply L.val ζL P).symm
        rw [hval, hP]
      rw [hyP]
      have hζ_root : ζL ∈ (Polynomial.X ^ n - 1 : ℚ[X]).rootSet L := by
        rw [Polynomial.mem_rootSet]
        refine ⟨?_, ?_⟩
        · exact (Polynomial.monic_X_pow_sub_C (1 : ℚ) hn_ne).ne_zero
        · simp [hζL_prim.pow_eq_one]
      have hmem_adj : ζL ∈ Algebra.adjoin ℚ ((Polynomial.X ^ n - 1 : ℚ[X]).rootSet L) :=
        Algebra.subset_adjoin hζ_root
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hmem_adj i)
  have : Normal ℚ L := Normal.of_isSplittingField (Polynomial.X ^ n - 1 : ℚ[X])
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let rL : L := ⟨r, hrL⟩
  have hr_sub : r ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra := hrL
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hr_sub
  obtain ⟨P, hP⟩ := hr_sub
  change Polynomial.aeval ζ P = r at hP
  have hrL_P : rL = Polynomial.aeval ζL P := by
    apply Subtype.ext
    have hval : (Polynomial.aeval ζL P : ℂ) = Polynomial.aeval ζ P := by
      simpa [ζL] using (Polynomial.aeval_algHom_apply L.val ζL P).symm
    rw [hval, hP]
  have hP_inv_L : Polynomial.aeval ζL⁻¹ P = Polynomial.aeval ζL P := by
    apply Subtype.ext
    have hval1 : (Polynomial.aeval ζL⁻¹ P : ℂ) = Polynomial.aeval ζ⁻¹ P := by
      simpa [ζL] using (Polynomial.aeval_algHom_apply L.val ζL⁻¹ P).symm
    have hval2 : (Polynomial.aeval ζL P : ℂ) = Polynomial.aeval ζ P := by
      simpa [ζL] using (Polynomial.aeval_algHom_apply L.val ζL P).symm
    rw [hval1, hval2, ← star_eq_inv_of_pow_eq_one hn_pos hζ.pow_eq_one, ← star_aeval_rat, hP]
    simp [r]
  have hfix : ∀ τ : L ≃ₐ[ℚ] L, τ rL = rL := by
    intro τ
    have hτζ_pow : ((τ ζL : L) : ℂ) ^ n = 1 := by
      have : (τ ζL) ^ n = 1 := by rw [← map_pow, hζL_prim.pow_eq_one, map_one]
      exact congrArg Subtype.val this
    have hτr_real : star ((τ rL : L) : ℂ) = ((τ rL : L) : ℂ) := by
      have h1 : τ.toAlgHom (Polynomial.aeval ζL⁻¹ P) = τ.toAlgHom (Polynomial.aeval ζL P) :=
        congrArg τ hP_inv_L
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, map_inv₀] at h1
      have h2 := congrArg Subtype.val h1
      have ha1 : (Polynomial.aeval (τ.toAlgHom ζL)⁻¹ P : ℂ) =
          Polynomial.aeval ((τ ζL : L) : ℂ)⁻¹ P := by
        simpa using (Polynomial.aeval_algHom_apply L.val (τ.toAlgHom ζL)⁻¹ P).symm
      have ha2 : (Polynomial.aeval (τ.toAlgHom ζL) P : ℂ) =
          Polynomial.aeval ((τ ζL : L) : ℂ) P := by
        simpa using (Polynomial.aeval_algHom_apply L.val (τ.toAlgHom ζL) P).symm
      rw [ha1, ha2] at h2
      have hrτ : ((τ rL : L) : ℂ) = Polynomial.aeval ((τ ζL : L) : ℂ) P := by
        have h3 : τ rL = Polynomial.aeval (τ.toAlgHom ζL) P := by
          rw [hrL_P]
          exact (Polynomial.aeval_algHom_apply τ.toAlgHom ζL P).symm
        rw [h3]
        simpa using (Polynomial.aeval_algHom_apply L.val (τ.toAlgHom ζL) P).symm
      rw [hrτ, star_aeval_rat, star_eq_inv_of_pow_eq_one hn_pos hτζ_pow, h2]
    have him0 : ((τ rL : L) : ℂ).im = 0 := by
      have := congrArg Complex.im hτr_real
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hcast : ((((τ rL : L) : ℂ).re : ℝ) : ℂ) = ((τ rL : L) : ℂ) := by
      apply Complex.ext <;> simp [him0]
    have hpow_re : (((τ rL : L) : ℂ).re) ^ p = r_real ^ p := by
      have h1 : (τ rL) ^ p = (p : L) := by
        rw [← map_pow]
        have : rL ^ p = (p : L) := Subtype.ext (by simpa [rL] using hr_pow)
        rw [this, map_natCast]
      have h2 : ((τ rL : L) : ℂ) ^ p = (p : ℂ) := by
        simpa using congrArg Subtype.val h1
      rw [← hcast] at h2
      have h3 : (((τ rL : L) : ℂ).re) ^ p = (p : ℝ) := by exact_mod_cast h2
      rw [h3, hr_pow_real]
    have hre_eq : ((τ rL : L) : ℂ).re = r_real :=
      (hp.odd_of_ne_two hp2).pow_injective hpow_re
    apply Subtype.ext
    rw [← hcast, hre_eq]
  have hmem_bot : rL ∈ (⊥ : IntermediateField ℚ L) := by
    rw [← IsGalois.fixedField_top (F := ℚ) (E := L), IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hfix τ
  rw [IntermediateField.mem_bot] at hmem_bot
  obtain ⟨q, hq⟩ := hmem_bot
  apply not_exists_rat_pow_eq_prime hp
  refine ⟨q, ?_⟩
  have hqC : (q : ℂ) = r := by
    have := congrArg Subtype.val hq
    simpa [rL] using this
  have hqpC : ((q ^ p : ℚ) : ℂ) = ((p : ℚ) : ℂ) := by
    push_cast
    rw [hqC, hr_pow]
  exact_mod_cast hqpC

end Sub1Mo88242

theorem OMA.solution : type_of% @OMA.S_mo_88242.main :=
  ⟨Sub1Mo88242.no_odd_prime_root, Sub1Mo88242.exists_sqrt_two_in_K2⟩
