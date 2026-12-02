import OMAStatements.S_mo_258040

open Polynomial Finset
open scoped ComplexConjugate

namespace Sub1Mo258040

private lemma normSq_blaschke_sub (w z : ℂ) :
    Complex.normSq (1 - conj w * z) - Complex.normSq (z - w) =
      (1 - Complex.normSq w) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma factor_norm_lt_one {w z : ℂ} (hw : 1 < ‖w‖) (hz : ‖z‖ < 1) :
    ‖(1 - conj w * z) / (z - w)‖ < 1 := by
  have hzw : z - w ≠ 0 := by
    intro h
    have : z = w := sub_eq_zero.mp h
    subst this
    linarith
  have hden_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
  rw [norm_div, div_lt_one hden_pos]
  have h1 : Complex.normSq (1 - conj w * z) < Complex.normSq (z - w) := by
    have hid := normSq_blaschke_sub w z
    have hnw : 1 < Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have hnz : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    nlinarith
  have hsq : ‖1 - conj w * z‖ ^ 2 < ‖z - w‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using h1
  nlinarith [norm_nonneg (1 - conj w * z), norm_nonneg (z - w)]

private lemma factor_norm_gt_one {w z : ℂ} (hw : 1 < ‖w‖) (hz : 1 < ‖z‖) (hzw : z ≠ w) :
    1 < ‖(1 - conj w * z) / (z - w)‖ := by
  have hden_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  rw [norm_div, one_lt_div hden_pos]
  have h1 : Complex.normSq (z - w) < Complex.normSq (1 - conj w * z) := by
    have hid := normSq_blaschke_sub w z
    have hnw : 1 < Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have hnz : 1 < Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    nlinarith
  have hsq : ‖z - w‖ ^ 2 < ‖1 - conj w * z‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using h1
  nlinarith [norm_nonneg (1 - conj w * z), norm_nonneg (z - w)]

private lemma norm_eq_one_of_B_eq {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n)
    (ha : ∀ j, 1 < ‖a j‖) {c z : ℂ} (hc : c = 1 ∨ c = -1) (hB : OMA.S_mo_258040.B a z = c) :
    ‖z‖ = 1 := by
  have hc_norm : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hB_norm : ‖OMA.S_mo_258040.B a z‖ = 1 := by rw [hB, hc_norm]
  have hne_pole : ∀ j, z ≠ a j := by
    intro j hj
    have hzero : OMA.S_mo_258040.B a z = 0 := by
      unfold OMA.S_mo_258040.B
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hzero] at hB
    exact hc_ne hB.symm
  let j0 : Fin n := ⟨0, hn⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_all : ∀ j : Fin n, ‖(1 - conj (a j) * z) / (z - a j)‖ < 1 :=
      fun j => factor_norm_lt_one (ha j) hlt
    have hprod_lt : ‖OMA.S_mo_258040.B a z‖ < 1 := by
      unfold OMA.S_mo_258040.B
      rw [norm_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hrest_le : ∏ j ∈ Finset.univ.erase j0, ‖(1 - conj (a j) * z) / (z - a j)‖ ≤ 1 :=
        Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => le_of_lt (hlt_all j))
      calc ‖(1 - conj (a j0) * z) / (z - a j0)‖ *
            ∏ j ∈ Finset.univ.erase j0, ‖(1 - conj (a j) * z) / (z - a j)‖
          ≤ ‖(1 - conj (a j0) * z) / (z - a j0)‖ * 1 :=
            mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
        _ < 1 := by linarith [hlt_all j0]
    linarith
  · have hgt_all : ∀ j : Fin n, 1 < ‖(1 - conj (a j) * z) / (z - a j)‖ :=
      fun j => factor_norm_gt_one (ha j) hgt (hne_pole j)
    have hprod_gt : 1 < ‖OMA.S_mo_258040.B a z‖ := by
      unfold OMA.S_mo_258040.B
      rw [norm_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hrest_ge : 1 ≤ ∏ j ∈ Finset.univ.erase j0, ‖(1 - conj (a j) * z) / (z - a j)‖ :=
        Finset.one_le_prod (fun j _ => le_of_lt (hgt_all j))
      have h0 := hgt_all j0
      nlinarith
    linarith

private noncomputable def numPoly {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  ∏ j, (1 - C (conj (a j)) * X)

private noncomputable def denPoly {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  ∏ j, (X - C (a j))

private noncomputable def diffPoly {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : ℂ[X] :=
  numPoly a - C c * denPoly a

private lemma natDegree_numPoly_le {n : ℕ} (a : Fin n → ℂ) :
    (numPoly a).natDegree ≤ n := by
  unfold numPoly
  have h1 : ∀ j : Fin n, (1 - C (conj (a j)) * X).natDegree ≤ 1 := fun j => by
    calc (1 - C (conj (a j)) * X).natDegree
        ≤ max (1 : ℂ[X]).natDegree (C (conj (a j)) * X).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by
          rw [Polynomial.natDegree_one]
          exact max_le (by norm_num)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]))
  calc (∏ j : Fin n, (1 - C (conj (a j)) * X)).natDegree
      ≤ ∑ j : Fin n, (1 - C (conj (a j)) * X).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ (fun j => 1 - C (conj (a j)) * X)
    _ ≤ ∑ _j : Fin n, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun j => (1 - C (conj (a j)) * X).natDegree) (fun j _ => h1 j)
    _ = n := by simp

private lemma coeff_numPoly_top {n : ℕ} (a : Fin n → ℂ) :
    (numPoly a).coeff n = ∏ j : Fin n, (-conj (a j)) := by
  have h1 : numPoly a = ∏ j : Fin n, (C (-conj (a j)) * X + 1) := by
    unfold numPoly
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [sub_eq_add_neg, add_comm]
  rw [h1]
  have hdeg : ∀ j : Fin n, (C (-conj (a j)) * X + (1 : ℂ[X])).natDegree ≤ 1 := fun j => by
    calc (C (-conj (a j)) * X + (1 : ℂ[X])).natDegree
        ≤ max (C (-conj (a j)) * X).natDegree (1 : ℂ[X]).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by
          rw [Polynomial.natDegree_one]
          exact max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]))
            (by norm_num)
  have hgen : ∀ (s : Finset (Fin n)),
      (∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X]))).coeff s.card = ∏ j ∈ s, (-conj (a j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Finset.prod_insert hk]
      have hds : (∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X]))).natDegree ≤ s.card := by
        calc (∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X]))).natDegree
            ≤ ∑ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X])).natDegree :=
              Polynomial.natDegree_prod_le s (fun j => C (-conj (a j)) * X + (1 : ℂ[X]))
          _ ≤ ∑ _j ∈ s, (1 : ℕ) :=
              Finset.sum_le_sum (f := fun j => (C (-conj (a j)) * X + (1 : ℂ[X])).natDegree)
                (fun j _ => hdeg j)
          _ = s.card := by simp
      have h1k : (C (-conj (a k)) * X + (1 : ℂ[X])) *
            ∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X])) =
          C (-conj (a k)) * (X * ∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X]))) +
            ∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X])) := by ring
      rw [h1k, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]
      have hzero : (∏ j ∈ s, (C (-conj (a j)) * X + (1 : ℂ[X]))).coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, add_zero]
  simpa using hgen Finset.univ

private lemma denPoly_monic {n : ℕ} (a : Fin n → ℂ) : (denPoly a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)

private lemma denPoly_natDegree {n : ℕ} (a : Fin n → ℂ) : (denPoly a).natDegree = n := by
  unfold denPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (a j))]
  simp

private lemma diffPoly_natDegree {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    {c : ℂ} (hc : c = 1 ∨ c = -1) :
    (diffPoly a c).natDegree = n := by
  have hc_norm : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hcoeff_ne : (diffPoly a c).coeff n ≠ 0 := by
    unfold diffPoly
    rw [Polynomial.coeff_sub, coeff_numPoly_top, Polynomial.coeff_C_mul]
    have hden_top : (denPoly a).coeff n = 1 := by
      have h := (denPoly_monic a).leadingCoeff
      rw [Polynomial.leadingCoeff, denPoly_natDegree] at h
      exact h
    rw [hden_top, mul_one]
    intro h0
    have heq : ∏ j : Fin n, (-conj (a j)) = c := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_prod, hc_norm] at hnorm
    have hgt : 1 < ∏ j : Fin n, ‖-conj (a j)‖ := by
      let j0 : Fin n := ⟨0, hn⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have h0 : 1 < ‖-conj (a j0)‖ := by simpa using ha j0
      have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase j0, ‖-conj (a j)‖ :=
        Finset.one_le_prod fun j _ => le_of_lt (by simpa using ha j)
      nlinarith
    linarith
  have hle : (diffPoly a c).natDegree ≤ n := by
    unfold diffPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_numPoly_le a) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq (denPoly_natDegree a))
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

private lemma solSet_eq_rootSet {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, 1 < ‖a j‖)
    {c : ℂ} (hc : c = 1 ∨ c = -1) :
    {z : ℂ | OMA.S_mo_258040.B a z = c} = {z : ℂ | (diffPoly a c).eval z = 0} := by
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  ext z
  simp only [Set.mem_ofPred_eq, diffPoly, numPoly, denPoly, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_one,
    Polynomial.eval_X, sub_eq_zero]
  constructor
  · intro hB
    have hne : ∀ j, z - a j ≠ 0 := by
      intro j hj
      have h0 : OMA.S_mo_258040.B a z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [h0] at hB
      exact hc_ne hB.symm
    have hden_ne : ∏ j : Fin n, (z - a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
    unfold OMA.S_mo_258040.B at hB
    rw [Finset.prod_div_distrib] at hB
    exact (div_eq_iff hden_ne).mp hB
  · intro hP
    have hne : ∀ j, z - a j ≠ 0 := by
      intro j hj
      have hza : z = a j := sub_eq_zero.mp hj
      have hden0 : ∏ k : Fin n, (z - a k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [hden0, mul_zero] at hP
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hP
      have h1 : conj (a k) * a j = 1 := by
        rw [hza] at hk
        exact (sub_eq_zero.mp hk).symm
      have hn1 := congrArg norm h1
      rw [norm_mul, Complex.norm_conj, norm_one] at hn1
      have hak := ha k
      have haj := ha j
      nlinarith
    have hden_ne : ∏ j : Fin n, (z - a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
    unfold OMA.S_mo_258040.B
    rw [Finset.prod_div_distrib]
    exact (div_eq_iff hden_ne).mpr hP

private lemma eval_derivative_prod_div {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ[X]) (z : ℂ) (hf : ∀ i ∈ s, (f i).eval z ≠ 0) :
    (Polynomial.derivative (∏ i ∈ s, f i)).eval z =
      (∏ i ∈ s, f i).eval z * ∑ i ∈ s, (Polynomial.derivative (f i)).eval z / (f i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hfk : (f k).eval z ≠ 0 := hf k (Finset.mem_insert_self k s)
    have hfs : ∀ i ∈ s, (f i).eval z ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      ih hfs]
    field_simp [hfk]

private lemma log_deriv_term_eq {w z : ℂ} (hz : ‖z‖ = 1) (hzw : z ≠ w) :
    z * (-conj w / (1 - conj w * z) - 1 / (z - w)) =
      ((Complex.normSq w - 1 : ℝ) : ℂ) / ((Complex.normSq (z - w) : ℝ) : ℂ) := by
  have hz_conj : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have h1 : 1 - conj w * z = z * conj (z - w) := by
    rw [map_sub, mul_sub, hz_conj, mul_comm z (conj w)]
  have hzw_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hczw_ne : conj (z - w) ≠ 0 := by
    intro h
    exact hzw_ne (by simpa using congrArg conj h)
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  have hden_eq : ((Complex.normSq (z - w) : ℝ) : ℂ) = (z - w) * conj (z - w) :=
    (Complex.mul_conj (z - w)).symm
  have hnum_eq : ((Complex.normSq w - 1 : ℝ) : ℂ) = w * conj w - 1 := by
    push_cast
    rw [Complex.mul_conj]
  rw [h1, hden_eq, hnum_eq]
  field_simp [hz_ne, hzw_ne, hczw_ne]
  rw [map_sub]
  linear_combination -hz_conj

private lemma derivative_eval_ne_zero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n)
    (ha : ∀ j, 1 < ‖a j‖) {c z : ℂ} (hc : c = 1 ∨ c = -1)
    (hz_root : (diffPoly a c).eval z = 0) :
    (Polynomial.derivative (diffPoly a c)).eval z ≠ 0 := by
  have hB : OMA.S_mo_258040.B a z = c := by
    have hmem : z ∈ {z : ℂ | (diffPoly a c).eval z = 0} := hz_root
    rw [← solSet_eq_rootSet a ha hc] at hmem
    exact hmem
  have hz1 : ‖z‖ = 1 := norm_eq_one_of_B_eq a hn ha hc hB
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hzw : ∀ j, z ≠ a j := by
    intro j hj
    have h0 : ‖a j‖ = 1 := by rw [← hj, hz1]
    linarith [ha j]
  have hden_ne : ∀ j, z - a j ≠ 0 := fun j => sub_ne_zero.mpr (hzw j)
  have hnum_ne : ∀ j, 1 - conj (a j) * z ≠ 0 := by
    intro j h0
    have hid := normSq_blaschke_sub (a j) z
    have hnz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
    rw [h0, Complex.normSq_zero, hnz, sub_self, mul_zero, zero_sub, neg_eq_zero] at hid
    exact hden_ne j (Complex.normSq_eq_zero.mp hid)
  have hD_ne : (denPoly a).eval z ≠ 0 := by
    unfold denPoly
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by simpa using hden_ne j
  have hND : (numPoly a).eval z = c * (denPoly a).eval z := by
    have h := hz_root
    simp only [diffPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      sub_eq_zero] at h
    exact h
  have hderiv_num : (Polynomial.derivative (numPoly a)).eval z =
      (numPoly a).eval z * ∑ j : Fin n, (-conj (a j)) / (1 - conj (a j) * z) := by
    unfold numPoly
    rw [eval_derivative_prod_div Finset.univ (fun j => 1 - C (conj (a j)) * X) z
      (fun j _ => by simpa using hnum_ne j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.derivative_sub]
  have hderiv_den : (Polynomial.derivative (denPoly a)).eval z =
      (denPoly a).eval z * ∑ j : Fin n, 1 / (z - a j) := by
    unfold denPoly
    rw [eval_derivative_prod_div Finset.univ (fun j => X - C (a j)) z
      (fun j _ => by simpa using hden_ne j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.derivative_sub]
  have hderiv_eq : (Polynomial.derivative (diffPoly a c)).eval z =
      c * (denPoly a).eval z *
        ∑ j : Fin n, (-conj (a j) / (1 - conj (a j) * z) - 1 / (z - a j)) := by
    unfold diffPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, hderiv_num, hderiv_den, hND,
      Finset.sum_sub_distrib]
    ring
  rw [hderiv_eq]
  have hsum_ne : (∑ j : Fin n, (-conj (a j) / (1 - conj (a j) * z) - 1 / (z - a j))) ≠ 0 := by
    intro h0
    have hmul0 : z * ∑ j : Fin n, (-conj (a j) / (1 - conj (a j) * z) - 1 / (z - a j)) = 0 := by
      rw [h0, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hrew : ∀ j : Fin n,
        z * (-conj (a j) / (1 - conj (a j) * z) - 1 / (z - a j)) =
          (((Complex.normSq (a j) - 1) / Complex.normSq (z - a j) : ℝ) : ℂ) := by
      intro j
      rw [log_deriv_term_eq hz1 (hzw j), Complex.ofReal_div]
    simp_rw [hrew, ← Complex.ofReal_sum] at hmul0
    have hreal0 : ∑ j : Fin n, (Complex.normSq (a j) - 1) / Complex.normSq (z - a j) = 0 :=
      Complex.ofReal_eq_zero.mp hmul0
    have hpos : 0 < ∑ j : Fin n, (Complex.normSq (a j) - 1) / Complex.normSq (z - a j) := by
      refine Finset.sum_pos (fun j _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      have hnum_pos : 0 < Complex.normSq (a j) - 1 := by
        rw [Complex.normSq_eq_norm_sq]
        have := ha j
        nlinarith [norm_nonneg (a j)]
      have hden_pos : 0 < Complex.normSq (z - a j) :=
        Complex.normSq_pos.mpr (hden_ne j)
      exact div_pos hnum_pos hden_pos
    linarith
  exact mul_ne_zero (mul_ne_zero hc_ne hD_ne) hsum_ne

private lemma ncard_solSet {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n)
    (ha : ∀ j, 1 < ‖a j‖) {c : ℂ} (hc : c = 1 ∨ c = -1) :
    {z : ℂ | OMA.S_mo_258040.B a z = c}.ncard = n := by
  classical
  set P := diffPoly a c
  have hdeg : P.natDegree = n := diffPoly_natDegree a hn ha hc
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard_roots : P.roots.card = n := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hdeg]
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_cases hz : P.eval z = 0
    · by_contra hgt
      have h2 : 2 ≤ P.rootMultiplicity z := by omega
      have hdvd : (X - C z) ^ 2 ∣ P :=
        (pow_dvd_pow (X - C z) h2).trans (Polynomial.pow_rootMultiplicity_dvd P z)
      obtain ⟨Q, hQ⟩ := hdvd
      have hderiv0 : (Polynomial.derivative P).eval z = 0 := by
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [sq]
      exact derivative_eval_ne_zero a hn ha hc hz hderiv0
    · have h0 : P.rootMultiplicity z = 0 := Polynomial.rootMultiplicity_eq_zero hz
      omega
  have hset : {z : ℂ | OMA.S_mo_258040.B a z = c} = (P.roots.toFinset : Set ℂ) := by
    rw [solSet_eq_rootSet a ha hc]
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hP0, Polynomial.IsRoot, P]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]

end Sub1Mo258040

theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  intro n a hn ha c hc
  exact ⟨fun z hB => Sub1Mo258040.norm_eq_one_of_B_eq a hn ha hc hB,
    Sub1Mo258040.ncard_solSet a hn ha hc⟩
