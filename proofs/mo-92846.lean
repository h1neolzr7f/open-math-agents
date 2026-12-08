import OMAStatements.S_mo_92846

namespace MO92846

open Matrix

private lemma skew_sq_eq_zero_imp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hAA : A * A = 0) : A = 0 := by
  ext i j
  have hdiag : (A * A) i i = 0 := by rw [hAA]; rfl
  have hsum : ∑ k : Fin n, A i k ^ 2 = 0 := by
    have h1 : (A * A) i i = -(∑ k : Fin n, A i k ^ 2) := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : A k i = -A i k := by
        have := congr_fun (congr_fun hA i) k
        simpa [Matrix.transpose_apply] using this
      rw [hk]
      ring
    linarith
  have hsq : A i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (A i k))).mp hsum j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hsq

private lemma skew_dotProduct_mulVec_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (u : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ u) = 0 := by
  have h1 : u ⬝ᵥ (A *ᵥ u) = -(u ⬝ᵥ (A *ᵥ u)) := by
    calc
      u ⬝ᵥ (A *ᵥ u) = (u ᵥ* A) ⬝ᵥ u := Matrix.dotProduct_mulVec u A u
      _ = (A.transpose *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = ((-A) *ᵥ u) ⬝ᵥ u := by rw [hA]
      _ = -((A *ᵥ u) ⬝ᵥ u) := by rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -(u ⬝ᵥ (A *ᵥ u)) := by rw [dotProduct_comm]
  linarith

private lemma dotProduct_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma exists_skew_pair (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hA : A.transpose = -A) (hAne : A ≠ 0) :
    ∃ (v₁ v₂ : Fin (m + 2) → ℝ) (c : ℝ),
      v₁ ⬝ᵥ v₁ = 1 ∧ v₂ ⬝ᵥ v₂ = 1 ∧ v₁ ⬝ᵥ v₂ = 0 ∧
      A *ᵥ v₁ = c • v₂ ∧ A *ᵥ v₂ = (-c) • v₁ := by
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A * A
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hA, neg_mul_neg]
  have hBne : B ≠ 0 := fun h => hAne (skew_sq_eq_zero_imp A hA h)
  have hex : ∃ j : Fin (m + 2), hB.eigenvalues j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hBne
    have hspec := hB.spectral_theorem
    have hdiag :
        Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) =
          (0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, hall]
    rw [hspec, hdiag, map_zero]
  obtain ⟨j₀, hj₀⟩ := hex
  set μ : ℝ := hB.eigenvalues j₀
  set e₀ : EuclideanSpace ℝ (Fin (m + 2)) := hB.eigenvectorBasis j₀
  set u : Fin (m + 2) → ℝ := e₀.ofLp
  have heig : B *ᵥ u = μ • u := hB.mulVec_eigenvectorBasis j₀
  have huu : u ⬝ᵥ u = 1 := by
    have horth := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j₀ j₀
    rw [if_pos rfl, EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [u, e₀] using horth
  have hμ_eq : μ = -((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := by
    have h1 : u ⬝ᵥ (B *ᵥ u) = μ := by
      rw [heig, dotProduct_smul, huu, smul_eq_mul, mul_one]
    have h2 : u ⬝ᵥ (B *ᵥ u) = -((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := by
      change u ⬝ᵥ ((A * A) *ᵥ u) = _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hA, Matrix.neg_mulVec, neg_dotProduct]
    linarith
  have hAu_pos : 0 < (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
    have hnn := dotProduct_self_nonneg (A *ᵥ u)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso; apply hj₀; linarith
    · exact hpos
  have hnegμ : 0 < -μ := by linarith
  set c : ℝ := Real.sqrt (-μ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hnegμ
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c * c = -μ := Real.mul_self_sqrt hnegμ.le
  refine ⟨u, c⁻¹ • (A *ᵥ u), c, huu, ?_, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hdot : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = c * c := by linarith
    rw [hdot]
    field_simp
  · rw [dotProduct_smul, skew_dotProduct_mulVec_self A hA u, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    change c⁻¹ • (B *ᵥ u) = (-c) • u
    rw [heig, smul_smul]
    congr 1
    have hμc : μ = -(c * c) := by linarith
    rw [hμc]
    field_simp

private lemma exists_orth_with_first_two_rows (m : ℕ) (v₁ v₂ : Fin (m + 2) → ℝ)
    (hv1 : v₁ ⬝ᵥ v₁ = 1) (hv2 : v₂ ⬝ᵥ v₂ = 1) (hv12 : v₁ ⬝ᵥ v₂ = 0) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ, Q 0 = v₁ ∧ Q 1 = v₂ := by
  let w : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) :=
    fun i => if i = 0 then WithLp.toLp 2 v₁ else WithLp.toLp 2 v₂
  let s : Set (Fin (m + 2)) := {0, 1}
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Subtype.mk.injEq]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [w, hv1]
    · simp [w, dotProduct_comm, hv12]
    · simp [w, hv12]
    · simp [w, hv2]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = Fintype.card (Fin (m + 2)) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  let Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i j => (b i).ofLp j
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have horth := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply, eq_comm]
      using horth
  · ext j
    have h0 : b 0 = w 0 := hb 0 (by simp [s])
    simp [Q, h0, w]
  · ext j
    have h1 : b 1 = w 1 := hb 1 (by simp [s])
    simp [Q, h1, w]

private lemma fin_add_two_cases {m : ℕ} (i : Fin (m + 2)) :
    i = 0 ∨ i = 1 ∨ ∃ i' : Fin m, i = ⟨i'.1 + 2, by omega⟩ := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => left; ext; rfl
  | 1 => right; left; ext; simp
  | k + 2 => right; right; exact ⟨⟨k, by omega⟩, rfl⟩

private lemma sum_fin_add_two {m : ℕ} (f : Fin (m + 2) → ℝ) :
    ∑ k : Fin (m + 2), f k = f 0 + f 1 + ∑ k : Fin m, f ⟨k.1 + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := by ext; simp
  rw [h1]
  rfl

private def padOrth (m : ℕ) (O' : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.1 < 2 then
      if i = j then 1 else 0
    else if hj : j.1 < 2 then
      0
    else
      O' ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩

private lemma padOrth_zero_left {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) (j : Fin (m + 2)) :
    padOrth m O' 0 j = if j = 0 then 1 else 0 := by
  simp [padOrth, eq_comm]

private lemma padOrth_one_left {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) (j : Fin (m + 2)) :
    padOrth m O' 1 j = if j = 1 then 1 else 0 := by
  simp [padOrth, eq_comm]

private lemma padOrth_add_two_zero {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    padOrth m O' ⟨i.1 + 2, by omega⟩ 0 = 0 := by
  have hi : ¬ (i.1 + 2 < 2) := by omega
  have h0 : (0 : Fin (m + 2)).1 < 2 := by simp
  simp only [padOrth, Matrix.of_apply, dif_neg hi, dif_pos h0]

private lemma padOrth_add_two_one {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    padOrth m O' ⟨i.1 + 2, by omega⟩ 1 = 0 := by
  have hi : ¬ (i.1 + 2 < 2) := by omega
  have h1 : (1 : Fin (m + 2)).1 < 2 := by simp
  simp only [padOrth, Matrix.of_apply, dif_neg hi, dif_pos h1]

private lemma padOrth_add_two {m : ℕ} (O' : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    padOrth m O' ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ = O' i j := by
  have hi : ¬ (i.1 + 2 < 2) := by omega
  have hj : ¬ (j.1 + 2 < 2) := by omega
  simp only [padOrth, Matrix.of_apply, dif_neg hi, dif_neg hj]
  rfl

private lemma padOrth_mem {m : ℕ} {O' : Matrix (Fin m) (Fin m) ℝ}
    (hO' : O' ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    padOrth m O' ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hO' ⊢
  ext i j
  rw [Matrix.mul_apply, sum_fin_add_two]
  rcases fin_add_two_cases i with rfl | rfl | ⟨i', rfl⟩ <;>
    rcases fin_add_two_cases j with rfl | rfl | ⟨j', rfl⟩
  · simp [padOrth_zero_left, Matrix.transpose_apply]
  · simp [padOrth_zero_left, padOrth_one_left, Matrix.transpose_apply]
  · simp [padOrth_zero_left, padOrth_add_two_zero, padOrth_add_two_one, Matrix.transpose_apply]
  · simp [padOrth_zero_left, padOrth_one_left, Matrix.transpose_apply]
  · simp [padOrth_one_left, Matrix.transpose_apply]
  · simp [padOrth_one_left, padOrth_add_two_zero, padOrth_add_two_one, Matrix.transpose_apply]
  · simp [padOrth_zero_left, padOrth_add_two_zero, padOrth_add_two_one, Matrix.transpose_apply]
  · simp [padOrth_one_left, padOrth_add_two_zero, padOrth_add_two_one, Matrix.transpose_apply]
  · simp only [padOrth_add_two_zero, padOrth_add_two_one, padOrth_add_two,
      Matrix.transpose_apply, zero_mul, add_zero, zero_add]
    have hmul : ∑ k : Fin m, O' i' k * O' j' k = (O' * O'ᵀ) i' j' := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul, hO', Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.ext_iff]
    by_cases h : i'.1 = j'.1 <;> simp [h]

private lemma exists_orth_skewBlockDiagonal :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
      ∃ O ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
        O * A * O.transpose = OMA.S_mo_92846.skewBlockDiagonal n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      intro A _
      refine ⟨1, Submonoid.one_mem _, fun _ => 0, ?_⟩
      ext i
      exact Fin.elim0 i
    | 1 =>
      intro A hA
      refine ⟨1, Submonoid.one_mem _, fun _ => 0, ?_⟩
      ext i j
      fin_cases i; fin_cases j
      have h00 : A 0 0 = -A 0 0 := by
        have := congr_fun (congr_fun hA 0) 0
        simpa [Matrix.transpose_apply] using this
      simp [OMA.S_mo_92846.skewBlockDiagonal]
      linarith
    | m + 2 =>
      intro A hA
      by_cases hAz : A = 0
      · subst hAz
        refine ⟨1, Submonoid.one_mem _, fun _ => 0, ?_⟩
        ext i j
        simp [OMA.S_mo_92846.skewBlockDiagonal]
      · obtain ⟨v₁, v₂, c, hv1, hv2, hv12, hAv1, hAv2⟩ := exists_skew_pair m A hA hAz
        obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_orth_with_first_two_rows m v₁ v₂ hv1 hv2 hv12
        let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Q * A * Qᵀ
        have hMskew : Mᵀ = -M := by
          simp [M, Matrix.transpose_mul, hA, Matrix.mul_assoc]
        have hM_entry : ∀ i j, M i j = (Q i) ⬝ᵥ (A *ᵥ (Q j)) := by
          intro i j
          simp only [M, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
          calc
            ∑ k : Fin (m + 2), (∑ l : Fin (m + 2), Q i l * A l k) * Q j k
                = ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), Q i l * A l k * Q j k := by
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
            _ = ∑ l : Fin (m + 2), ∑ k : Fin (m + 2), Q i l * (A l k * Q j k) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ l : Fin (m + 2), Q i l * ∑ k : Fin (m + 2), A l k * Q j k := by
                  refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        have hQ_orth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hQ
        have hQ_dot : ∀ i j, (Q i) ⬝ᵥ (Q j) = if i = j then 1 else 0 := by
          intro i j
          have h := congr_fun (congr_fun hQ_orth i) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h
        have hM_col0 : ∀ i, M i 0 = if i = 1 then c else 0 := by
          intro i
          rw [hM_entry, hQ0, hAv1, dotProduct_smul, ← hQ1, hQ_dot]
          split_ifs <;> simp
        have hM_col1 : ∀ i, M i 1 = if i = 0 then -c else 0 := by
          intro i
          rw [hM_entry, hQ1, hAv2, dotProduct_smul, ← hQ0, hQ_dot]
          split_ifs <;> simp
        have hM_row0 : ∀ j, M 0 j = if j = 1 then -c else 0 := by
          intro j
          have hsym : M 0 j = -M j 0 := by
            have := congr_fun (congr_fun hMskew j) 0
            simpa [Matrix.transpose_apply] using this
          rw [hsym, hM_col0]
          split_ifs <;> simp
        have hM_row1 : ∀ j, M 1 j = if j = 0 then c else 0 := by
          intro j
          have hsym : M 1 j = -M j 1 := by
            have := congr_fun (congr_fun hMskew j) 1
            simpa [Matrix.transpose_apply] using this
          rw [hsym, hM_col1]
          split_ifs <;> simp
        let A' : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.of fun i j => M ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
        have hA'skew : A'ᵀ = -A' := by
          ext i j
          have := congr_fun (congr_fun hMskew ⟨i.1 + 2, by omega⟩) ⟨j.1 + 2, by omega⟩
          simpa [A', Matrix.transpose_apply] using this
        obtain ⟨O', hO', a', hO'eq⟩ := ih m (by omega) A' hA'skew
        let P := padOrth m O'
        have hP : P ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ := padOrth_mem hO'
        let a : ℕ → ℝ := fun k => match k with | 0 => -c | k + 1 => a' k
        refine ⟨P * Q, Submonoid.mul_mem _ hP hQ, a, ?_⟩
        have hconj : (P * Q) * A * (P * Q)ᵀ = P * M * Pᵀ := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hconj]
        have hPM0 : ∀ k, (P * M) 0 k = M 0 k := by
          intro k
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [P, padOrth_zero_left]
        have hPM1 : ∀ k, (P * M) 1 k = M 1 k := by
          intro k
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [P, padOrth_one_left]
        have hPM_tail0 : ∀ i' : Fin m, (P * M) ⟨i'.1 + 2, by omega⟩ 0 = 0 := by
          intro i'
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [P, padOrth_add_two_zero, padOrth_add_two_one, hM_col0]
        have hPM_tail1 : ∀ i' : Fin m, (P * M) ⟨i'.1 + 2, by omega⟩ 1 = 0 := by
          intro i'
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [P, padOrth_add_two_zero, padOrth_add_two_one, hM_col1]
        have hPM_tail : ∀ i' j' : Fin m,
            (P * M) ⟨i'.1 + 2, by omega⟩ ⟨j'.1 + 2, by omega⟩ = (O' * A') i' j' := by
          intro i' j'
          rw [Matrix.mul_apply, sum_fin_add_two]
          simp [P, padOrth_add_two_zero, padOrth_add_two_one, padOrth_add_two, A', Matrix.mul_apply]
        ext i j
        rw [Matrix.mul_apply, sum_fin_add_two]
        rcases fin_add_two_cases i with rfl | rfl | ⟨i', rfl⟩ <;>
          rcases fin_add_two_cases j with rfl | rfl | ⟨j', rfl⟩
        · simp [hPM0, P, padOrth_zero_left, hM_row0, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal]
        · simp [hPM0, P, padOrth_one_left, hM_row0, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal, a]
        · simp [hPM0, P, padOrth_add_two_zero, padOrth_add_two_one, hM_row0,
            Matrix.transpose_apply, OMA.S_mo_92846.skewBlockDiagonal]
        · simp [hPM1, P, padOrth_zero_left, hM_row1, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal, a]
        · simp [hPM1, P, padOrth_one_left, hM_row1, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal]
        · simp [hPM1, P, padOrth_add_two_zero, padOrth_add_two_one, hM_row1,
            Matrix.transpose_apply, OMA.S_mo_92846.skewBlockDiagonal]
        · simp [hPM_tail0, hPM_tail1, P, padOrth_zero_left, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal]
        · simp [hPM_tail0, hPM_tail1, P, padOrth_one_left, Matrix.transpose_apply,
            OMA.S_mo_92846.skewBlockDiagonal]
        · simp only [hPM_tail0, hPM_tail1, hPM_tail, P, padOrth_add_two, Matrix.transpose_apply,
            zero_mul, add_zero, zero_add]
          have hmul : ∑ k : Fin m, (O' * A') i' k * O' j' k = (O' * A' * O'ᵀ) i' j' := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hmul, hO'eq]
          simp only [OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply]
          have heq1 : (i'.1 + 1 = j'.1 ∧ Even i'.1) ↔ (i'.1 + 2 + 1 = j'.1 + 2 ∧ Even (i'.1 + 2)) := by
            constructor
            · rintro ⟨h1, ⟨t, ht⟩⟩; exact ⟨by omega, ⟨t + 1, by omega⟩⟩
            · rintro ⟨h1, ⟨t, ht⟩⟩; exact ⟨by omega, ⟨t - 1, by omega⟩⟩
          have heq2 : (j'.1 + 1 = i'.1 ∧ Even j'.1) ↔ (j'.1 + 2 + 1 = i'.1 + 2 ∧ Even (j'.1 + 2)) := by
            constructor
            · rintro ⟨h1, ⟨t, ht⟩⟩; exact ⟨by omega, ⟨t + 1, by omega⟩⟩
            · rintro ⟨h1, ⟨t, ht⟩⟩; exact ⟨by omega, ⟨t - 1, by omega⟩⟩
          have hdiv_i : a ((i'.1 + 2) / 2) = a' (i'.1 / 2) := by
            have : (i'.1 + 2) / 2 = i'.1 / 2 + 1 := by omega
            rw [this]
          have hdiv_j : a ((j'.1 + 2) / 2) = a' (j'.1 / 2) := by
            have : (j'.1 + 2) / 2 = j'.1 / 2 + 1 := by omega
            rw [this]
          by_cases c1 : i'.1 + 1 = j'.1 ∧ Even i'.1
          · rw [if_pos c1, if_pos (heq1.mp c1), hdiv_i]
          · rw [if_neg c1, if_neg (fun h => c1 (heq1.mpr h))]
            by_cases c2 : j'.1 + 1 = i'.1 ∧ Even j'.1
            · rw [if_pos c2, if_pos (heq2.mp c2), hdiv_j]
            · rw [if_neg c2, if_neg (fun h => c2 (heq2.mpr h))]

private lemma flip_first_row_det {k : ℕ} :
    (Matrix.diagonal (fun i : Fin (k + 1) => if i = 0 then (-1 : ℝ) else 1)).det = -1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

private lemma flip_first_row_orth {k : ℕ} :
    Matrix.diagonal (fun i : Fin (k + 1) => if i = 0 then (-1 : ℝ) else 1) ∈
      Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> norm_num

private lemma flip_first_row_skew {k : ℕ} (a : ℕ → ℝ) :
    let D := Matrix.diagonal (fun i : Fin (k + 1) => if i = 0 then (-1 : ℝ) else 1)
    D * OMA.S_mo_92846.skewBlockDiagonal (k + 1) a * Dᵀ =
      OMA.S_mo_92846.skewBlockDiagonal (k + 1) (fun m => if m = 0 then -a 0 else a m) := by
  intro D
  ext i j
  simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · subst hi0; subst hj0; simp
  · subst hi0
    by_cases h1 : j.1 = 1
    · simp [hj0, h1]
    · simp [hj0, h1, eq_comm]
  · subst hj0
    by_cases h1 : i.1 = 1
    · simp [hi0, h1]
    · simp [hi0, h1, eq_comm]
  · simp only [hi0, hj0, ↓reduceIte, one_mul, mul_one]
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    by_cases c1 : i.1 + 1 = j.1 ∧ Even i.1
    · have hdiv : i.1 / 2 ≠ 0 := by
        rcases c1.2 with ⟨t, ht⟩; omega
      simp [c1, hdiv]
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : j.1 + 1 = i.1 ∧ Even j.1
      · have hdiv : j.1 / 2 ≠ 0 := by
          rcases c2.2 with ⟨t, ht⟩; omega
        simp [c2, hdiv]
      · rw [if_neg c2, if_neg c2]

end MO92846

theorem OMA.solution : type_of% @OMA.S_mo_92846.main := by
  intro n A hA
  obtain ⟨O, hO, a, hOeq⟩ := MO92846.exists_orth_skewBlockDiagonal n A hA
  have hO_orth : O * O.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (A := O)).mp hO
  have hdet_sq : O.det * O.det = 1 := by
    calc
      O.det * O.det = O.det * O.transpose.det := by rw [Matrix.det_transpose]
      _ = (O * O.transpose).det := by rw [← Matrix.det_mul]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hO_orth]
      _ = 1 := Matrix.det_one
  have hdet : O.det = 1 ∨ O.det = -1 := mul_self_eq_one_iff.mp hdet_sq
  rcases hdet with hdet1 | hdetm1
  · exact ⟨O, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO, hdet1⟩, a, hOeq⟩
  · cases n with
    | zero =>
      have h1 : O.det = 1 := Matrix.det_isEmpty
      linarith
    | succ k =>
      let D := Matrix.diagonal (fun i : Fin (k + 1) => if i = 0 then (-1 : ℝ) else 1)
      have hD : D ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := MO92846.flip_first_row_orth
      have hDdet : D.det = -1 := MO92846.flip_first_row_det
      refine ⟨D * O, ?_, fun m => if m = 0 then -a 0 else a m, ?_⟩
      · rw [Matrix.mem_specialOrthogonalGroup_iff]
        refine ⟨Submonoid.mul_mem _ hD hO, ?_⟩
        rw [Matrix.det_mul, hDdet, hdetm1]
        ring
      · calc
          (D * O) * A * (D * O).transpose = D * (O * A * O.transpose) * D.transpose := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = D * OMA.S_mo_92846.skewBlockDiagonal (k + 1) a * D.transpose := by rw [hOeq]
          _ = OMA.S_mo_92846.skewBlockDiagonal (k + 1) (fun m => if m = 0 then -a 0 else a m) :=
            MO92846.flip_first_row_skew a
