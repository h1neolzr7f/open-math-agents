import OMAStatements.S_mo_486801
import Mathlib

-- Problem: Given three skewforms on C^6, is there always a common three-dimensional isotropic subspace?
-- Upstream: formal-conjectures statements/mo-486801.lean (declaration OMA.S_mo_486801.main)
-- Credit: @h1neolzr7f

/-!
Elementary linear-algebra and compactness proof of MathOverflow 486801 (Buhler-Gupta-Harris
case k = 3, n = 6):
1. For a generic triple of skew-symmetric 6x6 complex matrices (A0, A1, A2) where A0 is
   invertible and the cubic Pfaffian Pf(x A0 - A1) has three distinct roots lam0, lam1, lam2,
   the kernels V_k = ker(lam_k A0 - A1) each have dimension >= 2 (since any singular 6x6
   skew-symmetric matrix has kernel dimension >= 2) and are pairwise orthogonal for A0 and A1.
2. Choosing a 2D subspace in each V_k reduces isotropy for A2 on span(v0, v1, v2) to finding
   nonzero z0, z1, z2 in C^2 with z0^T P z1 = z1^T Q z2 = z2^T R z0 = 0, solved via an
   eigenvector of (J R)(J P)(J Q).
3. All degenerate triples are handled by perturbing (A0, A1) along a line to a fixed generic
   pair (J1, J2) and taking a subsequential limit of orthonormal 3-frames in the compact
   Stiefel manifold inside (C^6)^3.
-/

namespace OMA.P486801

open Matrix Polynomial Filter Topology

private def pf4 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) (a b c d : Fin 6) : R :=
  M a b * M c d - M a c * M b d + M a d * M b c

private def pf6 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) : R :=
  M 0 1 * pf4 M 2 3 4 5
  - M 0 2 * pf4 M 1 3 4 5
  + M 0 3 * pf4 M 1 2 4 5
  - M 0 4 * pf4 M 1 2 3 5
  + M 0 5 * pf4 M 1 2 3 4

private lemma det_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have ha00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have ha01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have ha02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have ha10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have ha11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have ha12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have ha20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have ha21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have ha22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have ha30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have ha31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have ha32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hs0, hs1, hs2, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32, hv3]
  ring

private lemma det_submatrix_4 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M j i = -M i j) (a e b c d : Fin 6) :
    (M.submatrix ![a, b, c, d] ![e, b, c, d]).det = pf4 M a b c d * pf4 M e b c d := by
  rw [det_fin4]
  have r0 : (![a, b, c, d] : Fin 4 → Fin 6) 0 = a := rfl
  have r1 : (![a, b, c, d] : Fin 4 → Fin 6) 1 = b := rfl
  have r2 : (![a, b, c, d] : Fin 4 → Fin 6) 2 = c := rfl
  have r3 : (![a, b, c, d] : Fin 4 → Fin 6) 3 = d := rfl
  have c0 : (![e, b, c, d] : Fin 4 → Fin 6) 0 = e := rfl
  have c1 : (![e, b, c, d] : Fin 4 → Fin 6) 1 = b := rfl
  have c2 : (![e, b, c, d] : Fin 4 → Fin 6) 2 = c := rfl
  have c3 : (![e, b, c, d] : Fin 4 → Fin 6) 3 = d := rfl
  simp only [Matrix.submatrix_apply, r0, r1, r2, r3, c0, c1, c2, c3, hdiag, pf4]
  rw [hskew b c, hskew b d, hskew c d, hskew e b, hskew e c, hskew e d]
  ring

private lemma det_fin5_col0 {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det =
      M 0 0 * (M.submatrix (Fin.succAbove 0) Fin.succ).det
    - M 1 0 * (M.submatrix (Fin.succAbove 1) Fin.succ).det
    + M 2 0 * (M.submatrix (Fin.succAbove 2) Fin.succ).det
    - M 3 0 * (M.submatrix (Fin.succAbove 3) Fin.succ).det
    + M 4 0 * (M.submatrix (Fin.succAbove 4) Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  norm_num
  ring

private lemma det_submatrix_5 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M j i = -M i j)
    (j a b c d : Fin 6) (sgn : R)
    (hpf : sgn * pf6 M = M 0 j * pf4 M a b c d - M 0 a * pf4 M j b c d + M 0 b * pf4 M j a c d
        - M 0 c * pf4 M j a b d + M 0 d * pf4 M j a b c) :
    (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).det = - sgn * pf4 M a b c d * pf6 M := by
  rw [det_fin5_col0]
  have s0 : (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).submatrix (Fin.succAbove 0) Fin.succ =
      M.submatrix ![a, b, c, d] ![a, b, c, d] := by ext r c; fin_cases r <;> fin_cases c <;> rfl
  have s1 : (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).submatrix (Fin.succAbove 1) Fin.succ =
      M.submatrix ![j, b, c, d] ![a, b, c, d] := by ext r c; fin_cases r <;> fin_cases c <;> rfl
  have s2 : (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).submatrix (Fin.succAbove 2) Fin.succ =
      (M.submatrix ![j, a, c, d] ![b, a, c, d]).submatrix id ![1, 0, 2, 3] := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have s3 : (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).submatrix (Fin.succAbove 3) Fin.succ =
      (M.submatrix ![j, a, b, d] ![c, a, b, d]).submatrix id ![1, 2, 0, 3] := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have s4 : (M.submatrix ![j, a, b, c, d] ![0, a, b, c, d]).submatrix (Fin.succAbove 4) Fin.succ =
      (M.submatrix ![j, a, b, c] ![d, a, b, c]).submatrix id ![1, 2, 3, 0] := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have p1 : ∀ N : Matrix (Fin 4) (Fin 4) R, (N.submatrix id ![1, 0, 2, 3]).det = - N.det := by
    intro N; rw [det_fin4, det_fin4]; simp [Matrix.submatrix_apply]; ring
  have p2 : ∀ N : Matrix (Fin 4) (Fin 4) R, (N.submatrix id ![1, 2, 0, 3]).det = N.det := by
    intro N; rw [det_fin4, det_fin4]; simp [Matrix.submatrix_apply]; ring
  have p3 : ∀ N : Matrix (Fin 4) (Fin 4) R, (N.submatrix id ![1, 2, 3, 0]).det = - N.det := by
    intro N; rw [det_fin4, det_fin4]; simp [Matrix.submatrix_apply]; ring
  rw [s0, s1, s2, s3, s4, p1, p2, p3]
  rw [det_submatrix_4 M hdiag hskew, det_submatrix_4 M hdiag hskew,
      det_submatrix_4 M hdiag hskew, det_submatrix_4 M hdiag hskew,
      det_submatrix_4 M hdiag hskew]
  have q0 : (![j, a, b, c, d] : Fin 5 → Fin 6) 0 = j := rfl
  have q1 : (![j, a, b, c, d] : Fin 5 → Fin 6) 1 = a := rfl
  have q2 : (![j, a, b, c, d] : Fin 5 → Fin 6) 2 = b := rfl
  have q3 : (![j, a, b, c, d] : Fin 5 → Fin 6) 3 = c := rfl
  have q4 : (![j, a, b, c, d] : Fin 5 → Fin 6) 4 = d := rfl
  have z0 : (![0, a, b, c, d] : Fin 5 → Fin 6) 0 = 0 := rfl
  simp only [Matrix.submatrix_apply, q0, q1, q2, q3, q4, z0]
  rw [hskew 0 j, hskew 0 a, hskew 0 b, hskew 0 c, hskew 0 d]
  have hp1 : pf4 M b a c d = - pf4 M a b c d := by simp only [pf4, hskew a b]; ring
  have hp2 : pf4 M c a b d = pf4 M a b c d := by simp only [pf4, hskew a c, hskew b c]; ring
  have hp3 : pf4 M d a b c = - pf4 M a b c d := by simp only [pf4, hskew a d, hskew b d, hskew c d]; ring
  rw [hp1, hp2, hp3]
  linear_combination pf4 M a b c d * hpf

private lemma det_eq_pf6_sq {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M j i = -M i j) :
    M.det = (pf6 M) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have e1 : M.submatrix Fin.succ (Fin.succAbove 1) =
      M.submatrix ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5] := by ext r c; fin_cases r <;> fin_cases c <;> rfl
  have e2 : M.submatrix Fin.succ (Fin.succAbove 2) =
      (M.submatrix ![2, 1, 3, 4, 5] ![0, 1, 3, 4, 5]).submatrix ![1, 0, 2, 3, 4] id := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have e3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      (M.submatrix ![3, 1, 2, 4, 5] ![0, 1, 2, 4, 5]).submatrix ![1, 2, 0, 3, 4] id := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have e4 : M.submatrix Fin.succ (Fin.succAbove 4) =
      (M.submatrix ![4, 1, 2, 3, 5] ![0, 1, 2, 3, 5]).submatrix ![1, 2, 3, 0, 4] id := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have e5 : M.submatrix Fin.succ (Fin.succAbove 5) =
      (M.submatrix ![5, 1, 2, 3, 4] ![0, 1, 2, 3, 4]).submatrix ![1, 2, 3, 4, 0] id := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have r1 : ∀ N : Matrix (Fin 5) (Fin 5) R, (N.submatrix ![1, 0, 2, 3, 4] id).det = - N.det := by
    intro N
    have : (N.submatrix ![1, 0, 2, 3, 4] id) = N.submatrix (Equiv.swap (0 : Fin 5) 1) id := by
      ext r c; fin_cases r <;> rfl
    rw [this, Matrix.det_permute]; simp
  have r2 : ∀ N : Matrix (Fin 5) (Fin 5) R, (N.submatrix ![1, 2, 0, 3, 4] id).det = N.det := by
    intro N
    have : (N.submatrix ![1, 2, 0, 3, 4] id) =
        N.submatrix (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) id := by
      ext r c; fin_cases r <;> rfl
    rw [this, Matrix.det_permute]; simp
  have r3 : ∀ N : Matrix (Fin 5) (Fin 5) R, (N.submatrix ![1, 2, 3, 0, 4] id).det = - N.det := by
    intro N
    have : (N.submatrix ![1, 2, 3, 0, 4] id) =
        N.submatrix (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3) id := by
      ext r c; fin_cases r <;> rfl
    rw [this, Matrix.det_permute]; simp
  have r4 : ∀ N : Matrix (Fin 5) (Fin 5) R, (N.submatrix ![1, 2, 3, 4, 0] id).det = N.det := by
    intro N
    have : (N.submatrix ![1, 2, 3, 4, 0] id) =
        N.submatrix (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4) id := by
      ext r c; fin_cases r <;> rfl
    rw [this, Matrix.det_permute]; simp
  rw [e1, e2, e3, e4, e5, r1, r2, r3, r4]
  have d1 := det_submatrix_5 M hdiag hskew 1 2 3 4 5 1 (by simp only [pf6, pf4]; ring)
  have d2 := det_submatrix_5 M hdiag hskew 2 1 3 4 5 (-1) (by simp only [pf6, pf4, hskew 1 2]; ring)
  have d3 := det_submatrix_5 M hdiag hskew 3 1 2 4 5 1 (by simp only [pf6, pf4, hskew 1 3, hskew 2 3]; ring)
  have d4 := det_submatrix_5 M hdiag hskew 4 1 2 3 5 (-1) (by simp only [pf6, pf4, hskew 1 4, hskew 2 4, hskew 3 4]; ring)
  have d5 := det_submatrix_5 M hdiag hskew 5 1 2 3 4 1 (by simp only [pf6, pf4, hskew 1 5, hskew 2 5, hskew 3 5, hskew 4 5]; ring)
  rw [d1, d2, d3, d4, d5]
  simp only [hdiag, zero_mul, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two, pf6]
  norm_num
  ring

/-- Every singular 6x6 skew-symmetric complex matrix has kernel of dimension at least 2. -/
private lemma two_le_finrank_ker_of_skew_det_zero (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hskew : ∀ i j, M j i = -M i j) (hdet : M.det = 0) :
    2 ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hex : ∃ k : Fin 6, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨k, hvk⟩ := hex
  let M' : Matrix (Fin 5) (Fin 5) ℂ := M.submatrix k.succAbove k.succAbove
  have hM'_trans : M'ᵀ = -M' := by
    ext r c
    exact hskew (k.succAbove r) (k.succAbove c)
  have hM'_det : M'.det = 0 := by
    have h1 : M'.det = (M'ᵀ).det := (Matrix.det_transpose M').symm
    rw [hM'_trans, Matrix.det_neg, Fintype.card_fin] at h1
    norm_num at h1
    have h2 : M'.det + M'.det = 0 := by linear_combination h1
    have h3 : (2 : ℂ) * M'.det = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  obtain ⟨w', hw'_ne, hw'_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM'_det
  let w : Fin 6 → ℂ := k.insertNth 0 w'
  have hwk : w k = 0 := by simp [w]
  have hw_succ : ∀ j : Fin 5, w (k.succAbove j) = w' j := by intro j; simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hw'_ne
    funext j
    have := congr_fun h0 (k.succAbove j)
    simpa [hw_succ] using this
  have hw_other : ∀ j : Fin 5, (M.mulVec w) (k.succAbove j) = 0 := by
    intro j
    change ∑ c : Fin 6, M (k.succAbove j) c * w c = 0
    rw [Fin.sum_univ_succAbove _ k]
    simp only [hwk, mul_zero, zero_add, hw_succ]
    exact congr_fun hw'_ker j
  have hw_k : (M.mulVec w) k = 0 := by
    have hsum1 : ∑ r : Fin 6, v r * (M.mulVec w) r = v k * (M.mulVec w) k := by
      rw [Fin.sum_univ_succAbove _ k]
      simp [hw_other]
    have hsum2 : ∑ r : Fin 6, v r * (M.mulVec w) r = 0 := by
      calc ∑ r : Fin 6, v r * (M.mulVec w) r
          = ∑ r : Fin 6, ∑ c : Fin 6, v r * (M r c * w c) := by
              congr 1; ext r; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ c : Fin 6, ∑ r : Fin 6, v r * (M r c * w c) := Finset.sum_comm
        _ = ∑ c : Fin 6, w c * (-(M.mulVec v) c) := by
              congr 1; ext c
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
              congr 1; ext r
              rw [hskew r c]; ring
        _ = 0 := by simp [hv_ker]
    rw [hsum1] at hsum2
    exact (mul_eq_zero.mp hsum2).resolve_left hvk
  have hw_ker : M.mulVec w = 0 := by
    funext i
    by_cases hi : i = k
    · simpa [hi] using hw_k
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hw_other j
  let f : Fin 2 → LinearMap.ker M.mulVecLin :=
    ![⟨v, LinearMap.mem_ker.mpr hv_ker⟩, ⟨w, LinearMap.mem_ker.mpr hw_ker⟩]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : g 0 • v + g 1 • w = 0 := by
      have := congr_arg Subtype.val hg
      simpa [f, Fin.sum_univ_two] using this
    have hg0 : g 0 = 0 := by
      have hk := congr_fun hval k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwk, mul_zero, add_zero, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_right hvk
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hval
      exact (smul_eq_zero.mp hval).resolve_right hw_ne
    intro i; fin_cases i <;> assumption
  simpa using hli.fintype_card_le_finrank

/-- Explicit 2x2 skew matrix J. -/
private def J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private lemma exists_ortho_2 (u : Fin 2 → ℂ) :
    ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ dotProduct z u = 0 := by
  by_cases hu : u = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h; have := congr_fun h 0; norm_num at this
    · simp [hu]
  · refine ⟨J2.mulVec u, ?_, ?_⟩
    · intro h
      apply hu
      funext i
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp only [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add, neg_mul, add_zero, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact neg_eq_zero.mp h1
      · exact h0
    · simp only [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

private lemma exists_eigenvector_2 (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (z : Fin 2 → ℂ) (μ : ℂ), z ≠ 0 ∧ T.mulVec z = μ • z := by
  let p : Polynomial ℂ :=
    X ^ 2 - C (T 0 0 + T 1 1) * X + C (T 0 0 * T 1 1 - T 0 1 * T 1 0)
  have hdeg : p.degree ≠ 0 := by
    have h2 : p.natDegree = 2 := by
      have hsub : (X ^ 2 - C (T 0 0 + T 1 1) * X : Polynomial ℂ).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · calc (C (T 0 0 + T 1 1) * X : Polynomial ℂ).natDegree
              ≤ (C (T 0 0 + T 1 1) : Polynomial ℂ).natDegree + (X : Polynomial ℂ).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
            _ < (X ^ 2 : Polynomial ℂ).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hsub
      · rw [hsub, Polynomial.natDegree_C]; decide
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at h2), h2]
    decide
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p hdeg
  have hdet : (T - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, sub_zero]
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hμ
    linear_combination hμ
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨z, μ, hz_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz_ker
  exact hz_ker

/-- Key 2x2 cyclic orthogonality lemma. -/
private lemma exists_isotropic_2x2_triple (P Q R : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ z0 z1 z2 : Fin 2 → ℂ, z0 ≠ 0 ∧ z1 ≠ 0 ∧ z2 ≠ 0 ∧
      dotProduct z0 (P.mulVec z1) = 0 ∧
      dotProduct z1 (Q.mulVec z2) = 0 ∧
      dotProduct z2 (R.mulVec z0) = 0 := by
  have hJ_ne : ∀ u : Fin 2 → ℂ, u ≠ 0 → J2.mulVec u ≠ 0 := by
    intro u hu h0
    apply hu; funext i
    have a0 := congr_fun h0 0; have a1 := congr_fun h0 1
    simp only [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add, neg_mul, add_zero, Pi.zero_apply] at a0 a1
    fin_cases i
    · exact neg_eq_zero.mp a1
    · exact a0
  have hJ_ortho : ∀ u : Fin 2 → ℂ, dotProduct (J2.mulVec u) u = 0 := by
    intro u
    simp only [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hJ_sq : J2 * J2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J2, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨z2, μ, hz2_ne, hz2_eig⟩ := exists_eigenvector_2 ((J2 * R) * (J2 * P) * (J2 * Q))
  by_cases hQ : Q.mulVec z2 = 0
  · obtain ⟨z0, hz0_ne, hz0_R⟩ := exists_ortho_2 (Rᵀ.mulVec z2)
    have hR0 : dotProduct z2 (R.mulVec z0) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hz0_R
    obtain ⟨z1, hz1_ne, hz1_P⟩ := exists_ortho_2 (Pᵀ.mulVec z0)
    have hP0 : dotProduct z0 (P.mulVec z1) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      exact hz1_P
    exact ⟨z0, z1, z2, hz0_ne, hz1_ne, hz2_ne, hP0, by simp [hQ], hR0⟩
  · let z1 : Fin 2 → ℂ := J2.mulVec (Q.mulVec z2)
    have hz1_ne : z1 ≠ 0 := hJ_ne _ hQ
    have hQ0 : dotProduct z1 (Q.mulVec z2) = 0 := hJ_ortho _
    by_cases hP : P.mulVec z1 = 0
    · obtain ⟨z0, hz0_ne, hz0_R⟩ := exists_ortho_2 (Rᵀ.mulVec z2)
      have hR0 : dotProduct z2 (R.mulVec z0) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        exact hz0_R
      exact ⟨z0, z1, z2, hz0_ne, hz1_ne, hz2_ne, by simp [hP], hQ0, hR0⟩
    · let z0 : Fin 2 → ℂ := J2.mulVec (P.mulVec z1)
      have hz0_ne : z0 ≠ 0 := hJ_ne _ hP
      have hP0 : dotProduct z0 (P.mulVec z1) = 0 := hJ_ortho _
      have hJR : J2.mulVec (R.mulVec z0) = μ • z2 := by
        have step1 : J2.mulVec (R.mulVec z0) = (J2 * R).mulVec z0 := Matrix.mulVec_mulVec z0 J2 R
        have step2 : z0 = (J2 * P).mulVec z1 := Matrix.mulVec_mulVec z1 J2 P
        have step3 : z1 = (J2 * Q).mulVec z2 := Matrix.mulVec_mulVec z2 J2 Q
        rw [step1, step2, step3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hz2_eig
      have hRz0 : R.mulVec z0 = (-μ) • J2.mulVec z2 := by
        have h1 : J2.mulVec (J2.mulVec (R.mulVec z0)) = J2.mulVec (μ • z2) :=
          congr_arg J2.mulVec hJR
        rw [Matrix.mulVec_mulVec, hJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul] at h1
        have h2 := congr_arg Neg.neg h1
        simpa [neg_smul] using h2
      have hR0 : dotProduct z2 (R.mulVec z0) = 0 := by
        rw [hRz0, dotProduct_smul, smul_eq_mul, dotProduct_comm, hJ_ortho, mul_zero]
      exact ⟨z0, z1, z2, hz0_ne, hz1_ne, hz2_ne, hP0, hQ0, hR0⟩

private def cubicDisc {R : Type*} [CommRing R] (c3 c2 c1 c0 : R) : R :=
  c2 ^ 2 * c1 ^ 2 - 4 * c3 * c1 ^ 3 - 4 * c2 ^ 3 * c0 - 27 * c3 ^ 2 * c0 ^ 2 +
    18 * c3 * c2 * c1 * c0

private lemma cubic_three_distinct_roots (c3 c2 c1 c0 : ℂ) (hc3 : c3 ≠ 0)
    (hdisc : cubicDisc c3 c2 c1 c0 ≠ 0) :
    ∃ r : Fin 3 → ℂ, Function.Injective r ∧
      ∀ k, c3 * (r k) ^ 3 + c2 * (r k) ^ 2 + c1 * (r k) + c0 = 0 := by
  let p : Polynomial ℂ := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hp_deg : p.natDegree = 3 := by
    have h1 : (C c3 * X ^ 3 : Polynomial ℂ).natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul hc3, Polynomial.natDegree_X_pow]
    have a2 : (C c2 * X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by
      calc (C c2 * X ^ 2 : Polynomial ℂ).natDegree
          ≤ (C c2 : Polynomial ℂ).natDegree + (X ^ 2 : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 2 := by simp
    have a1 : (C c1 * X : Polynomial ℂ).natDegree ≤ 1 := by
      calc (C c1 * X : Polynomial ℂ).natDegree
          ≤ (C c1 : Polynomial ℂ).natDegree + (X : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have a0 : (C c0 : Polynomial ℂ).natDegree ≤ 0 := by simp
    have h2 : (C c2 * X ^ 2 + C c1 * X + C c0 : Polynomial ℂ).natDegree ≤ 2 := by
      have h21 : (C c2 * X ^ 2 + C c1 * X : Polynomial ℂ).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le a2 (by omega))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h21 (by omega))
    have heq : p = C c3 * X ^ 3 + (C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_ne : p ≠ 0 := by intro h; simp [h] at hp_deg
  -- Extract 3 roots directly using IsAlgClosed.exists_root
  have hdeg_p : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne, hp_deg]; decide
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_root p hdeg_p
  obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
  have hq1_ne : q1 ≠ 0 := fun h => hp_ne (by simp [hq1, h])
  have hq1_deg : q1.natDegree = 2 := by
    have := congr_arg Polynomial.natDegree hq1
    rw [hp_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r0) hq1_ne,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hdeg_q1 : q1.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq1_ne, hq1_deg]; decide
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root q1 hdeg_q1
  obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hq2_ne : q2 ≠ 0 := fun h => hq1_ne (by simp [hq2, h])
  have hq2_deg : q2.natDegree = 1 := by
    have := congr_arg Polynomial.natDegree hq2
    rw [hq1_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r1) hq2_ne,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hdeg_q2 : q2.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq2_ne, hq2_deg]; decide
  obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_root q2 hdeg_q2
  obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hr2
  have hq3_ne : q3 ≠ 0 := fun h => hq2_ne (by simp [hq3, h])
  have hq3_deg : q3.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hq3
    rw [hq2_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r2) hq3_ne,
      Polynomial.natDegree_X_sub_C] at this
    omega
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hq3_deg
  have hp_fac_a : p = C a * (X - C r0) * (X - C r1) * (X - C r2) := by
    rw [hq1, hq2, hq3, ← ha]; ring
  have hev_a : ∀ x : ℂ, c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 =
      a * (x - r0) * (x - r1) * (x - r2) := by
    intro x
    have := congr_arg (fun q => q.eval x) hp_fac_a
    simpa [p, mul_assoc] using this
  have ha_eq : a = c3 := by
    have e0 := hev_a 0; have e1 := hev_a 1; have em1 := hev_a (-1); have e2 := hev_a 2
    linear_combination -(e2 - 3 * e1 + 3 * e0 - em1) / 6
  have hev : ∀ x : ℂ, c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 =
      c3 * (x - r0) * (x - r1) * (x - r2) := by
    intro x; have h := hev_a x; rwa [ha_eq] at h
  have h0 := hev 0
  have h1 := hev 1
  have hm1 := hev (-1)
  have hc0_eq : c0 = -c3 * r0 * r1 * r2 := by linear_combination h0
  have hc2_eq : c2 = -c3 * (r0 + r1 + r2) := by linear_combination (h1 + hm1 - 2 * h0) / 2
  have hc1_eq : c1 = c3 * (r0 * r1 + r1 * r2 + r2 * r0) := by linear_combination (h1 - hm1) / 2
  have hdisc_fac : cubicDisc c3 c2 c1 c0 =
      c3 ^ 4 * (r0 - r1) ^ 2 * (r1 - r2) ^ 2 * (r2 - r0) ^ 2 := by
    rw [hc2_eq, hc1_eq, hc0_eq]
    simp only [cubicDisc]
    ring
  rw [hdisc_fac] at hdisc
  have h01 : r0 ≠ r1 := by intro h; apply hdisc; simp [h]
  have h12 : r1 ≠ r2 := by intro h; apply hdisc; simp [h]
  have h20 : r2 ≠ r0 := by intro h; apply hdisc; simp [h]
  refine ⟨![r0, r1, r2], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro k
    fin_cases k <;> simp [hev]

private lemma dot_bilin_2 (M : Matrix (Fin 6) (Fin 6) ℂ)
    (u0 u1 w0 w1 : Fin 6 → ℂ) (a b c d : ℂ) :
    dotProduct (a • u0 + b • u1) (M.mulVec (c • w0 + d • w1)) =
      a * (c * dotProduct u0 (M.mulVec w0) + d * dotProduct u0 (M.mulVec w1)) +
      b * (c * dotProduct u1 (M.mulVec w0) + d * dotProduct u1 (M.mulVec w1)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Generic case: A0 invertible and Pf(x A0 - A1) has 3 distinct roots. -/
private lemma generic_isotropic (A0 A1 A2 : Matrix (Fin 6) (Fin 6) ℂ)
    (h0 : ∀ i j, A0 j i = -A0 i j)
    (h1 : ∀ i j, A1 j i = -A1 i j)
    (h2 : ∀ i j, A2 j i = -A2 i j)
    (hdet0 : A0.det ≠ 0)
    (lam : Fin 3 → ℂ) (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ k, pf6 (lam k • A0 - A1) = 0) :
    ∃ v : Fin 3 → (Fin 6 → ℂ), LinearIndependent ℂ v ∧
      ∀ a b : Fin 3,
        dotProduct (v a) (A0.mulVec (v b)) = 0 ∧
        dotProduct (v a) (A1.mulVec (v b)) = 0 ∧
        dotProduct (v a) (A2.mulVec (v b)) = 0 := by
  have hdiag_of_skew : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ), (∀ i j, M j i = -M i j) → ∀ i, M i i = 0 := by
    intro M hM i
    have := hM i i
    have hsum : (2 : ℂ) * M i i = 0 := by linear_combination this
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hV_dim : ∀ k : Fin 3, 2 ≤ Module.finrank ℂ (LinearMap.ker (lam k • A0 - A1).mulVecLin) := by
    intro k
    have hsk : ∀ i j, (lam k • A0 - A1) j i = -(lam k • A0 - A1) i j := by
      intro i j; simp [h0 i j, h1 i j]; ring
    have hd : (lam k • A0 - A1).det = 0 := by
      rw [det_eq_pf6_sq _ (hdiag_of_skew _ hsk) hsk, hlam_root k]; simp
    exact two_le_finrank_ker_of_skew_det_zero _ hsk hd
  have hex_pair : ∀ k : Fin 3, ∃ e0 e1 : Fin 6 → ℂ,
      (lam k • A0 - A1).mulVec e0 = 0 ∧ (lam k • A0 - A1).mulVec e1 = 0 ∧
      LinearIndependent ℂ ![e0, e1] := by
    intro k
    let V := LinearMap.ker (lam k • A0 - A1).mulVecLin
    let b := Module.finBasis ℂ V
    have hdim : 2 ≤ Module.finrank ℂ V := hV_dim k
    let idx0 : Fin (Module.finrank ℂ V) := ⟨0, by omega⟩
    let idx1 : Fin (Module.finrank ℂ V) := ⟨1, by omega⟩
    refine ⟨(b idx0).val, (b idx1).val, LinearMap.mem_ker.mp (b idx0).prop,
      LinearMap.mem_ker.mp (b idx1).prop, ?_⟩
    have hli_sub : LinearIndependent ℂ (b ∘ ![idx0, idx1]) := by
      have hinj : Function.Injective ![idx0, idx1] := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [idx0, idx1, Fin.ext_iff] at hij ⊢
      exact b.linearIndependent.comp ![idx0, idx1] hinj
    have hcomp : ![(b idx0).val, (b idx1).val] = V.subtype ∘ (b ∘ ![idx0, idx1]) := by
      ext i j; fin_cases i <;> rfl
    rw [hcomp]
    exact hli_sub.map' V.subtype (Submodule.ker_subtype V)
  choose e0 e1 he0 he1 hli_e using hex_pair
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
    dotProduct (![e0 0, e1 0] a) (A2.mulVec (![e0 1, e1 1] b))
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
    dotProduct (![e0 1, e1 1] a) (A2.mulVec (![e0 2, e1 2] b))
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
    dotProduct (![e0 2, e1 2] a) (A2.mulVec (![e0 0, e1 0] b))
  obtain ⟨z0, z1, z2, hz0, hz1, hz2, hP0, hQ0, hR0⟩ := exists_isotropic_2x2_triple P Q R
  let z : Fin 3 → (Fin 2 → ℂ) := ![z0, z1, z2]
  let v : Fin 3 → (Fin 6 → ℂ) := fun k => z k 0 • e0 k + z k 1 • e1 k
  have hv_ne : ∀ k : Fin 3, v k ≠ 0 := by
    intro k hv0
    have hli := (Fintype.linearIndependent_iff.mp (hli_e k)) (z k)
      (by simpa [v, Fin.sum_univ_two] using hv0)
    have hzk0 : z k = 0 := funext hli
    fin_cases k
    · exact hz0 hzk0
    · exact hz1 hzk0
    · exact hz2 hzk0
  have hv_ker : ∀ k : Fin 3, A1.mulVec (v k) = lam k • A0.mulVec (v k) := by
    intro k
    have hcomb : (lam k • A0 - A1).mulVec (v k) = 0 := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, he0 k, he1 k, smul_zero, add_zero]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hcomb
    exact hcomb.symm
  have hskew_dot : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ), (∀ i j, M j i = -M i j) →
      ∀ x y : Fin 6 → ℂ, dotProduct x (M.mulVec y) = - dotProduct y (M.mulVec x) := by
    intro M hM x y
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j
    rw [hM i j]; ring
  have hskew_self : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ), (∀ i j, M j i = -M i j) →
      ∀ x : Fin 6 → ℂ, dotProduct x (M.mulVec x) = 0 := by
    intro M hM x
    have hs := hskew_dot M hM x x
    have h2 : (2 : ℂ) * dotProduct x (M.mulVec x) = 0 := by linear_combination hs
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hA0_iso : ∀ a b : Fin 3, dotProduct (v a) (A0.mulVec (v b)) = 0 := by
    intro a b
    by_cases hab : a = b
    · rw [hab]; exact hskew_self A0 h0 (v b)
    · have h1ab : dotProduct (v a) (A1.mulVec (v b)) = lam b * dotProduct (v a) (A0.mulVec (v b)) := by
        rw [hv_ker b, dotProduct_smul, smul_eq_mul]
      have h2ab : dotProduct (v a) (A1.mulVec (v b)) = lam a * dotProduct (v a) (A0.mulVec (v b)) := by
        rw [hskew_dot A1 h1, hv_ker a, dotProduct_smul, smul_eq_mul, hskew_dot A0 h0]
        ring
      have hdiff : (lam a - lam b) * dotProduct (v a) (A0.mulVec (v b)) = 0 := by
        linear_combination h1ab - h2ab
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun h => hab (hlam_inj h)))
  have hA1_iso : ∀ a b : Fin 3, dotProduct (v a) (A1.mulVec (v b)) = 0 := by
    intro a b
    rw [hv_ker b, dotProduct_smul, smul_eq_mul, hA0_iso a b, mul_zero]
  have hA2_01 : dotProduct (v 0) (A2.mulVec (v 1)) = 0 := by
    change dotProduct (z0 0 • e0 0 + z0 1 • e1 0) (A2.mulVec (z1 0 • e0 1 + z1 1 • e1 1)) = 0
    rw [dot_bilin_2]
    simpa [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using hP0
  have hA2_12 : dotProduct (v 1) (A2.mulVec (v 2)) = 0 := by
    change dotProduct (z1 0 • e0 1 + z1 1 • e1 1) (A2.mulVec (z2 0 • e0 2 + z2 1 • e1 2)) = 0
    rw [dot_bilin_2]
    simpa [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using hQ0
  have hA2_20 : dotProduct (v 2) (A2.mulVec (v 0)) = 0 := by
    change dotProduct (z2 0 • e0 2 + z2 1 • e1 2) (A2.mulVec (z0 0 • e0 0 + z0 1 • e1 0)) = 0
    rw [dot_bilin_2]
    simpa [R, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using hR0
  have hA2_iso : ∀ a b : Fin 3, dotProduct (v a) (A2.mulVec (v b)) = 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact hskew_self A2 h2 (v 0)
    · exact hA2_01
    · change dotProduct (v 0) (A2.mulVec (v 2)) = 0; rw [hskew_dot A2 h2, hA2_20, neg_zero]
    · change dotProduct (v 1) (A2.mulVec (v 0)) = 0; rw [hskew_dot A2 h2, hA2_01, neg_zero]
    · exact hskew_self A2 h2 (v 1)
    · exact hA2_12
    · exact hA2_20
    · change dotProduct (v 2) (A2.mulVec (v 1)) = 0; rw [hskew_dot A2 h2, hA2_12, neg_zero]
    · exact hskew_self A2 h2 (v 2)
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let y : Fin 3 → (Fin 6 → ℂ) := fun k => A0.mulVec (v k)
    have hinv : A0⁻¹ * A0 = 1 := Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr hdet0)
    have hy_ne : ∀ k : Fin 3, y k ≠ 0 := by
      intro k hyk
      have : v k = 0 := by
        calc v k = (1 : Matrix (Fin 6) (Fin 6) ℂ).mulVec (v k) := (Matrix.one_mulVec _).symm
          _ = (A0⁻¹ * A0).mulVec (v k) := by rw [hinv]
          _ = A0⁻¹.mulVec (y k) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by simp [hyk]
      exact hv_ne k this
    have hM_eig : ∀ k : Fin 3, (A1 * A0⁻¹).mulVec (y k) = lam k • y k := by
      intro k
      calc (A1 * A0⁻¹).mulVec (y k)
          = ((A1 * A0⁻¹) * A0).mulVec (v k) := Matrix.mulVec_mulVec _ _ _
        _ = (A1 * (A0⁻¹ * A0)).mulVec (v k) := by rw [Matrix.mul_assoc]
        _ = A1.mulVec (v k) := by rw [hinv, Matrix.mul_one]
        _ = lam k • y k := hv_ker k
    have heq0 : c 0 • y 0 + c 1 • y 1 + c 2 • y 2 = 0 := by
      have h := congr_arg A0.mulVec hc
      simp only [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at h
      exact h
    have heq1 : (c 0 * lam 0) • y 0 + (c 1 * lam 1) • y 1 + (c 2 * lam 2) • y 2 = 0 := by
      have h := congr_arg (A1 * A0⁻¹).mulVec heq0
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hM_eig, smul_smul, Matrix.mulVec_zero] at h
      exact h
    have heq2 : (c 0 * lam 0 ^ 2) • y 0 + (c 1 * lam 1 ^ 2) • y 1 + (c 2 * lam 2 ^ 2) • y 2 = 0 := by
      have h := congr_arg (A1 * A0⁻¹).mulVec heq1
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hM_eig, smul_smul, Matrix.mulVec_zero] at h
      have hs : ∀ a b : ℂ, a * b * b = a * b ^ 2 := fun a b => by ring
      simpa only [hs] using h
    have h01 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have h02 : lam 0 - lam 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have h12 : lam 1 - lam 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have h10 : lam 1 - lam 0 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have h20 : lam 2 - lam 0 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have h21 : lam 2 - lam 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hlam_inj h; contradiction)
    have hex_nz : ∀ k : Fin 3, ∃ r : Fin 6, y k r ≠ 0 := by
      intro k; by_contra hall; push Not at hall; exact hy_ne k (funext hall)
    intro k
    fin_cases k
    · obtain ⟨r, hr⟩ := hex_nz 0
      have e0r := congr_fun heq0 r; have e1r := congr_fun heq1 r; have e2r := congr_fun heq2 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0r e1r e2r
      have hprod : c 0 * ((lam 0 - lam 1) * (lam 0 - lam 2) * y 0 r) = 0 := by
        linear_combination lam 1 * lam 2 * e0r - (lam 1 + lam 2) * e1r + e2r
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (mul_ne_zero h01 h02) hr)
    · obtain ⟨r, hr⟩ := hex_nz 1
      have e0r := congr_fun heq0 r; have e1r := congr_fun heq1 r; have e2r := congr_fun heq2 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0r e1r e2r
      have hprod : c 1 * ((lam 1 - lam 0) * (lam 1 - lam 2) * y 1 r) = 0 := by
        linear_combination lam 0 * lam 2 * e0r - (lam 0 + lam 2) * e1r + e2r
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (mul_ne_zero h10 h12) hr)
    · obtain ⟨r, hr⟩ := hex_nz 2
      have e0r := congr_fun heq0 r; have e1r := congr_fun heq1 r; have e2r := congr_fun heq2 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0r e1r e2r
      have hprod : c 2 * ((lam 2 - lam 0) * (lam 2 - lam 1) * y 2 r) = 0 := by
        linear_combination lam 0 * lam 1 * e0r - (lam 0 + lam 1) * e1r + e2r
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (mul_ne_zero h20 h21) hr)
  exact ⟨v, hv_li, fun a b => ⟨hA0_iso a b, hA1_iso a b, hA2_iso a b⟩⟩

/-- Fixed generic skew-symmetric matrices J1_6 and J2_6. -/
private def J1_6 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 | 1, 0 => -1
    | 2, 3 => 1 | 3, 2 => -1
    | 4, 5 => 1 | 5, 4 => -1
    | _, _ => 0

private def J2_6 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 | 1, 0 => -1
    | 2, 3 => 2 | 3, 2 => -2
    | 4, 5 => 3 | 5, 4 => -3
    | _, _ => 0

private lemma J1_6_skew : ∀ i j, J1_6 j i = -J1_6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [J1_6]

private lemma J2_6_skew : ∀ i j, J2_6 j i = -J2_6 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [J2_6]

private lemma pf6_J1_6 : pf6 J1_6 = 1 := by
  simp [pf6, pf4, J1_6]

private lemma pf6_x_J1_sub_J2 (x : ℂ) : pf6 (x • J1_6 - J2_6) = (x - 1) * (x - 2) * (x - 3) := by
  simp only [pf6, pf4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J1_6, J2_6,
    Matrix.of_apply]
  norm_num
  ring

private lemma pf6_linear_cubic (A B : Matrix (Fin 6) (Fin 6) ℂ) :
    let f0 := pf6 ((0 : ℂ) • A - B)
    let f1 := pf6 ((1 : ℂ) • A - B)
    let fm1 := pf6 ((-1 : ℂ) • A - B)
    let f2 := pf6 ((2 : ℂ) • A - B)
    let c3 := (f2 - 3 * f1 + 3 * f0 - fm1) / 6
    let c2 := (f1 + fm1 - 2 * f0) / 2
    let c1 := (f1 - fm1) / 2 - c3
    let c0 := f0
    ∀ x : ℂ, pf6 (x • A - B) = c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
  intro f0 f1 fm1 f2 c3 c2 c1 c0 x
  simp only [f0, f1, fm1, f2, c3, c2, c1, c0, pf6, pf4, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Existence of arbitrarily small real perturbations s -> 0 making (A0(s), A1(s)) generic. -/
private lemma exists_generic_seq (A0 A1 : Matrix (Fin 6) (Fin 6) ℂ)
    (h0 : ∀ i j, A0 j i = -A0 i j) (h1 : ∀ i j, A1 j i = -A1 i j) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      ∀ n : ℕ,
        let A0s := ((1 - (s n : ℂ)) • A0 + (s n : ℂ) • J1_6)
        let A1s := ((1 - (s n : ℂ)) • A1 + (s n : ℂ) • J2_6)
        A0s.det ≠ 0 ∧
        ∃ lam : Fin 3 → ℂ, Function.Injective lam ∧ ∀ k, pf6 (lam k • A0s - A1s) = 0 := by
  let A0p : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    Matrix.of fun i j => (1 - X) * C (A0 i j) + X * C (J1_6 i j)
  let A1p : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    Matrix.of fun i j => (1 - X) * C (A1 i j) + X * C (J2_6 i j)
  have heval_A0 : ∀ t : ℂ, A0p.map (Polynomial.evalRingHom t) = (1 - t) • A0 + t • J1_6 := by
    intro t; ext i j; simp [A0p]; ring
  have heval_A1 : ∀ t : ℂ, A1p.map (Polynomial.evalRingHom t) = (1 - t) • A1 + t • J2_6 := by
    intro t; ext i j; simp [A1p]; ring
  have hpf_map : ∀ (M : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) (t : ℂ),
      (pf6 M).eval t = pf6 (M.map (Polynomial.evalRingHom t)) := by
    intro M t; simp [pf6, pf4]
  let P0 : Polynomial ℂ := pf6 A0p
  let f0p : Polynomial ℂ := pf6 ((C (0 : ℂ) : Polynomial ℂ) • A0p - A1p)
  let f1p : Polynomial ℂ := pf6 ((C (1 : ℂ) : Polynomial ℂ) • A0p - A1p)
  let fm1p : Polynomial ℂ := pf6 ((C (-1 : ℂ) : Polynomial ℂ) • A0p - A1p)
  let f2p : Polynomial ℂ := pf6 ((C (2 : ℂ) : Polynomial ℂ) • A0p - A1p)
  let c3p : Polynomial ℂ := C (6 : ℂ)⁻¹ * (f2p - 3 * f1p + 3 * f0p - fm1p)
  let c2p : Polynomial ℂ := C (2 : ℂ)⁻¹ * (f1p + fm1p - 2 * f0p)
  let c1p : Polynomial ℂ := C (2 : ℂ)⁻¹ * (f1p - fm1p) - c3p
  let c0p : Polynomial ℂ := f0p
  let Qp : Polynomial ℂ := P0 * c3p * cubicDisc c3p c2p c1p c0p
  have hP0_1 : P0.eval 1 = 1 := by
    rw [hpf_map, heval_A0]; simp [pf6_J1_6]
  have hf_eval : ∀ (k : ℂ) (t : ℂ),
      (pf6 ((C k : Polynomial ℂ) • A0p - A1p)).eval t =
        pf6 (k • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := by
    intro k t
    rw [hpf_map]
    congr 1; ext i j; simp [A0p, A1p]; ring
  have hA0_at1 : (1 - (1 : ℂ)) • A0 + (1 : ℂ) • J1_6 = J1_6 := by simp
  have hA1_at1 : (1 - (1 : ℂ)) • A1 + (1 : ℂ) • J2_6 = J2_6 := by simp
  have hf0_1 : f0p.eval 1 = -6 := by
    rw [show f0p = pf6 ((C (0 : ℂ) : Polynomial ℂ) • A0p - A1p) from rfl, hf_eval 0 1,
      hA0_at1, hA1_at1, pf6_x_J1_sub_J2]
    norm_num
  have hf1_1 : f1p.eval 1 = 0 := by
    rw [show f1p = pf6 ((C (1 : ℂ) : Polynomial ℂ) • A0p - A1p) from rfl, hf_eval 1 1,
      hA0_at1, hA1_at1, pf6_x_J1_sub_J2]
    norm_num
  have hfm1_1 : fm1p.eval 1 = -24 := by
    rw [show fm1p = pf6 ((C (-1 : ℂ) : Polynomial ℂ) • A0p - A1p) from rfl, hf_eval (-1) 1,
      hA0_at1, hA1_at1, pf6_x_J1_sub_J2]
    norm_num
  have hf2_1 : f2p.eval 1 = 0 := by
    rw [show f2p = pf6 ((C (2 : ℂ) : Polynomial ℂ) • A0p - A1p) from rfl, hf_eval 2 1,
      hA0_at1, hA1_at1, pf6_x_J1_sub_J2]
    norm_num
  have hQp_1 : Qp.eval 1 ≠ 0 := by
    have hc3_1 : c3p.eval 1 = 1 := by simp [c3p, hf0_1, hf1_1, hfm1_1, hf2_1]; norm_num
    have hc2_1 : c2p.eval 1 = -6 := by simp [c2p, hf0_1, hf1_1, hfm1_1]; norm_num
    have hc1_1 : c1p.eval 1 = 11 := by simp [c1p, hf1_1, hfm1_1, hc3_1]; norm_num
    have hc0_1 : c0p.eval 1 = -6 := by simp [c0p, hf0_1]
    have hdisc_1 : (cubicDisc c3p c2p c1p c0p).eval 1 = 4 := by
      simp only [cubicDisc, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_ofNat, hc3_1, hc2_1, hc1_1, hc0_1]
      norm_num
    simp only [Qp, Polynomial.eval_mul, hP0_1, hc3_1, hdisc_1]
    norm_num
  have hQp_ne : Qp ≠ 0 := fun h => hQp_1 (by simp [h])
  let g : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hg_inj : Function.Injective (fun k : ℕ => (g k : ℂ)) := by
    intro a b hab
    have h1 : g a = g b := Complex.ofReal_injective hab
    have h2 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := inv_injective h1
    exact Nat.succ_injective (Nat.cast_injective h2)
  have hex_N : ∃ N : ℕ, ∀ n : ℕ, Qp.eval (g (n + N) : ℂ) ≠ 0 := by
    have hfin : {k : ℕ | Qp.eval (g k : ℂ) = 0}.Finite := by
      refine (Qp.roots.toFinset.finite_toSet.preimage hg_inj.injOn).subset fun k hk => ?_
      change (g k : ℂ) ∈ (Qp.roots.toFinset : Set ℂ)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQp_ne, Polynomial.IsRoot.def]
      exact hk
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine ⟨M + 1, fun n hroot => ?_⟩
    have hle : n + (M + 1) ≤ M := hM hroot
    omega
  obtain ⟨N, hN⟩ := hex_N
  refine ⟨fun n => g (n + N), ?_, ?_⟩
  · have hshift : Tendsto (fun n : ℕ => ((n + N + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge b
      exact ⟨m, fun n hn => le_trans hm (by exact_mod_cast (by omega : m ≤ n + N + 1))⟩
    exact tendsto_inv_atTop_zero.comp hshift
  · intro n
    dsimp only
    let t : ℂ := (g (n + N) : ℂ)
    change ((1 - t) • A0 + t • J1_6).det ≠ 0 ∧
      ∃ lam : Fin 3 → ℂ, Function.Injective lam ∧
        ∀ k, pf6 (lam k • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) = 0
    have hqt : Qp.eval t ≠ 0 := hN n
    simp only [Qp, Polynomial.eval_mul] at hqt
    have hP0_t : P0.eval t ≠ 0 := fun h => hqt (by simp [h])
    have hc3_t : c3p.eval t ≠ 0 := fun h => hqt (by simp [h])
    have hdisc_t : (cubicDisc c3p c2p c1p c0p).eval t ≠ 0 := fun h => hqt (by simp [h])
    have hA0_det : ((1 - t) • A0 + t • J1_6).det ≠ 0 := by
      have hsk : ∀ i j, ((1 - t) • A0 + t • J1_6) j i = -((1 - t) • A0 + t • J1_6) i j := by
        intro i j; simp [h0 i j, J1_6_skew i j]; ring
      have hdg : ∀ i, ((1 - t) • A0 + t • J1_6) i i = 0 := by
        intro i; have := hsk i i
        have h2 : (2 : ℂ) * ((1 - t) • A0 + t • J1_6) i i = 0 := by linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [det_eq_pf6_sq _ hdg hsk]
      rw [hpf_map, heval_A0] at hP0_t
      exact pow_ne_zero 2 hP0_t
    have hdisc_eval : cubicDisc (c3p.eval t) (c2p.eval t) (c1p.eval t) (c0p.eval t) ≠ 0 := by
      simpa [cubicDisc] using hdisc_t
    obtain ⟨lam, hlam_inj, hlam_r⟩ := cubic_three_distinct_roots _ _ _ _ hc3_t hdisc_eval
    refine ⟨hA0_det, lam, hlam_inj, fun k => ?_⟩
    have hcub := pf6_linear_cubic ((1 - t) • A0 + t • J1_6) ((1 - t) • A1 + t • J2_6) (lam k)
    have hf0t : f0p.eval t = pf6 ((0 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := hf_eval 0 t
    have hf1t : f1p.eval t = pf6 ((1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := hf_eval 1 t
    have hfm1t : fm1p.eval t = pf6 ((-1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := hf_eval (-1) t
    have hf2t : f2p.eval t = pf6 ((2 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := hf_eval 2 t
    have hc3_eq : c3p.eval t = (pf6 ((2 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        - 3 * pf6 ((1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        + 3 * pf6 ((0 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        - pf6 ((-1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))) / 6 := by
      simp only [c3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_ofNat, hf0t, hf1t, hfm1t, hf2t]; ring
    have hc2_eq : c2p.eval t = (pf6 ((1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        + pf6 ((-1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        - 2 * pf6 ((0 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))) / 2 := by
      simp only [c2p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_ofNat, hf0t, hf1t, hfm1t]; ring
    have hc1_eq : c1p.eval t = (pf6 ((1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))
        - pf6 ((-1 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6))) / 2 - c3p.eval t := by
      simp only [c1p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, hf1t, hfm1t]; ring
    have hc0_eq : c0p.eval t = pf6 ((0 : ℂ) • ((1 - t) • A0 + t • J1_6) - ((1 - t) • A1 + t • J2_6)) := hf0t
    rw [hcub, ← hc3_eq, ← hc2_eq, ← hc1_eq, ← hc0_eq]
    exact hlam_r k

private lemma continuous_dot_mulVec (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Continuous (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => dotProduct p.1 (M.mulVec p.2)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finset_sum _ fun i _ =>
    Continuous.mul ((continuous_apply i).comp continuous_fst) ?_
  exact continuous_finset_sum _ fun j _ =>
    Continuous.mul continuous_const ((continuous_apply j).comp continuous_snd)

private lemma stiefel_compact :
    IsCompact {f : Fin 3 → EuclideanSpace ℂ (Fin 6) |
      ∀ a b : Fin 3, inner ℂ (f a) (f b) = if a = b then 1 else 0} := by
  let S : Set (Fin 3 → EuclideanSpace ℂ (Fin 6)) :=
    {f | ∀ a b : Fin 3, inner ℂ (f a) (f b) = if a = b then 1 else 0}
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ (a : Fin 3) (b : Fin 3),
        {f : Fin 3 → EuclideanSpace ℂ (Fin 6) | inner ℂ (f a) (f b) = if a = b then 1 else 0} := by
      ext f; simp [S]
    rw [hEq]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (Continuous.inner (continuous_apply a) (continuous_apply b)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun f hf => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have h1 : inner ℂ (f a) (f a) = 1 := by simpa using hf a a
    have hsqC : (‖f a‖ : ℂ) ^ 2 = 1 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f a)
      rw [h1] at this
      exact this.symm
    have hsq : ‖f a‖ ^ 2 = 1 := by exact_mod_cast hsqC
    nlinarith [norm_nonneg (f a)]
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

private lemma limit_perturbed_zero (A J : Matrix (Fin 6) (Fin 6) ℂ)
    (t : ℕ → ℂ) (x y : ℕ → (Fin 6 → ℂ)) (x0 y0 : Fin 6 → ℂ)
    (ht : Tendsto t atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 x0)) (hy : Tendsto y atTop (𝓝 y0))
    (hzero : ∀ n, dotProduct (x n) (((1 - t n) • A + t n • J).mulVec (y n)) = 0) :
    dotProduct x0 (A.mulVec y0) = 0 := by
  have hpair : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x0, y0)) := hx.prodMk_nhds hy
  have hA : Tendsto (fun n => dotProduct (x n) (A.mulVec (y n))) atTop
      (𝓝 (dotProduct x0 (A.mulVec y0))) :=
    (continuous_dot_mulVec A).continuousAt.tendsto.comp hpair
  have hJ : Tendsto (fun n => dotProduct (x n) (J.mulVec (y n))) atTop
      (𝓝 (dotProduct x0 (J.mulVec y0))) :=
    (continuous_dot_mulVec J).continuousAt.tendsto.comp hpair
  have hcomb : Tendsto (fun n =>
      (1 - t n) * dotProduct (x n) (A.mulVec (y n)) +
      t n * dotProduct (x n) (J.mulVec (y n))) atTop
      (𝓝 ((1 - (0 : ℂ)) * dotProduct x0 (A.mulVec y0) + (0 : ℂ) * dotProduct x0 (J.mulVec y0))) :=
    ((tendsto_const_nhds.sub ht).mul hA).add (ht.mul hJ)
  have hval0 : ∀ n,
      (1 - t n) * dotProduct (x n) (A.mulVec (y n)) +
      t n * dotProduct (x n) (J.mulVec (y n)) = 0 := by
    intro n
    have h := hzero n
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hlim0 : Tendsto (fun n =>
      (1 - t n) * dotProduct (x n) (A.mulVec (y n)) +
      t n * dotProduct (x n) (J.mulVec (y n))) atTop (𝓝 0) := by
    simp only [hval0]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hcomb hlim0
  simpa using heq

/-- Main theorem in skew-symmetric matrix form, using compactness of orthonormal 3-frames. -/
private lemma main_matrices (A0 A1 A2 : Matrix (Fin 6) (Fin 6) ℂ)
    (h0 : ∀ i j, A0 j i = -A0 i j)
    (h1 : ∀ i j, A1 j i = -A1 i j)
    (h2 : ∀ i j, A2 j i = -A2 i j) :
    ∃ U : Submodule ℂ (Fin 6 → ℂ), Module.finrank ℂ U = 3 ∧
      ∀ u ∈ U, ∀ w ∈ U,
        dotProduct u (A0.mulVec w) = 0 ∧
        dotProduct u (A1.mulVec w) = 0 ∧
        dotProduct u (A2.mulVec w) = 0 := by
  obtain ⟨s, hs_lim, hs_gen⟩ := exists_generic_seq A0 A1 h0 h1
  let e := (EuclideanSpace.equiv (Fin 6) ℂ).symm
  have hex_frame : ∀ n : ℕ, ∃ u : Fin 3 → EuclideanSpace ℂ (Fin 6),
      (∀ a b : Fin 3, inner ℂ (u a) (u b) = if a = b then 1 else 0) ∧
      ∀ a b : Fin 3,
        dotProduct (u a : Fin 6 → ℂ) ((((1 - (s n : ℂ)) • A0 + (s n : ℂ) • J1_6)).mulVec (u b : Fin 6 → ℂ)) = 0 ∧
        dotProduct (u a : Fin 6 → ℂ) ((((1 - (s n : ℂ)) • A1 + (s n : ℂ) • J2_6)).mulVec (u b : Fin 6 → ℂ)) = 0 ∧
        dotProduct (u a : Fin 6 → ℂ) (A2.mulVec (u b : Fin 6 → ℂ)) = 0 := by
    intro n
    obtain ⟨hdet, lam, hlam_inj, hlam_r⟩ := hs_gen n
    let A0n := (1 - (s n : ℂ)) • A0 + (s n : ℂ) • J1_6
    let A1n := (1 - (s n : ℂ)) • A1 + (s n : ℂ) • J2_6
    have h0n : ∀ i j, A0n j i = -A0n i j := by
      intro i j; simp [A0n, h0 i j, J1_6_skew i j]; ring
    have h1n : ∀ i j, A1n j i = -A1n i j := by
      intro i j; simp [A1n, h1 i j, J2_6_skew i j]; ring
    obtain ⟨v, hv_li, hv_iso⟩ := generic_isotropic A0n A1n A2 h0n h1n h2 hdet lam hlam_inj hlam_r
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) := Submodule.span ℂ (Set.range (fun k => e (v k)))
    have hv_e_li : LinearIndependent ℂ (fun k => e (v k)) :=
      hv_li.map' e.toLinearMap (LinearEquiv.ker e.toLinearEquiv)
    have hU_dim : Module.finrank ℂ U = 3 := by
      rw [finrank_span_eq_card hv_e_li, Fintype.card_fin]
    let b : OrthonormalBasis (Fin 3) ℂ U :=
      (stdOrthonormalBasis ℂ U).reindex (finCongr hU_dim)
    refine ⟨fun k => (b k).val, ?_, ?_⟩
    · intro a b'
      have horth := b.orthonormal
      by_cases h : a = b'
      · subst h
        have hn : ‖(b a).val‖ = 1 := horth.1 a
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hn]; simp
      · rw [if_neg h]; exact horth.2 h
    · intro a b'
      have hmem : ∀ x ∈ U, ∀ y ∈ U,
          dotProduct (x : Fin 6 → ℂ) (A0n.mulVec (y : Fin 6 → ℂ)) = 0 ∧
          dotProduct (x : Fin 6 → ℂ) (A1n.mulVec (y : Fin 6 → ℂ)) = 0 ∧
          dotProduct (x : Fin 6 → ℂ) (A2.mulVec (y : Fin 6 → ℂ)) = 0 := by
        intro x hx y hy
        induction hx using Submodule.span_induction with
        | mem x' hx' =>
          obtain ⟨i, rfl⟩ := hx'
          induction hy using Submodule.span_induction with
          | mem y' hy' =>
            obtain ⟨j, rfl⟩ := hy'
            exact hv_iso i j
          | zero => simp
          | add y1 y2 _ _ ih1 ih2 =>
            refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec_add, dotProduct_add, ih1, ih2]
          | smul c y1 _ ih1 =>
            refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec_smul, dotProduct_smul, ih1]
        | zero => simp
        | add x1 x2 _ _ ih1 ih2 =>
          refine ⟨?_, ?_, ?_⟩ <;> simp [add_dotProduct, ih1, ih2]
        | smul c x1 _ ih1 =>
          refine ⟨?_, ?_, ?_⟩ <;> simp [smul_dotProduct, ih1]
      exact hmem (b a).val (b a).prop (b b').val (b b').prop
  choose u hu_orth hu_iso using hex_frame
  obtain ⟨u_lim, hu_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
    stiefel_compact.tendsto_subseq (fun n => hu_orth n)
  have hu_lim_orth : Orthonormal ℂ u_lim := by
    rw [orthonormal_iff_ite]
    exact hu_lim_mem
  let w : Fin 3 → (Fin 6 → ℂ) := fun k => (u_lim k : Fin 6 → ℂ)
  have hw_li : LinearIndependent ℂ w := by
    have hli : LinearIndependent ℂ u_lim := hu_lim_orth.linearIndependent
    exact hli.map' (EuclideanSpace.equiv (Fin 6) ℂ).toLinearMap
      (LinearEquiv.ker (EuclideanSpace.equiv (Fin 6) ℂ).toLinearEquiv)
  let U : Submodule ℂ (Fin 6 → ℂ) := Submodule.span ℂ (Set.range w)
  have hU_dim : Module.finrank ℂ U = 3 := by
    rw [finrank_span_eq_card hw_li, Fintype.card_fin]
  have hs_sub : Tendsto (fun n => (s (φ n) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (hs_lim.comp hφ_mono.tendsto_atTop)
  have hu_sub : ∀ a : Fin 3, Tendsto (fun n => (u (φ n) a : Fin 6 → ℂ)) atTop (𝓝 (w a)) := by
    intro a
    have h1 : Tendsto (fun n => u (φ n) a) atTop (𝓝 (u_lim a)) :=
      (continuous_apply a).continuousAt.tendsto.comp hφ_lim
    exact (EuclideanSpace.equiv (Fin 6) ℂ).continuous.continuousAt.tendsto.comp h1
  have hw_iso : ∀ a b : Fin 3,
      dotProduct (w a) (A0.mulVec (w b)) = 0 ∧
      dotProduct (w a) (A1.mulVec (w b)) = 0 ∧
      dotProduct (w a) (A2.mulVec (w b)) = 0 := by
    intro a b
    refine ⟨?_, ?_, ?_⟩
    · exact limit_perturbed_zero A0 J1_6 (fun n => (s (φ n) : ℂ))
        (fun n => (u (φ n) a : Fin 6 → ℂ)) (fun n => (u (φ n) b : Fin 6 → ℂ)) (w a) (w b)
        hs_sub (hu_sub a) (hu_sub b) (fun n => (hu_iso (φ n) a b).1)
    · exact limit_perturbed_zero A1 J2_6 (fun n => (s (φ n) : ℂ))
        (fun n => (u (φ n) a : Fin 6 → ℂ)) (fun n => (u (φ n) b : Fin 6 → ℂ)) (w a) (w b)
        hs_sub (hu_sub a) (hu_sub b) (fun n => (hu_iso (φ n) a b).2.1)
    · have hpair : Tendsto (fun n => ((u (φ n) a : Fin 6 → ℂ), (u (φ n) b : Fin 6 → ℂ)))
          atTop (𝓝 (w a, w b)) := (hu_sub a).prodMk_nhds (hu_sub b)
      have h2_lim : Tendsto (fun n => dotProduct (u (φ n) a : Fin 6 → ℂ) (A2.mulVec (u (φ n) b : Fin 6 → ℂ)))
          atTop (𝓝 (dotProduct (w a) (A2.mulVec (w b)))) :=
        (continuous_dot_mulVec A2).continuousAt.tendsto.comp hpair
      have h2_zero : ∀ n, dotProduct (u (φ n) a : Fin 6 → ℂ) (A2.mulVec (u (φ n) b : Fin 6 → ℂ)) = 0 :=
        fun n => (hu_iso (φ n) a b).2.2
      exact tendsto_nhds_unique h2_lim (by simp only [h2_zero]; exact tendsto_const_nhds)
  refine ⟨U, hU_dim, ?_⟩
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x' hx' =>
    obtain ⟨i, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨j, rfl⟩ := hy'
      exact hw_iso i j
    | zero => simp
    | add y1 y2 _ _ ih1 ih2 =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec_add, dotProduct_add, ih1, ih2]
    | smul c y1 _ ih1 =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec_smul, dotProduct_smul, ih1]
  | zero => simp
  | add x1 x2 _ _ ih1 ih2 =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [add_dotProduct, ih1, ih2]
  | smul c x1 _ ih1 =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [smul_dotProduct, ih1]

end OMA.P486801

open OMA.P486801 in
theorem OMA.solution : type_of% @OMA.S_mo_486801.main := by
  intro α hα
  let A : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun k r c => α k (Pi.single r 1) (Pi.single c 1)
  have hA_skew : ∀ k r c, A k c r = -A k r c := by
    intro k r c
    have h := hα k (Pi.single r 1 + Pi.single c 1)
    simp only [map_add, LinearMap.add_apply, hα k (Pi.single r 1), hα k (Pi.single c 1),
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hα_eq : ∀ k (u w : Fin 6 → ℂ), α k u w = dotProduct u ((A k).mulVec w) := by
    intro k u w
    have hu : u = ∑ r : Fin 6, u r • Pi.single r (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ c : Fin 6, w c • Pi.single c (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.mul_sum, A]
    rw [Finset.sum_comm]
    congr 1; ext r; congr 1; ext c; ring
  obtain ⟨U, hU_dim, hU_iso⟩ :=
    main_matrices (A 0) (A 1) (A 2) (hA_skew 0) (hA_skew 1) (hA_skew 2)
  refine ⟨U, hU_dim, fun i u hu w hw => ?_⟩
  rw [hα_eq i u w]
  fin_cases i
  · exact (hU_iso u hu w hw).1
  · exact (hU_iso u hu w hw).2.1
  · exact (hU_iso u hu w hw).2.2
