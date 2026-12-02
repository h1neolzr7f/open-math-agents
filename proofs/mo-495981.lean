import OMAStatements.S_mo_495981
import Mathlib

-- Problem: Lie algebras with trivial Killing form
-- Upstream: formal-conjectures statements/mo-495981.lean (declaration OMA.S_mo_495981.main)
-- Credit: @h1neolzr7f

/-!
Disproof of MathOverflow 495981: over K = ZMod 5 (characteristic 5 != 0, 2, 3),
the 24-dimensional Lie algebra L = sl_5(ZMod 5) has identically zero Killing form
(since kappa(X, Y) = 2 * 5 * tr(X * Y) = 0 in ZMod 5), yet is not solvable because
the sl_2-triple (e, f, h) lies in every term of the derived series.
-/

namespace OMA.P495981

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := ZMod 5
abbrev Mat := Matrix (Fin 5) (Fin 5) K
abbrev L := LieAlgebra.SpecialLinear.sl (Fin 5) K

private lemma mem_L_iff (M : Mat) : M ∈ L ↔ M.trace = 0 := by
  simp [L, LieAlgebra.SpecialLinear.sl, LinearMap.mem_ker]

private def E (a b : Fin 5) : Mat := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma E_mul_apply (X : Mat) (a b i j : Fin 5) :
    (X * E a b) i j = if j = b then X i a else 0 := by
  simp only [Matrix.mul_apply, E, Matrix.of_apply]
  by_cases hjb : j = b
  · subst hjb; simp
  · simp [hjb]

private lemma mul_E_apply (a b : Fin 5) (X : Mat) (i j : Fin 5) :
    (E a b * X) i j = if i = a then X b j else 0 := by
  simp only [Matrix.mul_apply, E, Matrix.of_apply]
  by_cases hia : i = a
  · subst hia; simp
  · simp [hia]

private def adMat (X : Mat) : Mat →ₗ[K] Mat where
  toFun Z := X * Z - Z * X
  map_add' Z1 Z2 := by simp [mul_add, add_mul]; abel
  map_smul' c Z := by simp [smul_sub]

private lemma trace_adMat_apply (X Z : Mat) : (adMat X Z).trace = 0 := by
  change (X * Z - Z * X).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm Z X, sub_self]

private lemma trace_adMat_comp (X Y : Mat) (hX : X.trace = 0) (hY : Y.trace = 0) :
    LinearMap.trace K Mat ((adMat X).comp (adMat Y)) = 0 := by
  let b := Matrix.stdBasis K (Fin 5) (Fin 5)
  rw [LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, adMat, LinearMap.coe_mk, AddHom.coe_mk]
  have hb : ∀ p : Fin 5 × Fin 5, b p = E p.1 p.2 := by
    intro ⟨a, c⟩
    ext i j
    simp only [b, E, Matrix.stdBasis_eq_single, Matrix.single, Matrix.of_apply]
    by_cases hi : i = a <;> by_cases hj : j = c <;> simp [hi, hj, Ne.symm]
  have hb_repr : ∀ (M : Mat) (p : Fin 5 × Fin 5), b.repr M p = M p.1 p.2 := by
    intro M p
    have hM : M = ∑ q : Fin 5 × Fin 5, M q.1 q.2 • b q := by
      ext i j
      simp only [hb, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro ⟨a, c⟩ _ hne
        have : ¬ (i = a ∧ j = c) := fun ⟨h1, h2⟩ => hne (by subst h1; subst h2; rfl)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag : ∀ p : Fin 5 × Fin 5,
      (X * (Y * E p.1 p.2 - E p.1 p.2 * Y) - (Y * E p.1 p.2 - E p.1 p.2 * Y) * X) p.1 p.2 =
      (X * Y) p.1 p.1 - X p.1 p.1 * Y p.2 p.2 - Y p.1 p.1 * X p.2 p.2 + (Y * X) p.2 p.2 := by
    intro ⟨i, j⟩
    simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    have h1 : (X * Y * E i j) i j = (X * Y) i i := by rw [E_mul_apply]; simp
    have h2 : (X * E i j * Y) i j = X i i * Y j j := by
      rw [Matrix.mul_apply]
      simp only [E_mul_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h3 : (Y * E i j * X) i j = Y i i * X j j := by
      rw [Matrix.mul_apply]
      simp only [E_mul_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h4 : (E i j * Y * X) i j = (Y * X) j j := by
      rw [Matrix.mul_assoc, mul_E_apply]; simp
    rw [h1, h2, h3, h4]
    ring
  simp only [hb_repr, hb, hdiag]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have h5 : ∀ x : K, 5 • x = 0 := by intro x; decide +revert
  have hXY : ∑ i : Fin 5, 5 • (X * Y) i i = 0 := by simp [h5]
  have htrX : ∑ i : Fin 5, X i i = 0 := hX
  have htrY : ∑ i : Fin 5, Y i i = 0 := hY
  have h1 : ∑ i : Fin 5, ∑ j : Fin 5, X i i * Y j j = 0 := by
    simp only [← Finset.mul_sum, htrY, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i : Fin 5, ∑ j : Fin 5, Y i i * X j j = 0 := by
    simp only [← Finset.mul_sum, htrX, mul_zero, Finset.sum_const_zero]
  rw [hXY, h1, h2, h5]
  simp

private def projSL : Mat →ₗ[K] L where
  toFun M := ⟨M - M.trace • E 0 0, by
    rw [mem_L_iff]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have hE00 : (E 0 0).trace = 1 := by decide
    rw [hE00, mul_one, sub_self]⟩
  map_add' M1 M2 := by
    apply Subtype.ext; ext i j
    simp [Matrix.trace_add, add_smul]
    ring
  map_smul' c M := by
    apply Subtype.ext; ext i j
    simp [Matrix.trace_smul, smul_sub, smul_smul]

private def inclSL : L →ₗ[K] Mat where
  toFun Z := Z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma killingForm_eq_zero : killingForm K L = 0 := by
  ext X Y
  change LinearMap.trace K L ((LieAlgebra.ad K L X).comp (LieAlgebra.ad K L Y)) = 0
  have hfactor : (LieAlgebra.ad K L X).comp (LieAlgebra.ad K L Y) =
      (projSL.comp ((adMat X.val).comp (adMat Y.val))).comp inclSL := by
    apply LinearMap.ext; intro Z
    apply Subtype.ext
    have htr : ((adMat X.val) ((adMat Y.val) Z.val)).trace = 0 := trace_adMat_apply _ _
    change ⁅X.val, ⁅Y.val, Z.val⁆⁆ =
      (adMat X.val) ((adMat Y.val) Z.val) - ((adMat X.val) ((adMat Y.val) Z.val)).trace • E 0 0
    rw [htr, zero_smul, sub_zero]
    rfl
  have hcomp : inclSL.comp (projSL.comp ((adMat X.val).comp (adMat Y.val))) =
      (adMat X.val).comp (adMat Y.val) := by
    apply LinearMap.ext; intro M
    have htr : ((adMat X.val) ((adMat Y.val) M)).trace = 0 := trace_adMat_apply _ _
    change (adMat X.val) ((adMat Y.val) M) - ((adMat X.val) ((adMat Y.val) M)).trace • E 0 0 =
      (adMat X.val) ((adMat Y.val) M)
    rw [htr, zero_smul, sub_zero]
  rw [hfactor]
  have hcomm := LinearMap.trace_comp_comm K L Mat
  have h1 := LinearMap.congr_fun
    (LinearMap.congr_fun hcomm (projSL.comp ((adMat X.val).comp (adMat Y.val)))) inclSL
  change LinearMap.trace K L ((projSL.comp ((adMat X.val).comp (adMat Y.val))).comp inclSL) =
    LinearMap.trace K Mat (inclSL.comp (projSL.comp ((adMat X.val).comp (adMat Y.val)))) at h1
  rw [h1, hcomp]
  exact trace_adMat_comp X.val Y.val
    ((mem_L_iff X.val).mp X.prop) ((mem_L_iff Y.val).mp Y.prop)

private def eSL : L := ⟨E 0 1, by rw [mem_L_iff]; decide⟩

private def fSL : L := ⟨E 1 0, by rw [mem_L_iff]; decide⟩

private def hSL : L := ⟨E 0 0 - E 1 1, by rw [mem_L_iff]; decide⟩

private lemma bracket_ef : ⁅eSL, fSL⁆ = hSL := by
  apply Subtype.ext
  change E 0 1 * E 1 0 - E 1 0 * E 0 1 = E 0 0 - E 1 1
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma bracket_he : ⁅hSL, eSL⁆ = (2 : ℤ) • eSL := by
  apply Subtype.ext
  change (E 0 0 - E 1 1) * E 0 1 - E 0 1 * (E 0 0 - E 1 1) = (2 : ℤ) • E 0 1
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma bracket_hf : ⁅hSL, fSL⁆ = (3 : ℤ) • fSL := by
  apply Subtype.ext
  change (E 0 0 - E 1 1) * E 1 0 - E 1 0 * (E 0 0 - E 1 1) = (3 : ℤ) • E 1 0
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma six_zsmul_eq (x : L) : (6 : ℤ) • x = x := by
  apply Subtype.ext
  ext i j
  change (6 : ℤ) • x.val i j = x.val i j
  have : ∀ a : K, (6 : ℤ) • a = a := by decide
  exact this (x.val i j)

private lemma not_solvable : ¬ LieAlgebra.IsSolvable L := by
  intro hsolv
  have hmem : ∀ k : ℕ,
      eSL ∈ LieAlgebra.derivedSeries ℤ L k ∧
      fSL ∈ LieAlgebra.derivedSeries ℤ L k ∧
      hSL ∈ LieAlgebra.derivedSeries ℤ L k := by
    intro k
    induction k with
    | zero => simp [LieAlgebra.derivedSeries]
    | succ k ih =>
      obtain ⟨he, hf, hh⟩ := ih
      have hstep : LieAlgebra.derivedSeries ℤ L (k + 1) =
          ⁅LieAlgebra.derivedSeries ℤ L k, LieAlgebra.derivedSeries ℤ L k⁆ := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def]
      have hh' : hSL ∈ LieAlgebra.derivedSeries ℤ L (k + 1) := by
        rw [hstep, ← bracket_ef]
        exact LieSubmodule.lie_mem_lie he hf
      have he' : eSL ∈ LieAlgebra.derivedSeries ℤ L (k + 1) := by
        have h2e : (2 : ℤ) • eSL ∈ LieAlgebra.derivedSeries ℤ L (k + 1) := by
          rw [hstep, ← bracket_he]
          exact LieSubmodule.lie_mem_lie hh he
        have h6e := (LieAlgebra.derivedSeries ℤ L (k + 1)).smul_mem (3 : ℤ) h2e
        have h6 : (3 : ℤ) • (2 : ℤ) • eSL = eSL := by
          rw [smul_smul]; exact six_zsmul_eq eSL
        rwa [h6] at h6e
      have hf' : fSL ∈ LieAlgebra.derivedSeries ℤ L (k + 1) := by
        have h3f : (3 : ℤ) • fSL ∈ LieAlgebra.derivedSeries ℤ L (k + 1) := by
          rw [hstep, ← bracket_hf]
          exact LieSubmodule.lie_mem_lie hh hf
        have h6f := (LieAlgebra.derivedSeries ℤ L (k + 1)).smul_mem (2 : ℤ) h3f
        have h6 : (2 : ℤ) • (3 : ℤ) • fSL = fSL := by
          rw [smul_smul]; exact six_zsmul_eq fSL
        rwa [h6] at h6f
      exact ⟨he', hf', hh'⟩
  obtain ⟨k, hk⟩ := @LieAlgebra.IsSolvable.solvable ℤ L _ _ _ hsolv
  have he_bot : eSL ∈ (⊥ : LieIdeal ℤ L) := hk ▸ (hmem k).1
  rw [LieSubmodule.mem_bot] at he_bot
  have h01 : eSL.val 0 1 = 0 := by rw [he_bot]; rfl
  have h1 : eSL.val 0 1 = 1 := by simp [eSL, E]
  rw [h1] at h01
  exact absurd h01 (by decide)

end OMA.P495981

open OMA.P495981 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495981.main) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hmain
  have hrc : ringChar K = 5 := ZMod.ringChar_zmod_n 5
  have hsolv := hmain K (by omega) (by omega) (by omega) L killingForm_eq_zero
  exact not_solvable hsolv
