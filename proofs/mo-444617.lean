import OMAStatements.S_mo_444617

open Polynomial OMA.S_mo_444617

namespace MO444617Proof

private noncomputable def fPoly : ℂ[X] := X ^ 2
private noncomputable def gPoly : ℂ[X] := X + X ^ 2

private lemma fPoly_coeff (n : ℕ) :
    fPoly.coeff n = if n = 2 then (1 : ℂ) else 0 := by
  unfold fPoly
  simp [coeff_X_pow]

private lemma gPoly_coeff (n : ℕ) :
    gPoly.coeff n = (if n = 1 then (1 : ℂ) else 0) + (if n = 2 then (1 : ℂ) else 0) := by
  unfold gPoly
  rw [coeff_add, coeff_X, coeff_X_pow]
  simp [eq_comm]

private lemma fgPoly_eq : fPoly.comp gPoly = X ^ 2 + C (2 : ℂ) * X ^ 3 + X ^ 4 := by
  unfold fPoly gPoly
  simp only [pow_comp, X_comp]
  rw [map_ofNat]
  ring

private lemma fgPoly_coeff (n : ℕ) :
    (fPoly.comp gPoly).coeff n =
      (if n = 2 then (1 : ℂ) else 0) +
      (if n = 3 then (2 : ℂ) else 0) +
      (if n = 4 then (1 : ℂ) else 0) := by
  rw [fgPoly_eq, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  simp

end MO444617Proof

theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  refine ⟨MO444617Proof.fPoly, MO444617Proof.gPoly, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MO444617Proof.fPoly_coeff]
  · simp [MO444617Proof.gPoly_coeff]
  · intro p hp n hne
    rcases hp with rfl | rfl
    · rw [MO444617Proof.fPoly_coeff] at hne ⊢
      split_ifs at hne ⊢ with h2
      · norm_num
      · exact absurd rfl hne
    · rw [MO444617Proof.gPoly_coeff] at hne ⊢
      by_cases h1 : n = 1
      · subst h1; norm_num
      · by_cases h2 : n = 2
        · subst h2; norm_num
        · simp [h1, h2] at hne
  · refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · refine ⟨⟨1, by simp [MO444617Proof.gPoly_coeff], by simp [MO444617Proof.gPoly_coeff]⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.gPoly_coeff] at hne ⊢
      by_cases h1 : n = 1
      · subst h1; norm_num
      · by_cases h2 : n = 2
        · subst h2; norm_num
        · simp [h1, h2] at hne
    · refine ⟨⟨2, by simp [MO444617Proof.fPoly_coeff], by simp [MO444617Proof.fPoly_coeff]; norm_num⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.fPoly_coeff] at hne ⊢
      split_ifs at hne ⊢ with h2
      · subst h2; norm_num
      · exact absurd rfl hne
    · refine ⟨⟨3, by simp [MO444617Proof.fgPoly_coeff], by simp [MO444617Proof.fgPoly_coeff]⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.fgPoly_coeff] at hne ⊢
      by_cases h2 : n = 2
      · subst h2; norm_num
      · by_cases h3 : n = 3
        · subst h3; norm_num
        · by_cases h4 : n = 4
          · subst h4; norm_num
          · simp [h2, h3, h4] at hne
  · refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ne_of_lt (Real.log_pos (by norm_num))⟩
    · refine ⟨⟨1, by simp [MO444617Proof.gPoly_coeff], by simp [MO444617Proof.gPoly_coeff]⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.gPoly_coeff] at hne ⊢
      by_cases h1 : n = 1
      · subst h1; simp
      · by_cases h2 : n = 2
        · subst h2; simp
        · simp [h1, h2] at hne
    · refine ⟨⟨2, by simp [MO444617Proof.fPoly_coeff], by simp [MO444617Proof.fPoly_coeff]⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.fPoly_coeff] at hne ⊢
      split_ifs at hne ⊢ with h2
      · subst h2; simp
      · exact absurd rfl hne
    · refine ⟨⟨3, by simp [MO444617Proof.fgPoly_coeff], by simp [MO444617Proof.fgPoly_coeff]⟩, ?_⟩
      rintro a ⟨n, hne, rfl⟩
      rw [MO444617Proof.fgPoly_coeff] at hne ⊢
      have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
      by_cases h2 : n = 2
      · subst h2; simpa using hlog2
      · by_cases h3 : n = 3
        · subst h3; simp
        · by_cases h4 : n = 4
          · subst h4; simpa using hlog2
          · simp [h2, h3, h4] at hne
