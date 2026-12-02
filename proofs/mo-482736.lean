import OMAStatements.S_mo_482736
import Mathlib

/-!
# Proof of OMA.S_mo_482736 (MathOverflow 482736: Density of Pisot polynomials)

For integers a, b, the monic quadratic z² + a z + b is Pisot (one real root x₁ > 1 and the
other root x₂ with ‖x₂‖ < 1) if and only if a ≤ b ∧ b ≤ -a - 2.
For every M ≥ 1, the pairs (a, b) with |a| < M, |b| < M, a ≤ b ≤ -a - 2 are precisely
a = -(k + 1) for 0 ≤ k < M - 1 and -(k + 1) ≤ b ≤ k - 1, giving
  ∑_{k=0}^{M-2} (2k + 1) = (M - 1)²
pairs. Hence the proportion (M - 1)² / (2M - 1)² tends to 1 / 4 as M → ∞.
-/

namespace OMA.P_mo_482736

open Filter Topology

private lemma isPisot2_iff (a b : ℤ) :
    OMA.S_mo_482736.IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, hfac⟩
    have h0 := hfac 0
    have h1 := hfac 1
    have hm1 := hfac (-1)
    -- Deduce x₂ = -a - x₁ (hence x₂ is real)
    have hsum : (x₁ : ℂ) + x₂ = -(a : ℂ) := by
      linear_combination h1 - h0
    set r₂ : ℝ := -(a : ℝ) - x₁
    have hx₂_eq : x₂ = (r₂ : ℂ) := by
      dsimp only [r₂]
      push_cast
      linear_combination hsum
    have hr₂_abs : |r₂| < 1 := by
      rw [hx₂_eq, Complex.norm_real, Real.norm_eq_abs] at hx₂
      exact hx₂
    have hr₂_bounds : -1 < r₂ ∧ r₂ < 1 := abs_lt.mp hr₂_abs
    -- Evaluate at z = 1 and z = -1 in ℝ
    have hp1 : (1 : ℝ) + (a : ℝ) + (b : ℝ) = (1 - x₁) * (1 - r₂) := by
      rw [hx₂_eq] at h1
      have h1' : (((1 : ℝ) + (a : ℝ) + (b : ℝ) : ℝ) : ℂ) = (((1 - x₁) * (1 - r₂) : ℝ) : ℂ) := by
        push_cast
        linear_combination h1
      exact Complex.ofReal_injective h1'
    have hpm1 : (1 : ℝ) - (a : ℝ) + (b : ℝ) = (-1 - x₁) * (-1 - r₂) := by
      rw [hx₂_eq] at hm1
      have hm1' : (((1 : ℝ) - (a : ℝ) + (b : ℝ) : ℝ) : ℂ) = (((-1 - x₁) * (-1 - r₂) : ℝ) : ℂ) := by
        push_cast
        linear_combination hm1
      exact Complex.ofReal_injective hm1'
    have hlt1 : (1 : ℝ) + (a : ℝ) + (b : ℝ) < 0 := by
      rw [hp1]
      nlinarith [hr₂_bounds.2]
    have hgt1 : 0 < (1 : ℝ) - (a : ℝ) + (b : ℝ) := by
      rw [hpm1]
      nlinarith [hr₂_bounds.1]
    have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
    have hab2 : (b : ℝ) < -(a : ℝ) - 1 := by linarith
    have hi1 : a < b + 1 := by exact_mod_cast hab1
    have hi2 : b < -a - 1 := by exact_mod_cast hab2
    omega
  · rintro ⟨hab1, hab2⟩
    have ha_le : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab1
    have hb_le : (b : ℝ) ≤ -(a : ℝ) - 2 := by exact_mod_cast hab2
    set Δ : ℝ := (a : ℝ) ^ 2 - 4 * (b : ℝ)
    have hΔ_gt1 : ((a : ℝ) + 2) ^ 2 < Δ := by
      dsimp only [Δ]; nlinarith
    have hΔ_nonneg : 0 ≤ Δ := le_of_lt (lt_of_le_of_lt (sq_nonneg _) hΔ_gt1)
    have hΔ_lt2 : Δ < (2 - (a : ℝ)) ^ 2 := by
      dsimp only [Δ]; nlinarith
    have h2ma_pos : 0 < 2 - (a : ℝ) := by linarith
    set s : ℝ := Real.sqrt Δ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Δ
    have hs_gt_abs : |(a : ℝ) + 2| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt1
    have hs_lt_2ma : s < 2 - (a : ℝ) := by
      rw [← Real.sqrt_sq (le_of_lt h2ma_pos)]
      exact Real.sqrt_lt_sqrt hΔ_nonneg hΔ_lt2
    set x₁ : ℝ := (-(a : ℝ) + s) / 2
    set r₂ : ℝ := (-(a : ℝ) - s) / 2
    refine ⟨x₁, (r₂ : ℂ), ?_, ?_, ?_⟩
    · have := (abs_lt.mp hs_gt_abs).2
      dsimp only [x₁]; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 := (abs_lt.mp hs_gt_abs).1
      dsimp only [r₂]
      constructor <;> linarith
    · intro z
      have hsum : (x₁ : ℂ) + (r₂ : ℂ) = -(a : ℂ) := by
        have : x₁ + r₂ = -(a : ℝ) := by dsimp only [x₁, r₂]; ring
        exact_mod_cast this
      have hprod : (x₁ : ℂ) * (r₂ : ℂ) = (b : ℂ) := by
        have : x₁ * r₂ = (b : ℝ) := by
          dsimp only [x₁, r₂]
          have : (-(a : ℝ) + s) / 2 * ((-(a : ℝ) - s) / 2) = ((a : ℝ) ^ 2 - s ^ 2) / 4 := by ring
          rw [this, hs_sq]
          dsimp only [Δ]
          ring
        exact_mod_cast this
      linear_combination z * hsum - hprod

private lemma sum_odd (m : ℕ) : ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma pisot_ncard (M : ℕ) (hM : 1 ≤ M) :
    Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ OMA.S_mo_482736.IsPisot2 p.1 p.2} =
      (M - 1) ^ 2 := by
  let S_fin : Finset (ℤ × ℤ) :=
    (Finset.range (M - 1)).biUnion fun k =>
      (Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) - 1)).image fun b => (-(k : ℤ) - 1, b)
  have hset : {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ OMA.S_mo_482736.IsPisot2 p.1 p.2} =
      (S_fin : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, isPisot2_iff, Finset.mem_coe, S_fin, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, _, hab1, hab2⟩
      have ha_neg : a ≤ -1 := by omega
      have ha_lo : -(M : ℤ) < a := (abs_lt.mp ha).1
      refine ⟨(-a - 1).toNat, by omega, b, ?_, ?_, rfl⟩
      · constructor <;> omega
      · omega
    · rintro ⟨k, hk, b', ⟨hb1, hb2⟩, rfl, rfl⟩
      refine ⟨abs_lt.mpr ⟨by omega, by omega⟩, abs_lt.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_biUnion]
  · have hterm : ∀ k ∈ Finset.range (M - 1),
        ((Finset.Icc (-(k : ℤ) - 1) ((k : ℤ) - 1)).image fun b => (-(k : ℤ) - 1, b)).card =
          2 * k + 1 := by
      intro k _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Icc]
      omega
    rw [Finset.sum_congr rfl hterm, sum_odd]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    have := (Prod.mk.inj heq).1
    omega

theorem main_proof :
    Filter.Tendsto
      (fun M : ℕ =>
        (Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ OMA.S_mo_482736.IsPisot2 p.1 p.2} : ℝ)
          / (2 * (M : ℝ) - 1) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by
  have h1 : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun M : ℕ => ((1 - (1 : ℝ) / (M : ℝ)) / (2 - (1 : ℝ) / (M : ℝ))) ^ 2)
      atTop (nhds (((1 - (0 : ℝ)) / (2 - (0 : ℝ))) ^ 2)) := by
    refine ((tendsto_const_nhds.sub h1).div (tendsto_const_nhds.sub h1) (by norm_num)).pow 2
  have hval : (((1 - (0 : ℝ)) / (2 - (0 : ℝ))) ^ 2) = (1 / 4 : ℝ) := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [pisot_ncard M hM]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hcast : (((M - 1 : ℕ) ^ 2 : ℕ) : ℝ) = ((M : ℝ) - 1) ^ 2 := by
    push_cast [Nat.cast_sub hM]
    ring
  rw [hcast]
  field_simp [hMne]

end OMA.P_mo_482736

theorem OMA.solution : type_of% @OMA.S_mo_482736.main :=
  OMA.P_mo_482736.main_proof
