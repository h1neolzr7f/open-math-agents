import OMAStatements.S_mo_474121

open Set Finset

namespace Sub1Mo474121

private lemma convex_levelOne_l1 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => ∑ i, |OMA.S_mo_474121.levelOne p a i|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [OMA.S_mo_474121.levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (a * x i + b * y i) * p i = a * (x i * p i) + b * (y i * p i) := by ring
  rw [h1]
  calc |a * (x i * p i) + b * (y i * p i)|
      ≤ |a * (x i * p i)| + |b * (y i * p i)| := abs_add_le _ _
    _ = a * |x i * p i| + b * |y i * p i| := by
        rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma sqrt_sum_add_sq_le {d : ℕ} (u v : Fin d → ℝ) :
    Real.sqrt (∑ i, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i, (u i) ^ 2) + Real.sqrt (∑ i, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt (∑ i, (u i) ^ 2) + Real.sqrt (∑ i, (v i) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hcs : ∑ i, u i * v i ≤ Real.sqrt (∑ i, (u i) ^ 2) * Real.sqrt (∑ i, (v i) ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq univ u v)
  have hexp : ∑ i, (u i + v i) ^ 2 =
      ∑ i, (u i) ^ 2 + 2 * ∑ i, u i * v i + ∑ i, (v i) ^ 2 := by
    have : ∀ i, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hsq : (Real.sqrt (∑ i, (u i) ^ 2) + Real.sqrt (∑ i, (v i) ^ 2)) ^ 2 =
      ∑ i, (u i) ^ 2 + 2 * (Real.sqrt (∑ i, (u i) ^ 2) * Real.sqrt (∑ i, (v i) ^ 2)) +
      ∑ i, (v i) ^ 2 := by
    ring_nf
    rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hsq]
  linarith

private lemma convex_levelOne_l2 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => Real.sqrt (OMA.S_mo_474121.oneNormSq (OMA.S_mo_474121.levelOne p a))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [OMA.S_mo_474121.oneNormSq, OMA.S_mo_474121.levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun i => ((a * x i + b * y i) * p i) ^ 2) =
      (fun i => (a * (x i * p i) + b * (y i * p i)) ^ 2) := by
    ext i; ring
  rw [heq]
  have h1 := sqrt_sum_add_sq_le (fun i => a * (x i * p i)) (fun i => b * (y i * p i))
  have ha_eq : Real.sqrt (∑ i, (a * (x i * p i)) ^ 2) = a * Real.sqrt (∑ i, (x i * p i) ^ 2) := by
    have : ∑ i, (a * (x i * p i)) ^ 2 = a ^ 2 * ∑ i, (x i * p i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hb_eq : Real.sqrt (∑ i, (b * (y i * p i)) ^ 2) = b * Real.sqrt (∑ i, (y i * p i) ^ 2) := by
    have : ∑ i, (b * (y i * p i)) ^ 2 = b ^ 2 * ∑ i, (y i * p i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  rw [ha_eq, hb_eq] at h1
  exact h1

private def rect : Fin 4 → Fin 2 → ℝ :=
  ![ ![1, 0], ![0, 1], ![-1, 0], ![0, -1] ]

private lemma rect_levelTwo_00 (a : Fin 2 → ℝ) :
    OMA.S_mo_474121.levelTwo rect a 0 0 = 0 := by
  simp [OMA.S_mo_474121.levelTwo, rect, Fin.sum_univ_four, Finset.sum_filter]
  norm_num

private lemma rect_levelTwo_11 (a : Fin 2 → ℝ) :
    OMA.S_mo_474121.levelTwo rect a 1 1 = 0 := by
  simp [OMA.S_mo_474121.levelTwo, rect, Fin.sum_univ_four, Finset.sum_filter]
  norm_num

private lemma rect_levelTwo_01 (a : Fin 2 → ℝ) :
    OMA.S_mo_474121.levelTwo rect a 0 1 = a 0 * a 1 := by
  simp [OMA.S_mo_474121.levelTwo, rect, Fin.sum_univ_four, Finset.sum_filter]

private lemma rect_levelTwo_10 (a : Fin 2 → ℝ) :
    OMA.S_mo_474121.levelTwo rect a 1 0 = -(a 1 * a 0) := by
  simp [OMA.S_mo_474121.levelTwo, rect, Fin.sum_univ_four, Finset.sum_filter]

private lemma rect_l1_eq (a : Fin 2 → ℝ) :
    ∑ i, ∑ j, |OMA.S_mo_474121.levelTwo rect a i j| = 2 * |a 0 * a 1| := by
  simp only [Fin.sum_univ_two, rect_levelTwo_00, rect_levelTwo_11, rect_levelTwo_01,
    rect_levelTwo_10, abs_zero, abs_neg, mul_comm (a 1) (a 0)]
  ring

private lemma rect_l2_sq_eq (a : Fin 2 → ℝ) :
    OMA.S_mo_474121.twoNormSq (OMA.S_mo_474121.levelTwo rect a) = 2 * (a 0 * a 1) ^ 2 := by
  simp only [OMA.S_mo_474121.twoNormSq, Fin.sum_univ_two, rect_levelTwo_00, rect_levelTwo_11,
    rect_levelTwo_01, rect_levelTwo_10]
  ring

private lemma not_convex_rect_l1 :
    ¬ ConvexOn ℝ univ (fun a => ∑ i, ∑ j, |OMA.S_mo_474121.levelTwo rect a i j|) := by
  intro h
  have hle := h.2 (mem_univ ![1, 0]) (mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [rect_l1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle

private lemma not_convex_rect_l2 :
    ¬ ConvexOn ℝ univ (fun a => Real.sqrt (OMA.S_mo_474121.twoNormSq (OMA.S_mo_474121.levelTwo rect a))) := by
  intro h
  have hle := h.2 (mem_univ ![1, 0]) (mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [rect_l2_sq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  have hpos : (0 : ℝ) < Real.sqrt (2 * ((1 / 2 * 1 + 1 / 2 * 0) * (1 / 2 * 0 + 1 / 2 * 1)) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hzero : 1 / 2 * Real.sqrt (2 * (1 * 0) ^ 2) + 1 / 2 * Real.sqrt (2 * (0 * 1) ^ 2) = 0 := by
    norm_num
  linarith

end Sub1Mo474121

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  refine ⟨fun d p => ⟨Sub1Mo474121.convex_levelOne_l1 d p, Sub1Mo474121.convex_levelOne_l2 d p⟩, ?_⟩
  exact ⟨Sub1Mo474121.rect, Sub1Mo474121.not_convex_rect_l1, Sub1Mo474121.not_convex_rect_l2⟩
