import OMAStatements.S_mo_356283
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace MO356283

open MeasureTheory Filter Topology

abbrev H := lp (fun _ : ℕ => ℝ) 2

private noncomputable def e (i : ℕ) (a : ℝ) : H :=
  lp.single (E := fun _ : ℕ => ℝ) 2 i a

private lemma e_sub (i : ℕ) (a b : ℝ) : e i a - e i b = e i (a - b) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [e, lp.single_apply]
  · simp [e, lp.single_apply, hj]

private lemma separable_H : TopologicalSpace.SeparableSpace H := by
  let φ : (ℕ →₀ ℚ) → H := fun c => c.sum (fun i q => e i (q : ℝ))
  refine ⟨⟨Set.range φ, Set.countable_range φ, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  have hsum : HasSum (fun i : ℕ => e i (f i)) f :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 2) (half_pos hε)
  set s : Finset ℕ := Finset.range N
  have hs0 : dist (∑ i ∈ s, e i (f i)) f < ε / 2 := hN N le_rfl
  set δ : ℝ := ε / (2 * ((s.card : ℝ) + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hrat : ∀ i : ℕ, ∃ q : ℚ, |(q : ℝ) - f i| < δ := by
    intro i
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f i - δ < f i + δ by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  choose q hq using hrat
  let c : ℕ →₀ ℚ :=
    Finsupp.onFinset s (fun i => if i ∈ s then q i else 0) (fun i hi => by
      by_contra hnot
      simp [hnot] at hi)
  have hφc : φ c = ∑ i ∈ s, e i (q i : ℝ) := by
    dsimp only [φ]
    rw [Finsupp.sum_of_support_subset c (s := s)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [c, hi]
    · intro i hi
      by_contra hnot
      simp [c, hnot] at hi
    · intro i _
      simp [e]
  have hdist1 : dist (φ c) (∑ i ∈ s, e i (f i)) < ε / 2 := by
    rw [hφc, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i ∈ s, (e i (q i : ℝ) - e i (f i))‖
        ≤ ∑ i ∈ s, ‖e i (q i : ℝ) - e i (f i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |(q i : ℝ) - f i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e_sub, e, lp.norm_single (by norm_num : (0 : ENNReal) < 2), Real.norm_eq_abs]
      _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum fun i _ => le_of_lt (hq i)
      _ = (s.card : ℝ) * δ := by simp
      _ < ε / 2 := by
        rw [hδ_def, ← mul_div_assoc,
          div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((s.card : ℝ) + 1)) (by norm_num)]
        nlinarith
  refine ⟨φ c, ?_, ⟨c, rfl⟩⟩
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

private noncomputable def W (n : ℕ) (_j : Fin n) (_ω : Unit) : H :=
  ((n : ℝ)⁻¹) • e n 1

private lemma sum_W (n : ℕ) (hn : 1 ≤ n) (ω : Unit) :
    (∑ j : Fin n, W n j ω) = e n 1 := by
  simp only [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul]

private lemma dist_single_ge_one {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ dist (e a 1) (e b 1) := by
  rw [dist_eq_norm]
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e a 1 - e b 1) a
  have hval : (e a 1 - e b 1) a = 1 := by
    simp [e, lp.single_apply, hab]
  simpa [hval] using hle

private lemma main_proof : type_of% @OMA.S_mo_356283.main := by
  intro h
  let _ : TopologicalSpace.SeparableSpace H := separable_H
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have htight := h H Unit (Measure.dirac ()) W
    (fun _ _ => measurable_const)
    (fun n _ => by
      change Integrable (fun _ : Unit => ‖((n : ℝ)⁻¹) • e n 1‖ ^ 2) (Measure.dirac ())
      exact integrable_const _)
    (fun _ _ _ _ _ _ => rfl)
    ⟨1, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => by
      simp [sum_W n hn (), e, lp.norm_single]⟩)⟩
  obtain ⟨K, hK, hμ⟩ := htight ((1 : ENNReal) / 2) (by
    exact ENNReal.div_pos one_ne_zero (by norm_num))
  have hmem : ∀ n : ℕ, e (n + 1) 1 ∈ K := by
    intro n
    by_contra hnot
    have hle := hμ (n + 1)
    have hset : {ω : Unit | (∑ j : Fin (n + 1), W (n + 1) j ω) ∉ K} = Set.univ := by
      ext ω
      simp [sum_W (n + 1) (Nat.succ_pos n) ω, hnot]
    rw [hset, measure_univ] at hle
    have hlt : (1 : ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    exact not_le_of_gt hlt hle
  obtain ⟨x, _, φ, hφ_mono, hφ_tendsto⟩ := hK.isSeqCompact hmem
  have hcauchy := Metric.cauchySeq_iff.mp hφ_tendsto.cauchySeq 1 zero_lt_one
  obtain ⟨N, hN⟩ := hcauchy
  have hlt : dist (e (φ N + 1) 1) (e (φ (N + 1) + 1) 1) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N + 1 ≠ φ (N + 1) + 1 := by
    have : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
    omega
  linarith [dist_single_ge_one hne]

end MO356283

theorem OMA.solution : type_of% @OMA.S_mo_356283.main :=
  MO356283.main_proof
