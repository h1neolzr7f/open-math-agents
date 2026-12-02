import OMAStatements.S_mo_236806

namespace MO236806Proof

private lemma prod_eq_qpoch {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have hrange : ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j) =
      (1 / 2 : K) * ∏ t ∈ Finset.Icc 1 N, (1 - (1 / 2 : K) * z ^ t) := by
    rw [add_comm 1 N, Finset.prod_range_succ']
    simp only [pow_zero, mul_one]
    have h12 : (1 : K) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, mul_comm]
    congr 1
    refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      refine ⟨t - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro i _
      rfl
  rw [hrange]
  have hpow : (2 : K) ^ (1 + N) * (1 / 2 : K) = (2 : K) ^ N := by
    rw [pow_add, pow_one]
    ring
  rw [← mul_assoc, hpow]
  have h2N : (2 : K) ^ N = ∏ _t ∈ Finset.Icc 1 N, (2 : K) := by simp
  have hmul : (2 : K) ^ N * ∏ t ∈ Finset.Icc 1 N, (1 - (1 / 2 : K) * z ^ t) =
      ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) := by
    rw [h2N, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    ring
  rw [hmul, Finset.prod_div_distrib, Finset.prod_const_one]

end MO236806Proof

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  refine ⟨fun z => MO236806Proof.prod_eq_qpoch N z, fun k => ?_⟩
  have hfun : (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
      (fun z : ℝ => 1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j))) := by
    funext z
    exact MO236806Proof.prod_eq_qpoch N z
  rw [hfun]
