import OMAStatements.S_mo_362866

open OMA.S_mo_362866

namespace MO362866Proof

private lemma one_le_moment_sub_one {q : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ moment (q - 1) n := by
  unfold moment
  have hmem : (0 : ℕ) ∈ Finset.Ico 0 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum
    (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (q - 1))
    (fun j _ => Real.rpow_nonneg (by positivity) _) hmem
  simpa using hle

private lemma moment_pos {q : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    0 < moment q n := by
  unfold moment
  have hmem : (0 : ℕ) ∈ Finset.Ico 0 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum
    (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ q)
    (fun j _ => Real.rpow_nonneg (by positivity) _) hmem
  have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ q := by simp
  linarith

private lemma rpow_step_le {q : ℝ} (hq1 : -1 < q) (hq0 : q < 0) (j : ℕ) :
    (q + 1) * ((j + 1 : ℕ) : ℝ) ^ q ≤ ((j + 1 : ℕ) : ℝ) ^ (q + 1) - (j : ℝ) ^ (q + 1) := by
  have hqp : 0 < q + 1 := by linarith
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.cast_zero,
      Real.zero_rpow (ne_of_gt hqp), sub_zero, mul_one]
    linarith
  · have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
    have hcont : ContinuousOn (fun x : ℝ => x ^ (q + 1)) (Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
      have : (j : ℝ) ≤ x := hx.1
      linarith
    have hderiv : ∀ x ∈ Set.Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (q + 1)) ((q + 1) * x ^ q) x := by
      intro x hx
      have hxpos : 0 < x := lt_trans hjpos hx.1
      have hd := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl (ne_of_gt hxpos))
      simpa [add_sub_cancel_right] using hd
    rcases exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (q + 1))
        (fun x => (q + 1) * x ^ q) hlt hcont hderiv with ⟨c, hc, hslope⟩
    have hsub1 : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope
    have hcpos : 0 < c := lt_trans hjpos hc.1
    have hcle : c ≤ ((j + 1 : ℕ) : ℝ) := le_of_lt hc.2
    have hrpow : ((j + 1 : ℕ) : ℝ) ^ q ≤ c ^ q :=
      Real.rpow_le_rpow_of_nonpos hcpos hcle (le_of_lt hq0)
    have hmul : (q + 1) * ((j + 1 : ℕ) : ℝ) ^ q ≤ (q + 1) * c ^ q :=
      mul_le_mul_of_nonneg_left hrpow (le_of_lt hqp)
    linarith

private lemma moment_le {q : ℝ} (hq1 : -1 < q) (hq0 : q < 0) (n : ℕ) :
    moment q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
  have hqp : 0 < q + 1 := by linarith
  rw [le_div_iff₀ hqp, mul_comm]
  unfold moment
  have hIco : Finset.Ico 0 n = Finset.range n := by ext x; simp
  rw [hIco, Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range n, (q + 1) * ((j + 1 : ℕ) : ℝ) ^ q
        ≤ ∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) ^ (q + 1) - (j : ℝ) ^ (q + 1)) :=
          Finset.sum_le_sum fun j _ => rpow_step_le hq1 hq0 j
    _ = (n : ℝ) ^ (q + 1) - (0 : ℝ) ^ (q + 1) := by
          simpa using Finset.sum_range_sub (fun j : ℕ => (j : ℝ) ^ (q + 1)) n
    _ = (n : ℝ) ^ (q + 1) := by
          rw [Real.zero_rpow (ne_of_gt hqp), sub_zero]

private lemma n_div_lehmer_ge {q : ℝ} (hq1 : -1 < q) (hq0 : q < 0) {n : ℕ} (hn : 1 ≤ n) :
    (q + 1) * (n : ℝ) ^ (-q) ≤ (n : ℝ) / lehmer q n := by
  have hqp : 0 < q + 1 := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : 1 ≤ moment (q - 1) n := one_le_moment_sub_one hn
  have hmq_pos : 0 < moment q n := moment_pos hn
  have hmq_le : moment q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := moment_le hq1 hq0 n
  have hleh_pos : 0 < lehmer q n := div_pos hmq_pos (lt_of_lt_of_le zero_lt_one hm1)
  have hleh_le : lehmer q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
    unfold lehmer
    calc
      moment q n / moment (q - 1) n ≤ moment q n / 1 :=
        div_le_div_of_nonneg_left (le_of_lt hmq_pos) zero_lt_one hm1
      _ = moment q n := div_one _
      _ ≤ (n : ℝ) ^ (q + 1) / (q + 1) := hmq_le
  have h1 : (n : ℝ) / ((n : ℝ) ^ (q + 1) / (q + 1)) ≤ (n : ℝ) / lehmer q n :=
    div_le_div_of_nonneg_left (le_of_lt hnpos) hleh_pos hleh_le
  have h2 : (n : ℝ) / ((n : ℝ) ^ (q + 1) / (q + 1)) = (q + 1) * (n : ℝ) ^ (-q) := by
    rw [Real.rpow_add hnpos, Real.rpow_one, Real.rpow_neg (le_of_lt hnpos)]
    have hnq : (n : ℝ) ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnpos q)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp
  linarith

private lemma sum_divisors_le_sq (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hcard : n.divisors.card ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := by
        intro d hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
      calc
        n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
        _ = n := by simp
    calc
      ∑ d ∈ n.divisors, (d : ℝ)
          ≤ ∑ _d ∈ n.divisors, (n : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
      _ = (n.divisors.card : ℝ) * (n : ℝ) := by simp
      _ ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring

private lemma pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle := Finset.single_le_sum
    (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
    (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  linarith

end MO362866Proof

theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq1 hq0
  have hqp : 0 < q + 1 := by linarith
  have hnq : 0 < -q := by linarith
  rcases exists_nat_gt (3 / (-q)) with ⟨k, hk⟩
  have hk3 : (3 : ℝ) ≤ (k : ℝ) * (-q) := by
    have := (div_lt_iff₀ hnq).mp hk
    linarith
  let M1 : ℕ := Nat.ceil ((3 / (q + 1)) ^ (1 / (-q)))
  let M2 : ℕ := Nat.ceil ((k.factorial : ℝ) / (q + 1) ^ k) + 1
  refine ⟨max 2 (max M1 M2), ?_, ?_⟩
  · omega
  · intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hM1 : M1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hM2 : M2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    set X : ℝ := (n : ℝ) / lehmer q n
    have hX_ge : (q + 1) * (n : ℝ) ^ (-q) ≤ X := MO362866Proof.n_div_lehmer_ge hq1 hq0 hn1
    have hX_ge3 : 3 ≤ X := by
      have hbase_nn : 0 ≤ 3 / (q + 1) := div_nonneg (by norm_num) (le_of_lt hqp)
      have h1 : (3 / (q + 1)) ^ (1 / (-q)) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hM1)
      have h2 : ((3 / (q + 1)) ^ (1 / (-q))) ^ (-q) ≤ (n : ℝ) ^ (-q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h1 (le_of_lt hnq)
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hnq), Real.rpow_one] at h2
      have h3 : 3 ≤ (q + 1) * (n : ℝ) ^ (-q) := by
        have := (div_le_iff₀ hqp).mp h2
        linarith
      linarith
    have hlog_ge1 : 1 ≤ Real.log X := by
      have hexp1 : Real.exp 1 ≤ X := by
        have := Real.exp_one_lt_d9
        linarith
      have := Real.log_le_log (Real.exp_pos 1) hexp1
      rwa [Real.log_exp] at this
    have hexp_gt : (n : ℝ) ^ 2 < Real.exp X := by
      have hX_nn : 0 ≤ X := by linarith
      have hexp1 : X ^ k / (k.factorial : ℝ) ≤ Real.exp X :=
        MO362866Proof.pow_div_fact_le_exp hX_nn k
      have hpow_ge : (q + 1) ^ k * (n : ℝ) ^ 3 ≤ X ^ k := by
        have hbase : 0 ≤ (q + 1) * (n : ℝ) ^ (-q) :=
          mul_nonneg (le_of_lt hqp) (Real.rpow_nonneg (le_of_lt hnpos) _)
        have hstep1 : ((q + 1) * (n : ℝ) ^ (-q)) ^ k ≤ X ^ k :=
          pow_le_pow_left₀ hbase hX_ge k
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-q)) k,
          ← Real.rpow_mul (le_of_lt hnpos)] at hstep1
        have hnr : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ ((-q) * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
        have hnr3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by norm_cast
        rw [hnr3] at hnr
        have hstep2 : (q + 1) ^ k * (n : ℝ) ^ 3 ≤ (q + 1) ^ k * (n : ℝ) ^ ((-q) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hnr (pow_nonneg (le_of_lt hqp) k)
        linarith
      have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hqk_pos : (0 : ℝ) < (q + 1) ^ k := pow_pos hqp k
      have hn_gt : (k.factorial : ℝ) / (q + 1) ^ k < (n : ℝ) := by
        have hceil : (k.factorial : ℝ) / (q + 1) ^ k ≤ (Nat.ceil ((k.factorial : ℝ) / (q + 1) ^ k) : ℝ) :=
          Nat.le_ceil _
        have hlt : (Nat.ceil ((k.factorial : ℝ) / (q + 1) ^ k) : ℝ) < (M2 : ℝ) := by
          dsimp only [M2]
          push_cast
          linarith
        have hle : (M2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM2
        linarith
      have hmul_gt : (k.factorial : ℝ) < (q + 1) ^ k * (n : ℝ) := by
        have := (div_lt_iff₀ hqk_pos).mp hn_gt
        linarith
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have h1 : (n : ℝ) ^ 2 * (k.factorial : ℝ) < (q + 1) ^ k * (n : ℝ) ^ 3 := by
        have := mul_lt_mul_of_pos_left hmul_gt hn2_pos
        linarith
      have h2 : (n : ℝ) ^ 2 < ((q + 1) ^ k * (n : ℝ) ^ 3) / (k.factorial : ℝ) :=
        (lt_div_iff₀ hfact_pos).mpr h1
      have h3 : ((q + 1) ^ k * (n : ℝ) ^ 3) / (k.factorial : ℝ) ≤ X ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow_ge (le_of_lt hfact_pos)
      linarith
    have hdiv : (∑ d ∈ n.divisors, (d : ℝ)) ≤ (n : ℝ) ^ 2 :=
      MO362866Proof.sum_divisors_le_sq n
    have hprod : Real.exp X ≤ Real.exp X * Real.log X :=
      le_mul_of_one_le_right (le_of_lt (Real.exp_pos X)) hlog_ge1
    linarith
