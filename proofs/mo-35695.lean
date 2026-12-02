import OMAStatements.S_mo_35695

-- Problem: Is the infimum of the Ky Fan metric achieved? (MathOverflow 35695)
-- Credit: @h1neolzr7f

namespace OMA.Mo35695Proof

open MeasureTheory Filter Topology OMA.S_mo_35695

lemma lam_univ : lam Set.univ = 1 := by
  simp [lam, Real.volume_Ioo]

instance : IsProbabilityMeasure lam := ⟨lam_univ⟩

lemma lam_le_one (s : Set ℝ) : lam s ≤ 1 := by
  calc lam s ≤ lam Set.univ := measure_mono (Set.subset_univ s)
    _ = 1 := lam_univ

lemma lam_ne_top (s : Set ℝ) : lam s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lam_le_one s)

lemma kyFan_set_nonempty (W Z : ℝ → ℝ) :
    {ε : ℝ | 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε}.Nonempty :=
  ⟨1, by norm_num, by simpa using lam_le_one _⟩

lemma kyFan_set_bddBelow (W Z : ℝ → ℝ) :
    BddBelow {ε : ℝ | 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε} :=
  ⟨0, fun _ h => le_of_lt h.1⟩

lemma kyFan_nonneg (W Z : ℝ → ℝ) : 0 ≤ kyFan W Z :=
  le_csInf (kyFan_set_nonempty W Z) (fun _ h => le_of_lt h.1)

lemma kyFan_le_one (W Z : ℝ → ℝ) : kyFan W Z ≤ 1 :=
  csInf_le (kyFan_set_bddBelow W Z) ⟨by norm_num, by simpa using lam_le_one _⟩

lemma kyFan_mem_of_lt {W Z : ℝ → ℝ} {ε : ℝ} (h : kyFan W Z < ε) :
    0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_lt_of_csInf_lt (kyFan_set_nonempty W Z) h
  refine ⟨lt_trans hδ.1 hδ_lt, ?_⟩
  calc lam {ω | ε ≤ |W ω - Z ω|}
      ≤ lam {ω | δ ≤ |W ω - Z ω|} :=
        measure_mono fun ω hω => le_trans (le_of_lt hδ_lt) hω
    _ ≤ ENNReal.ofReal δ := hδ.2
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (le_of_lt hδ_lt)

lemma kyFan_le_of_forall_gt {W Z : ℝ → ℝ} {c : ℝ}
    (h : ∀ ε, c < ε → 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε) :
    kyFan W Z ≤ c := by
  by_contra hlt
  push Not at hlt
  let ε := (c + kyFan W Z) / 2
  have h1 : c < ε := by dsimp [ε]; linarith
  have h2 : ε < kyFan W Z := by dsimp [ε]; linarith
  have hmem : ε ∈ {e : ℝ | 0 < e ∧ lam {ω | e ≤ |W ω - Z ω|} ≤ ENNReal.ofReal e} := h ε h1
  have hle : kyFan W Z ≤ ε := csInf_le (kyFan_set_bddBelow W Z) hmem
  linarith

-- Basic CDF properties of a finite measure on ℝ
lemma cdf_mono (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone (fun x => (μ (Set.Iic x)).toReal) := fun _ _ hxy =>
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))

lemma cdf_tendsto_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun x : ℝ => (μ (Set.Iic x)).toReal) atBot (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ => μ (Set.Iic (-(n : ℝ)))) atTop
      (𝓝 (μ (⋂ n : ℕ, Set.Iic (-(n : ℝ))))) := by
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro n; exact measurableSet_Iic.nullMeasurableSet
    · intro i j hij x hx
      simp only [Set.mem_Iic] at hx ⊢
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    · exact ⟨0, measure_ne_top μ _⟩
  have hempty : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  rw [hempty, measure_empty] at hseq
  have hreal : Tendsto (fun n : ℕ => (μ (Set.Iic (-(n : ℝ)))).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hseq
    simpa [Function.comp_def] using hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hreal
  obtain ⟨N, hN⟩ := hreal ε hε
  rw [Filter.eventually_atBot]
  refine ⟨-(N : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 : (μ (Set.Iic x)).toReal ≤ (μ (Set.Iic (-(N : ℝ)))).toReal :=
    cdf_mono μ hx
  have h2 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h2
  linarith

lemma cdf_tendsto_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun x : ℝ => (μ (Set.Iic x)).toReal) atTop (𝓝 (μ Set.univ).toReal) := by
  have hseq : Tendsto (fun n : ℕ => μ (Set.Iic (n : ℝ))) atTop
      (𝓝 (μ (⋃ n : ℕ, Set.Iic (n : ℝ)))) := by
    apply MeasureTheory.tendsto_measure_iUnion_atTop
    intro i j hij x hx
    simp only [Set.mem_Iic] at hx ⊢
    exact le_trans hx (Nat.cast_le.mpr hij)
  have huniv : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩
  rw [huniv] at hseq
  have hreal : Tendsto (fun n : ℕ => (μ (Set.Iic (n : ℝ))).toReal) atTop (𝓝 (μ Set.univ).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hseq
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hreal
  obtain ⟨N, hN⟩ := hreal ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle1 : (μ (Set.Iic (N : ℝ))).toReal ≤ (μ (Set.Iic x)).toReal := cdf_mono μ hx
  have hle2 : (μ (Set.Iic x)).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  have h2 := hN N le_rfl
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith

lemma cdf_right_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Tendsto (fun y : ℝ => (μ (Set.Iic y)).toReal) (𝓝[>] x) (𝓝 (μ (Set.Iic x)).toReal) := by
  have hseq : Tendsto (fun n : ℕ => μ (Set.Iic (x + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ (⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1))))) := by
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro n; exact measurableSet_Iic.nullMeasurableSet
    · intro i j hij z hz
      simp only [Set.mem_Iic] at hz ⊢
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
      linarith
    · exact ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1))) = Set.Iic x := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Iic]
    constructor
    · intro hz
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have := hz n
      linarith
    · intro hz n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hinter] at hseq
  have hreal : Tendsto (fun n : ℕ => (μ (Set.Iic (x + 1 / ((n : ℝ) + 1)))).toReal) atTop
      (𝓝 (μ (Set.Iic x)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hseq
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hreal
  obtain ⟨N, hN⟩ := hreal ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hdist => ?_⟩
  simp only [Set.mem_Ioi] at hy
  rw [Real.dist_eq] at hdist ⊢
  have hy_lt : y < x + 1 / ((N : ℝ) + 1) := by
    rw [abs_of_pos (sub_pos.mpr hy)] at hdist
    linarith
  have hle1 : (μ (Set.Iic x)).toReal ≤ (μ (Set.Iic y)).toReal := cdf_mono μ (le_of_lt hy)
  have hle2 : (μ (Set.Iic y)).toReal ≤ (μ (Set.Iic (x + 1 / ((N : ℝ) + 1)))).toReal :=
    cdf_mono μ (le_of_lt hy_lt)
  have h2 := hN N le_rfl
  rw [Real.dist_eq] at h2
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith

-- Quantile function for any right-continuous monotone H with H(-∞)=0, H(+∞)=c
noncomputable def quantile (H : ℝ → ℝ) (c : ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo 0 c then sInf {x : ℝ | u ≤ H x} else 0

lemma quantile_le_iff {H : ℝ → ℝ} {c : ℝ}
    (hmono : Monotone H)
    (hrc : ∀ x, Tendsto H (𝓝[>] x) (𝓝 (H x)))
    (hbot : Tendsto H atBot (𝓝 0))
    (htop : Tendsto H atTop (𝓝 c))
    {u : ℝ} (hu : u ∈ Set.Ioo 0 c) (x : ℝ) :
    quantile H c u ≤ x ↔ u ≤ H x := by
  simp only [quantile, if_pos hu]
  have hne : {y : ℝ | u ≤ H y}.Nonempty := by
    obtain ⟨R, hR⟩ := (htop.eventually (lt_mem_nhds hu.2)).exists
    exact ⟨R, le_of_lt hR⟩
  have hbdd : BddBelow {y : ℝ | u ≤ H y} := by
    obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp (hbot.eventually (gt_mem_nhds hu.1))
    refine ⟨L, fun y hy => ?_⟩
    by_contra hlt
    push Not at hlt
    have hLy : H y < u := hL y (le_of_lt hlt)
    have hy' : u ≤ H y := hy
    linarith
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hrc' := hrc x
    rw [Metric.tendsto_nhdsWithin_nhds] at hrc'
    obtain ⟨δ, hδ, hδ_spec⟩ := hrc' (u - H x) (sub_pos.mpr hlt)
    have hlt_inf : sInf {y : ℝ | u ≤ H y} < x + δ / 2 := by linarith
    obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
    have hy' : H y ≤ H (x + δ / 2) := hmono (le_of_lt hy_lt)
    have hdist : dist (x + δ / 2) x < δ := by
      rw [Real.dist_eq]
      have : x + δ / 2 - x = δ / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    have hclose := hδ_spec (show x + δ / 2 ∈ Set.Ioi x by simp; linarith) hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hyu : u ≤ H y := hy_mem
    linarith
  · intro hle
    exact csInf_le hbdd hle

lemma quantile_measurable {H : ℝ → ℝ} {c : ℝ}
    (hmono : Monotone H)
    (hrc : ∀ x, Tendsto H (𝓝[>] x) (𝓝 (H x)))
    (hbot : Tendsto H atBot (𝓝 0))
    (htop : Tendsto H atTop (𝓝 c)) :
    Measurable (quantile H c) := by
  refine measurable_of_Iic fun x => ?_
  have hset : quantile H c ⁻¹' Set.Iic x =
      (Set.Ioo 0 c ∩ Set.Iic (H x)) ∪ ((Set.Ioo 0 c)ᶜ ∩ if 0 ≤ x then Set.univ else ∅) := by
    ext u
    by_cases hu : u ∈ Set.Ioo 0 c
    · simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        hu, true_and, not_true_eq_false, false_and, or_false]
      exact quantile_le_iff hmono hrc hbot htop hu x
    · simp only [Set.mem_preimage, Set.mem_Iic, quantile, Set.mem_union,
        Set.mem_inter_iff, Set.mem_compl_iff, hu, false_and, not_false_eq_true, true_and, false_or]
      split_ifs <;> simp_all
  rw [hset]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

lemma map_quantile_Iic {H : ℝ → ℝ} {c : ℝ}
    (hmono : Monotone H)
    (hrc : ∀ x, Tendsto H (𝓝[>] x) (𝓝 (H x)))
    (hbot : Tendsto H atBot (𝓝 0))
    (htop : Tendsto H atTop (𝓝 c))
    (h1 : ∀ x, H x ≤ c) (x : ℝ) :
    ((volume.restrict (Set.Ioo 0 c)).map (quantile H c)) (Set.Iic x) = ENNReal.ofReal (H x) := by
  rw [Measure.map_apply (quantile_measurable hmono hrc hbot htop) measurableSet_Iic,
    Measure.restrict_apply ((quantile_measurable hmono hrc hbot htop) measurableSet_Iic)]
  have hset : quantile H c ⁻¹' Set.Iic x ∩ Set.Ioo 0 c = Set.Ioo 0 c ∩ Set.Iic (H x) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨hle, hu⟩
      exact ⟨hu, (quantile_le_iff hmono hrc hbot htop hu x).mp hle⟩
    · rintro ⟨hu, hle⟩
      exact ⟨(quantile_le_iff hmono hrc hbot htop hu x).mpr hle, hu⟩
  rw [hset]
  by_cases hlt : H x < c
  · have heq : Set.Ioo 0 c ∩ Set.Iic (H x) = Set.Ioc 0 (H x) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1', _⟩, h2'⟩; exact ⟨h1', h2'⟩
      · rintro ⟨h1', h2'⟩; exact ⟨⟨h1', lt_of_le_of_lt h2' hlt⟩, h2'⟩
    rw [heq, Real.volume_Ioc, sub_zero]
  · have hEq : H x = c := le_antisymm (h1 x) (not_lt.mp hlt)
    have heq : Set.Ioo 0 c ∩ Set.Iic (H x) = Set.Ioo 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, hEq]
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt h.2⟩⟩
    rw [heq, Real.volume_Ioo, sub_zero, hEq]

-- Pushforward of lam|_A by its own cumulative measure function F_A(t) = (lam (A ∩ Iic t)).toReal
noncomputable def cumMeas (A : Set ℝ) (t : ℝ) : ℝ := (lam (A ∩ Set.Iic t)).toReal

lemma cumMeas_mono (A : Set ℝ) : Monotone (cumMeas A) := by
  intro s t hst
  exact ENNReal.toReal_mono (lam_ne_top _) (measure_mono (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hst)))

lemma cumMeas_lipschitz (A : Set ℝ) {s t : ℝ} (hst : s ≤ t) :
    cumMeas A t - cumMeas A s ≤ t - s := by
  have hsub : A ∩ Set.Iic t ⊆ (A ∩ Set.Iic s) ∪ Set.Ioc s t := by
    intro x ⟨hxA, hxt⟩
    by_cases hxs : x ≤ s
    · exact Or.inl ⟨hxA, hxs⟩
    · exact Or.inr ⟨not_le.mp hxs, hxt⟩
  have h1 : lam (A ∩ Set.Iic t) ≤ lam (A ∩ Set.Iic s) + lam (Set.Ioc s t) :=
    le_trans (measure_mono hsub) (measure_union_le _ _)
  have h2 : lam (Set.Ioc s t) ≤ ENNReal.ofReal (t - s) := by
    calc lam (Set.Ioc s t) = volume (Set.Ioc s t ∩ Set.Ioo 0 1) := Measure.restrict_apply measurableSet_Ioc
      _ ≤ volume (Set.Ioc s t) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (t - s) := Real.volume_Ioc
  have h3 : lam (A ∩ Set.Iic t) ≤ lam (A ∩ Set.Iic s) + ENNReal.ofReal (t - s) :=
    le_trans h1 (add_le_add le_rfl h2)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, ENNReal.ofReal_ne_top⟩) h3
  rw [ENNReal.toReal_add (lam_ne_top _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at h4
  unfold cumMeas
  linarith

lemma cumMeas_continuous (A : Set ℝ) : Continuous (cumMeas A) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (cumMeas_mono A hxy))]
    have := cumMeas_lipschitz A hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cumMeas_mono A hyx))]
    have := cumMeas_lipschitz A hyx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
    linarith

lemma cumMeas_zero (A : Set ℝ) : cumMeas A 0 = 0 := by
  unfold cumMeas
  have h : lam (A ∩ Set.Iic 0) = 0 := by
    have hsub : A ∩ Set.Iic 0 ⊆ Set.Iic 0 := Set.inter_subset_right
    have h0 : lam (Set.Iic 0) = 0 := by
      rw [lam, Measure.restrict_apply measurableSet_Iic]
      have : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, _⟩; linarith
      rw [this, measure_empty]
    exact measure_mono_null hsub h0
  rw [h, ENNReal.toReal_zero]

lemma cumMeas_one (A : Set ℝ) : cumMeas A 1 = (lam A).toReal := by
  unfold cumMeas
  congr 1
  have h : lam (A \ (A ∩ Set.Iic 1)) = 0 := by
    have hsub : A \ (A ∩ Set.Iic 1) ⊆ Set.Ioi 1 := by
      intro x ⟨hxA, hnot⟩
      simp only [Set.mem_inter_iff, Set.mem_Iic, hxA, true_and, not_le] at hnot
      exact hnot
    have h0 : lam (Set.Ioi 1) = 0 := by
      rw [lam, Measure.restrict_apply measurableSet_Ioi]
      have : Set.Ioi (1 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, _, h2⟩; linarith
      rw [this, measure_empty]
    exact measure_mono_null hsub h0
  have hle1 : lam (A ∩ Set.Iic 1) ≤ lam A := measure_mono Set.inter_subset_left
  have hle2 : lam A ≤ lam (A ∩ Set.Iic 1) + lam (A \ (A ∩ Set.Iic 1)) := by
    calc lam A ≤ lam ((A ∩ Set.Iic 1) ∪ (A \ (A ∩ Set.Iic 1))) :=
          measure_mono fun x hx => by by_cases hx1 : x ≤ 1; exact Or.inl ⟨hx, hx1⟩; exact Or.inr ⟨hx, fun h => hx1 h.2⟩
      _ ≤ _ := measure_union_le _ _
  rw [h, add_zero] at hle2
  exact le_antisymm hle1 hle2

lemma map_cumMeas_eq_volume (A : Set ℝ) :
    (lam.restrict A).map (cumMeas A) = volume.restrict (Set.Ioo 0 (lam A).toReal) := by
  have hmeas : Measurable (cumMeas A) := (cumMeas_continuous A).measurable
  have : IsFiniteMeasure ((lam.restrict A).map (cumMeas A)) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (lam_le_one A) ENNReal.one_lt_top
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  set c := (lam A).toReal
  by_cases hu0 : u < 0
  · have hL : cumMeas A ⁻¹' Set.Iic u = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hu0 ENNReal.toReal_nonneg
    have hR : Set.Iic u ∩ Set.Ioo 0 c = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [hL, Set.empty_inter, measure_empty, hR, measure_empty]
  · push Not at hu0
    by_cases huc : c ≤ u
    · have hL : lam (cumMeas A ⁻¹' Set.Iic u ∩ A) = lam A := by
        have hsub : A ⊆ cumMeas A ⁻¹' Set.Iic u := fun x _ =>
          le_trans (ENNReal.toReal_mono (lam_ne_top _) (measure_mono Set.inter_subset_left)) huc
        rw [Set.inter_eq_right.mpr hsub]
      have hR : Set.Iic u ∩ Set.Ioo 0 c = Set.Ioo 0 c := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨le_trans (le_of_lt h.2) huc, h⟩⟩
      rw [hL, hR, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal (lam_ne_top A)]
    · push Not at huc
      set S := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ cumMeas A t ≤ u}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [cumMeas_zero]; exact hu0⟩
      have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
      set tu := sSup S
      have htu_mem : tu ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact le_csSup hS_bdd ⟨⟨le_rfl, zero_le_one⟩, by rw [cumMeas_zero]; exact hu0⟩
        · exact csSup_le hS_ne (fun t ht => ht.1.2)
      have htu_eq : cumMeas A tu = u := by
        have hle : cumMeas A tu ≤ u := by
          have hS_closed : IsClosed S :=
            isClosed_Icc.inter (isClosed_le (cumMeas_continuous A) continuous_const)
          exact (hS_closed.csSup_mem hS_ne hS_bdd).2
        have hge : u ≤ cumMeas A tu := by
          by_contra hlt
          push Not at hlt
          have htu_lt1 : tu < 1 := by
            rcases eq_or_lt_of_le htu_mem.2 with h1 | h1
            · rw [h1, cumMeas_one] at hlt; linarith
            · exact h1
          have hcont := (cumMeas_continuous A).continuousAt (x := tu)
          rw [Metric.continuousAt_iff] at hcont
          obtain ⟨δ, hδ, hδ_spec⟩ := hcont (u - cumMeas A tu) (sub_pos.mpr hlt)
          let t' := min 1 (tu + δ / 2)
          have ht'_gt : tu < t' := lt_min htu_lt1 (by linarith)
          have ht'_dist : dist t' tu < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
            have : t' ≤ tu + δ / 2 := min_le_right _ _
            linarith
          have hclose := hδ_spec ht'_dist
          rw [Real.dist_eq, abs_lt] at hclose
          have ht'_mem : t' ∈ S := ⟨⟨le_trans htu_mem.1 (le_of_lt ht'_gt), min_le_left _ _⟩, by linarith⟩
          have := le_csSup hS_bdd ht'_mem
          linarith
        exact le_antisymm hle hge
      have h0_compl : lam (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [lam, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
      have h1_null : lam ((cumMeas A ⁻¹' Set.Iic u ∩ A) \ (A ∩ Set.Iic tu)) = 0 := by
        refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ) (fun ω ⟨⟨hω1, hωA⟩, hnot⟩ h01 => ?_) h0_compl
        simp only [Set.mem_inter_iff, Set.mem_Iic, hωA, true_and, not_le] at hnot
        have hmem : ω ∈ S := ⟨⟨le_of_lt h01.1, le_of_lt h01.2⟩, hω1⟩
        have := le_csSup hS_bdd hmem
        linarith
      have h2_null : lam ((A ∩ Set.Iic tu) \ (cumMeas A ⁻¹' Set.Iic u ∩ A)) = 0 := by
        refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ) (fun ω ⟨⟨hωA, hω2⟩, hnot⟩ _ => ?_) h0_compl
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, hωA, and_true, not_le] at hnot
        have := cumMeas_mono A hω2
        rw [htu_eq] at this
        linarith
      have heq_meas : lam (cumMeas A ⁻¹' Set.Iic u ∩ A) = lam (A ∩ Set.Iic tu) := by
        have h1 : lam (cumMeas A ⁻¹' Set.Iic u ∩ A) ≤ lam (A ∩ Set.Iic tu) := by
          calc lam (cumMeas A ⁻¹' Set.Iic u ∩ A)
              ≤ lam ((A ∩ Set.Iic tu) ∪ ((cumMeas A ⁻¹' Set.Iic u ∩ A) \ (A ∩ Set.Iic tu))) :=
                measure_mono fun x hx => by by_cases hx2 : x ∈ A ∩ Set.Iic tu; exact Or.inl hx2; exact Or.inr ⟨hx, hx2⟩
            _ ≤ lam (A ∩ Set.Iic tu) + lam ((cumMeas A ⁻¹' Set.Iic u ∩ A) \ (A ∩ Set.Iic tu)) := measure_union_le _ _
            _ = lam (A ∩ Set.Iic tu) := by rw [h1_null, add_zero]
        have h2 : lam (A ∩ Set.Iic tu) ≤ lam (cumMeas A ⁻¹' Set.Iic u ∩ A) := by
          calc lam (A ∩ Set.Iic tu)
              ≤ lam ((cumMeas A ⁻¹' Set.Iic u ∩ A) ∪ ((A ∩ Set.Iic tu) \ (cumMeas A ⁻¹' Set.Iic u ∩ A))) :=
                measure_mono fun x hx => by by_cases hx2 : x ∈ cumMeas A ⁻¹' Set.Iic u ∩ A; exact Or.inl hx2; exact Or.inr ⟨hx, hx2⟩
            _ ≤ lam (cumMeas A ⁻¹' Set.Iic u ∩ A) + lam ((A ∩ Set.Iic tu) \ (cumMeas A ⁻¹' Set.Iic u ∩ A)) := measure_union_le _ _
            _ = lam (cumMeas A ⁻¹' Set.Iic u ∩ A) := by rw [h2_null, add_zero]
        exact le_antisymm h1 h2
      have hR : Set.Iic u ∩ Set.Ioo 0 c = Set.Ioc 0 u := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 huc⟩⟩
      rw [heq_meas, hR, Real.volume_Ioc, sub_zero, ← htu_eq, cumMeas, ENNReal.ofReal_toReal (lam_ne_top _)]

-- Existence of a random variable with any given probability law μ
lemma exists_rv_with_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ := by
  let H : ℝ → ℝ := fun x => (μ (Set.Iic x)).toReal
  have hmono : Monotone H := cdf_mono μ
  have hrc : ∀ x, Tendsto H (𝓝[>] x) (𝓝 (H x)) := cdf_right_continuous μ
  have hbot : Tendsto H atBot (𝓝 0) := cdf_tendsto_atBot μ
  have htop : Tendsto H atTop (𝓝 1) := by simpa [measure_univ] using cdf_tendsto_atTop μ
  refine ⟨quantile H 1, quantile_measurable hmono hrc hbot htop, ?_⟩
  have : IsFiniteMeasure (lam.map (quantile H 1)) := by
    constructor
    rw [Measure.map_apply (quantile_measurable hmono hrc hbot htop) MeasurableSet.univ]
    simp
  apply Measure.ext_of_Iic
  intro x
  rw [lam, map_quantile_Iic hmono hrc hbot htop
    (fun y => by
      have hle : μ (Set.Iic y) ≤ 1 := by
        calc μ (Set.Iic y) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle)]
  exact ENNReal.ofReal_toReal (measure_ne_top μ _)

-- Step C: Replacing a 1-Lipschitz function F between L and U by cumMeas A for a measurable set A ⊆ (0, 1)
def GoodInterval (F G : ℝ → ℝ) (ε a b : ℝ) : Prop :=
  F b ≤ G (a + ε) ∨ ∀ s < b - ε, G s ≤ F a

def ValidOn (F G : ℝ → ℝ) (ε b : ℝ) : Prop :=
  ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Set.Ioo 0 b ∧
    (lam A).toReal = F b ∧
    (∀ t ∈ Set.Icc 0 b, cumMeas A t ≤ G (t + ε)) ∧
    (∀ t ∈ Set.Icc 0 b, ∀ s < t - ε, G s ≤ cumMeas A t)

lemma lam_Ioo_subset {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    (lam (Set.Ioo u v)).toReal = v - u := by
  rw [lam, Measure.restrict_apply measurableSet_Ioo]
  have heq : Set.Ioo u v ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo u v := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt h0 h.1, lt_of_lt_of_le h.2 h1⟩⟩
  rw [heq, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

lemma lam_Ioo_inter_Iic {u v t : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    (lam (Set.Ioo u v ∩ Set.Iic t)).toReal = max 0 (min t v - u) := by
  rw [lam, Measure.restrict_apply (measurableSet_Ioo.inter measurableSet_Iic)]
  by_cases htu : t ≤ u
  · have hempty : Set.Ioo u v ∩ Set.Iic t ∩ Set.Ioo 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨⟨hx1, _⟩, hx2⟩, _⟩; linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    have : min t v - u ≤ 0 := by linarith [min_le_left t v]
    rw [max_eq_left this]
  · push Not at htu
    by_cases htv : t < v
    · have heq : Set.Ioo u v ∩ Set.Iic t ∩ Set.Ioo 0 1 = Set.Ioc u t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨⟨⟨hx1, _⟩, hx2⟩, _⟩ => ⟨hx1, hx2⟩,
               fun ⟨hx1, hx2⟩ => ⟨⟨⟨hx1, lt_of_le_of_lt hx2 htv⟩, hx2⟩, lt_of_le_of_lt h0 hx1, lt_of_le_of_lt hx2 (lt_of_lt_of_le htv h1)⟩⟩
      rw [heq, Real.volume_Ioc, ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr htu)),
        min_eq_left (le_of_lt htv), max_eq_right (le_of_lt (sub_pos.mpr htu))]
    · push Not at htv
      have heq : Set.Ioo u v ∩ Set.Iic t ∩ Set.Ioo 0 1 = Set.Ioo u v := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic]
        exact ⟨fun ⟨⟨hx, _⟩, _⟩ => hx,
               fun hx => ⟨⟨hx, le_trans (le_of_lt hx.2) htv⟩, lt_of_le_of_lt h0 hx.1, lt_of_lt_of_le hx.2 h1⟩⟩
      rw [heq, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
        min_eq_right htv, max_eq_right (sub_nonneg.mpr huv)]

lemma validOn_extend {F G : ℝ → ℝ} {ε a b : ℝ}
    (hF_mono : Monotone F)
    (hF_lip : ∀ x y, x ≤ y → F y - F x ≤ y - x)
    (hG_mono : Monotone G)
    (hF_le_G : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ G (t + ε))
    (hG_le_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s < t - ε, G s ≤ F t)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hVa : ValidOn F G ε a) (hgood : GoodInterval F G ε a b) :
    ValidOn F G ε b := by
  obtain ⟨Aa, hAa_meas, hAa_sub, hAa_vol, hAa_up, hAa_lo⟩ := hVa
  let Δ := F b - F a
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (hF_mono hab)
  have hΔle : Δ ≤ b - a := hF_lip a b hab
  have hbuild : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v - u = Δ →
      (∀ t ∈ Set.Icc a b, F a + max 0 (min t v - u) ≤ G (t + ε)) →
      (∀ t ∈ Set.Icc a b, ∀ s < t - ε, G s ≤ F a + max 0 (min t v - u)) →
      ValidOn F G ε b := by
    intro u v hau huv hvb hlen hup hlo
    set I := Set.Ioo u v
    set Ab := Aa ∪ I
    have hdisj : Disjoint Aa I := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have := (hAa_sub hx1).2
      have := hx2.1
      linarith
    have hI_meas : MeasurableSet I := measurableSet_Ioo
    have hAb_meas : MeasurableSet Ab := hAa_meas.union hI_meas
    have hAb_sub : Ab ⊆ Set.Ioo 0 b := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨(hAa_sub hx).1, lt_of_lt_of_le (hAa_sub hx).2 hab⟩
      · exact ⟨lt_of_le_of_lt (le_trans ha0 hau) hx.1, lt_of_lt_of_le hx.2 hvb⟩
    have hAb_vol : (lam Ab).toReal = F b := by
      rw [measure_union hdisj hI_meas, ENNReal.toReal_add (lam_ne_top _) (lam_ne_top _),
        hAa_vol, lam_Ioo_subset (le_trans ha0 hau) huv (le_trans hvb hb1), hlen]
      dsimp [Δ]; ring
    have hcum_le_a : ∀ t ≤ a, cumMeas Ab t = cumMeas Aa t := by
      intro t hta
      unfold cumMeas
      congr 1
      have : I ∩ Set.Iic t = ∅ := by
        ext x; simp only [I, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro ⟨⟨hx1, _⟩, hx2⟩; linarith
      rw [Set.union_inter_distrib_right, this, Set.union_empty]
    have hcum_ge_a : ∀ t ≥ a, cumMeas Ab t = F a + max 0 (min t v - u) := by
      intro t hta
      unfold cumMeas
      rw [Set.union_inter_distrib_right,
        measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left) (hI_meas.inter measurableSet_Iic),
        ENNReal.toReal_add (lam_ne_top _) (lam_ne_top _)]
      have hAa_eq : Aa ∩ Set.Iic t = Aa := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun h => h.1, fun h => ⟨h, le_trans (le_of_lt (hAa_sub h).2) hta⟩⟩
      rw [hAa_eq, hAa_vol, lam_Ioo_inter_Iic (le_trans ha0 hau) huv (le_trans hvb hb1)]
    refine ⟨Ab, hAb_meas, hAb_sub, hAb_vol, ?_, ?_⟩
    · intro t ht
      by_cases hta : t ≤ a
      · rw [hcum_le_a t hta]; exact hAa_up t ⟨ht.1, hta⟩
      · push Not at hta; rw [hcum_ge_a t (le_of_lt hta)]; exact hup t ⟨le_of_lt hta, ht.2⟩
    · intro t ht s hs
      by_cases hta : t ≤ a
      · rw [hcum_le_a t hta]; exact hAa_lo t ⟨ht.1, hta⟩ s hs
      · push Not at hta; rw [hcum_ge_a t (le_of_lt hta)]; exact hlo t ⟨le_of_lt hta, ht.2⟩ s hs
  rcases hgood with hU | hL
  · apply hbuild a (a + Δ) le_rfl (by linarith) (by linarith) (by ring)
    · intro t ht
      have h1 : F a + max 0 (min t (a + Δ) - a) ≤ F b := by
        have : min t (a + Δ) - a ≤ Δ := by linarith [min_le_right t (a + Δ)]
        have : max 0 (min t (a + Δ) - a) ≤ Δ := max_le hΔ0 this
        dsimp [Δ] at this; linarith
      exact le_trans h1 (le_trans hU (hG_mono (by linarith [ht.1])))
    · intro t ht s hs
      have hFt : F t ≤ F a + max 0 (min t (a + Δ) - a) := by
        have h1 : F t ≤ F a + (t - a) := by linarith [hF_lip a t ht.1]
        have h2 : F t ≤ F b := hF_mono ht.2
        rcases le_total t (a + Δ) with hle | hle
        · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr ht.1)]; linarith
        · rw [min_eq_right hle, max_eq_right (by linarith)]; dsimp [Δ]; linarith
      exact le_trans (hG_le_F t ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩ s hs) hFt
  · apply hbuild (b - Δ) b (by linarith) (by linarith) le_rfl (by ring)
    · intro t ht
      have hle : F a + max 0 (min t b - (b - Δ)) ≤ F t := by
        rw [min_eq_left ht.2]
        have h1 : F a ≤ F t := hF_mono ht.1
        have h2 : F b - (b - t) ≤ F t := by linarith [hF_lip t b ht.2]
        rcases le_total (b - Δ) t with hle' | hle'
        · rw [max_eq_right (sub_nonneg.mpr hle')]; dsimp [Δ]; linarith
        · rw [max_eq_left (sub_nonpos.mpr hle')]; linarith
      exact le_trans hle (hF_le_G t ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩)
    · intro t ht s hs
      have h1 : s < b - ε := lt_of_lt_of_le hs (by linarith [ht.2])
      have h2 : G s ≤ F a := hL s h1
      have h3 : (0 : ℝ) ≤ max 0 (min t b - (b - Δ)) := le_max_left _ _
      linarith

lemma exists_local_good {F G : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF_lip : ∀ x y, x ≤ y → F y - F x ≤ y - x)
    (hG_mono : Monotone G)
    (hF_le_G : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ G (t + ε))
    (hG_le_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s < t - ε, G s ≤ F t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, t - δ < a → a ≤ t → GoodInterval F G ε a t) ∧
      (∀ b ∈ Set.Icc (0 : ℝ) 1, t ≤ b → b < t + δ → GoodInterval F G ε t b) := by
  by_cases hnc : ∃ u v : ℝ, u ∈ Set.Ioo (t - ε) (t + ε) ∧ v ∈ Set.Ioo (t - ε) (t + ε) ∧
      u < v ∧ G u < G v
  · obtain ⟨u, v, hu, hv, _, hGuv⟩ := hnc
    let δ1 := min (u - (t - ε)) ((t + ε) - v)
    have hδ1 : 0 < δ1 := lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hv.2)
    let δ := min δ1 ((G v - G u) / 2)
    have hδ : 0 < δ := lt_min hδ1 (by linarith)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro a _ ha1 ha2
      by_cases hFt : F t ≤ G v
      · left
        have hv_le : v ≤ a + ε := by
          have : δ ≤ (t + ε) - v := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        exact le_trans hFt (hG_mono hv_le)
      · right
        push Not at hFt
        intro s hs
        have hs_le : s ≤ u := by
          have : δ ≤ u - (t - ε) := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hFa_ge : G u ≤ F a := by
          have hlip := hF_lip a t ha2
          have : δ ≤ (G v - G u) / 2 := min_le_right _ _
          linarith
        exact le_trans (hG_mono hs_le) hFa_ge
    · intro b _ hb1 hb2
      by_cases hFb : F b ≤ G v
      · left
        have hv_le : v ≤ t + ε := le_of_lt hv.2
        exact le_trans hFb (hG_mono hv_le)
      · right
        push Not at hFb
        intro s hs
        have hs_le : s ≤ u := by
          have : δ ≤ u - (t - ε) := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hFt_ge : G u ≤ F t := by
          have hlip := hF_lip t b hb1
          have : δ ≤ (G v - G u) / 2 := min_le_right _ _
          linarith
        exact le_trans (hG_mono hs_le) hFt_ge
  · push Not at hnc
    let c := G t
    have hG_const : ∀ z ∈ Set.Ioo (t - ε) (t + ε), G z = c := by
      intro z hz
      have ht_mem : t ∈ Set.Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
      rcases lt_trichotomy z t with hlt | rfl | hgt
      · exact le_antisymm (hG_mono (le_of_lt hlt)) (hnc z t hz ht_mem hlt)
      · rfl
      · exact le_antisymm (hnc t z ht_mem hz hgt) (hG_mono (le_of_lt hgt))
    have hFt_le : t > 0 → F t ≤ c := by
      intro ht0
      by_contra hlt; push Not at hlt
      let η := min t (min (ε / 2) ((F t - c) / 2))
      have hη_pos : 0 < η := lt_min ht0 (lt_min (by linarith) (by linarith))
      have hη_le_t : η ≤ t := min_le_left _ _
      have hη_le_ε : η ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_le_fc : η ≤ (F t - c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let t' := t - η
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t']; linarith, by dsimp [t']; linarith [ht.2]⟩
      have h1 : F t' ≤ G (t' + ε) := hF_le_G t' ht'_mem
      have ht'ε : t' + ε ∈ Set.Ioo (t - ε) (t + ε) := ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
      rw [hG_const _ ht'ε] at h1
      have hlip := hF_lip t' t (by dsimp [t']; linarith)
      dsimp [t'] at hlip
      linarith
    have hFt_ge : t < 1 → c ≤ F t := by
      intro ht1
      by_contra hlt; push Not at hlt
      let η := min (1 - t) (min (ε / 2) ((c - F t) / 2))
      have hη_pos : 0 < η := lt_min (sub_pos.mpr ht1) (lt_min (by linarith) (by linarith))
      have hη_le_1t : η ≤ 1 - t := min_le_left _ _
      have hη_le_ε : η ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_le_cf : η ≤ (c - F t) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let t' := t + η
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t']; linarith [ht.1], by dsimp [t']; linarith⟩
      let s := t' - ε - η / 2
      have hs_lt : s < t' - ε := by dsimp [s, t']; linarith
      have hs_mem : s ∈ Set.Ioo (t - ε) (t + ε) := ⟨by dsimp [s, t']; linarith, by dsimp [s, t']; linarith⟩
      have h1 : G s ≤ F t' := hG_le_F t' ht'_mem s hs_lt
      rw [hG_const _ hs_mem] at h1
      have hlip := hF_lip t t' (by dsimp [t']; linarith)
      dsimp [t'] at hlip
      linarith
    have hleft : ∃ δL > 0, ∀ a ∈ Set.Icc (0 : ℝ) 1, t - δL < a → a ≤ t → GoodInterval F G ε a t := by
      by_cases ht0 : t = 0
      · refine ⟨1, zero_lt_one, fun a ha _ hat => ?_⟩
        have ha0 : a = 0 := le_antisymm (by linarith) ha.1
        rw [ha0, ht0]; left; exact hF_le_G 0 ⟨le_rfl, zero_le_one⟩
      · have hpos : t > 0 := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hle := hFt_le hpos
        refine ⟨ε / 2, by linarith, fun a _ ha1 ha2 => ?_⟩
        left
        have haε_gt : t - ε < a + ε := by linarith
        by_cases haε_lt : a + ε < t + ε
        · rw [hG_const _ ⟨haε_gt, haε_lt⟩]; exact hle
        · push Not at haε_lt
          exact le_trans hle (hG_mono (by linarith))
    have hright : ∃ δR > 0, ∀ b ∈ Set.Icc (0 : ℝ) 1, t ≤ b → b < t + δR → GoodInterval F G ε t b := by
      by_cases ht1 : t = 1
      · refine ⟨1, zero_lt_one, fun b hb htb _ => ?_⟩
        have hb1 : b = 1 := le_antisymm hb.2 (by linarith)
        rw [hb1, ht1]; left; exact hF_le_G 1 ⟨zero_le_one, le_rfl⟩
      · have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        have hge := hFt_ge hlt1
        refine ⟨ε / 2, by linarith, fun b _ hb1 hb2 => ?_⟩
        right
        intro s hs
        by_cases hs_gt : t - ε < s
        · have hs_lt : s < t + ε := by linarith
          rw [hG_const _ ⟨hs_gt, hs_lt⟩]; exact hge
        · push Not at hs_gt
          exact le_trans (hG_mono (by linarith)) hge
    obtain ⟨δL, hδL, hL_spec⟩ := hleft
    obtain ⟨δR, hδR, hR_spec⟩ := hright
    refine ⟨min δL δR, lt_min hδL hδR, ?_, ?_⟩
    · intro a ha ha1 ha2
      exact hL_spec a ha (by linarith [min_le_left δL δR]) ha2
    · intro b hb hb1 hb2
      exact hR_spec b hb hb1 (by linarith [min_le_right δL δR])

lemma exists_valid_set {F G : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF_mono : Monotone F)
    (hF_lip : ∀ x y, x ≤ y → F y - F x ≤ y - x)
    (hF0 : F 0 = 0)
    (hG_mono : Monotone G)
    (hF_le_G : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ G (t + ε))
    (hG_le_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s < t - ε, G s ≤ F t) :
    ValidOn F G ε 1 := by
  set S := {b : ℝ | b ∈ Set.Icc (0 : ℝ) 1 ∧ ValidOn F G ε b}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ∅, MeasurableSet.empty, Set.empty_subset _, ?_, ?_, ?_⟩
    · simp [hF0]
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      calc cumMeas ∅ 0 = 0 := cumMeas_zero ∅
        _ = F 0 := hF0.symm
        _ ≤ G (0 + ε) := hF_le_G 0 ⟨le_rfl, zero_le_one⟩
    · intro t ht s hs
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      calc G s ≤ F 0 := hG_le_F 0 ⟨le_rfl, zero_le_one⟩ s hs
        _ = 0 := hF0
        _ = cumMeas ∅ 0 := (cumMeas_zero ∅).symm
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun b hb => hb.1.2⟩
  set s := sSup S
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hS_bdd h0_mem, csSup_le hS_ne (fun b hb => hb.1.2)⟩
  obtain ⟨δ, hδ, hL, hR⟩ := exists_local_good hε hF_lip hG_mono hF_le_G hG_le_F s hs_mem
  have hs_valid : ValidOn F G ε s := by
    by_cases hs0 : s = 0
    · rw [hs0]; exact h0_mem.2
    · obtain ⟨a, ha_mem, ha_gt⟩ := exists_lt_of_lt_csSup hS_ne (show s - δ < s by linarith)
      have ha_le : a ≤ s := le_csSup hS_bdd ha_mem
      have hgood := hL a ha_mem.1 ha_gt ha_le
      exact validOn_extend hF_mono hF_lip hG_mono hF_le_G hG_le_F ha_mem.1.1 ha_le hs_mem.2 ha_mem.2 hgood
  have hs1 : s = 1 := by
    by_contra hne
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 hne
    let b := min 1 (s + δ / 2)
    have hb_gt : s < b := lt_min hs_lt (by linarith)
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs_mem.1 (le_of_lt hb_gt), min_le_left _ _⟩
    have hb_lt : b < s + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hgood := hR b hb_mem (le_of_lt hb_gt) hb_lt
    have hb_valid := validOn_extend hF_mono hF_lip hG_mono hF_le_G hG_le_F hs_mem.1 (le_of_lt hb_gt) hb_mem.2 hs_valid hgood
    have := le_csSup hS_bdd ⟨hb_mem, hb_valid⟩
    linarith
  rw [← hs1]
  exact hs_valid

-- Main theorem proof
theorem main_proof :
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      ∃ Y : ℝ → ℝ, Measurable Y ∧ lam.map Y = μ ∧
        ∀ Z : ℝ → ℝ, Measurable Z → lam.map Z = μ → kyFan id Y ≤ kyFan id Z := by
  intro μ hμ
  set E : Set ℝ := {r | ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ ∧ kyFan id Z = r}
  have hE_ne : E.Nonempty := by
    obtain ⟨Z0, hZ0_m, hZ0_l⟩ := exists_rv_with_law μ
    exact ⟨kyFan id Z0, Z0, hZ0_m, hZ0_l, rfl⟩
  have hE_bdd : BddBelow E := ⟨0, fun r ⟨Z, _, _, hZ⟩ => hZ ▸ kyFan_nonneg id Z⟩
  set εstar := sInf E
  have hε_nonneg : 0 ≤ εstar := le_csInf hE_ne (fun r ⟨Z, _, _, hZ⟩ => hZ ▸ kyFan_nonneg id Z)
  have hε_le_one : εstar ≤ 1 := by
    obtain ⟨Z0, hZ0_m, hZ0_l⟩ := exists_rv_with_law μ
    exact le_trans (csInf_le hE_bdd ⟨Z0, hZ0_m, hZ0_l, rfl⟩) (kyFan_le_one id Z0)
  have hle_all : ∀ Z : ℝ → ℝ, Measurable Z → lam.map Z = μ → εstar ≤ kyFan id Z :=
    fun Z hZm hZl => csInf_le hE_bdd ⟨Z, hZm, hZl, rfl⟩
  -- Case 1: εstar = 1
  by_cases hε1 : εstar = 1
  · obtain ⟨Z0, hZ0_m, hZ0_l⟩ := exists_rv_with_law μ
    refine ⟨Z0, hZ0_m, hZ0_l, fun Z hZm hZl => ?_⟩
    calc kyFan id Z0 ≤ 1 := kyFan_le_one id Z0
      _ = εstar := hε1.symm
      _ ≤ kyFan id Z := hle_all Z hZm hZl
  -- Case 2: εstar = 0
  by_cases hε0 : εstar = 0
  · have hμ_eq_lam : μ = lam := by
      apply Measure.ext_of_Iic
      intro x
      have happrox : ∀ n : ℕ, ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ ∧
          lam {ω | 1 / ((n : ℝ) + 1) ≤ |ω - Z ω|} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        intro n
        have hlt : εstar < 1 / ((n : ℝ) + 1) := by rw [hε0]; positivity
        obtain ⟨r, ⟨Z, hZm, hZl, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hE_ne hlt
        exact ⟨Z, hZm, hZl, (kyFan_mem_of_lt hr_lt).2⟩
      have h1 : (μ (Set.Iic x)).toReal ≤ (lam (Set.Iic x)).toReal := by
        by_contra hlt; push Not at hlt
        have hrc := cdf_right_continuous lam x
        rw [Metric.tendsto_nhdsWithin_nhds] at hrc
        obtain ⟨δ, hδ, hδ_spec⟩ := hrc (((μ (Set.Iic x)).toReal - (lam (Set.Iic x)).toReal) / 2) (by linarith)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ (show (0 : ℝ) < ((μ (Set.Iic x)).toReal - (lam (Set.Iic x)).toReal) / 2 by linarith))
        obtain ⟨Z, hZm, hZl, hZ_kf⟩ := happrox n
        let η := 1 / ((n : ℝ) + 1)
        have hη_pos : 0 < η := by positivity
        have hη_lt1 : η < δ := lt_of_lt_of_le hn (min_le_left _ _)
        have hη_lt2 : η < ((μ (Set.Iic x)).toReal - (lam (Set.Iic x)).toReal) / 2 := lt_of_lt_of_le hn (min_le_right _ _)
        have hsub : Z ⁻¹' Set.Iic x ⊆ Set.Iic (x + η) ∪ {ω | η ≤ |ω - Z ω|} := by
          intro ω hω
          by_cases hbad : η ≤ |ω - Z ω|
          · exact Or.inr hbad
          · push Not at hbad
            left
            simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
            have := (abs_lt.mp hbad).2
            linarith
        have hmeas_le : μ (Set.Iic x) ≤ lam (Set.Iic (x + η)) + ENNReal.ofReal η := by
          calc μ (Set.Iic x) = (lam.map Z) (Set.Iic x) := by rw [hZl]
            _ = lam (Z ⁻¹' Set.Iic x) := Measure.map_apply hZm measurableSet_Iic
            _ ≤ lam (Set.Iic (x + η) ∪ {ω | η ≤ |ω - Z ω|}) := measure_mono hsub
            _ ≤ lam (Set.Iic (x + η)) + lam {ω | η ≤ |ω - Z ω|} := measure_union_le _ _
            _ ≤ lam (Set.Iic (x + η)) + ENNReal.ofReal η := add_le_add le_rfl hZ_kf
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, ENNReal.ofReal_ne_top⟩) hmeas_le
        rw [ENNReal.toReal_add (lam_ne_top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (le_of_lt hη_pos)] at htr
        have hclose := hδ_spec (show x + η ∈ Set.Ioi x by simp; linarith)
          (by rw [Real.dist_eq]; simpa [abs_of_pos hη_pos] using hη_lt1)
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      have h2 : (lam (Set.Iic x)).toReal ≤ (μ (Set.Iic x)).toReal := by
        by_contra hlt; push Not at hlt
        have hrc := cdf_right_continuous μ x
        rw [Metric.tendsto_nhdsWithin_nhds] at hrc
        obtain ⟨δ, hδ, hδ_spec⟩ := hrc (((lam (Set.Iic x)).toReal - (μ (Set.Iic x)).toReal) / 2) (by linarith)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ (show (0 : ℝ) < ((lam (Set.Iic x)).toReal - (μ (Set.Iic x)).toReal) / 2 by linarith))
        obtain ⟨Z, hZm, hZl, hZ_kf⟩ := happrox n
        let η := 1 / ((n : ℝ) + 1)
        have hη_pos : 0 < η := by positivity
        have hη_lt1 : η < δ := lt_of_lt_of_le hn (min_le_left _ _)
        have hη_lt2 : η < ((lam (Set.Iic x)).toReal - (μ (Set.Iic x)).toReal) / 2 := lt_of_lt_of_le hn (min_le_right _ _)
        have hsub : Set.Iic x ⊆ Z ⁻¹' Set.Iic (x + η) ∪ {ω | η ≤ |ω - Z ω|} := by
          intro ω hω
          by_cases hbad : η ≤ |ω - Z ω|
          · exact Or.inr hbad
          · push Not at hbad
            left
            simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
            have := (abs_lt.mp hbad).1
            linarith
        have hmeas_le : lam (Set.Iic x) ≤ μ (Set.Iic (x + η)) + ENNReal.ofReal η := by
          calc lam (Set.Iic x)
              ≤ lam (Z ⁻¹' Set.Iic (x + η) ∪ {ω | η ≤ |ω - Z ω|}) := measure_mono hsub
            _ ≤ lam (Z ⁻¹' Set.Iic (x + η)) + lam {ω | η ≤ |ω - Z ω|} := measure_union_le _ _
            _ = (lam.map Z) (Set.Iic (x + η)) + lam {ω | η ≤ |ω - Z ω|} := by rw [Measure.map_apply hZm measurableSet_Iic]
            _ = μ (Set.Iic (x + η)) + lam {ω | η ≤ |ω - Z ω|} := by rw [hZl]
            _ ≤ μ (Set.Iic (x + η)) + ENNReal.ofReal η := add_le_add le_rfl hZ_kf
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩) hmeas_le
        rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (le_of_lt hη_pos)] at htr
        have hclose := hδ_spec (show x + η ∈ Set.Ioi x by simp; linarith)
          (by rw [Real.dist_eq]; simpa [abs_of_pos hη_pos] using hη_lt1)
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      have heq := le_antisymm h1 h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal (lam_ne_top _), heq]
    refine ⟨id, measurable_id, by rw [Measure.map_id, hμ_eq_lam], fun Z _ _ => ?_⟩
    have h0 : kyFan id id ≤ 0 := by
      apply kyFan_le_of_forall_gt
      intro ε hε
      refine ⟨hε, ?_⟩
      have hempty : {ω : ℝ | ε ≤ |id ω - id ω|} = ∅ := by
        ext ω; simp only [id_eq, sub_self, abs_zero, Set.mem_empty_iff_false, iff_false]
        exact not_le.mpr hε
      rw [hempty, measure_empty]
      exact bot_le
    exact le_trans h0 (kyFan_nonneg id Z)
  -- Main Case: 0 < εstar < 1
  have hε_pos : 0 < εstar := lt_of_le_of_ne hε_nonneg (Ne.symm hε0)
  have hε_lt1 : εstar < 1 := lt_of_le_of_ne hε_le_one hε1
  have hseq_exists : ∀ n : ℕ, ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ ∧
      lam {ω | εstar + 1 / ((n : ℝ) + 1) ≤ |ω - Z ω|} ≤ ENNReal.ofReal (εstar + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hlt : εstar < εstar + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨Z, hZm, hZl, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hE_ne hlt
    exact ⟨Z, hZm, hZl, (kyFan_mem_of_lt hr_lt).2⟩
  choose Zn hZn_m hZn_l hZn_kf using hseq_exists
  let εn : ℕ → ℝ := fun n => εstar + 1 / ((n : ℝ) + 1)
  let An : ℕ → Set ℝ := fun n => {ω | |ω - Zn n ω| < εn n}
  let Fn : ℕ → ℝ → ℝ := fun n t => (lam (An n ∩ Set.Iic t)).toReal
  let Gn : ℕ → ℝ → ℝ := fun n x => (lam (An n ∩ Zn n ⁻¹' Set.Iic x)).toReal
  have hFn_bounds : ∀ n t, Fn n t ∈ Set.Icc (0 : ℝ) 1 := fun n t =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (lam_le_one _)⟩
  have hGn_bounds : ∀ n x, Gn n x ∈ Set.Icc (0 : ℝ) 1 := fun n x =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (lam_le_one _)⟩
  have hFn_mono : ∀ n, Monotone (Fn n) := fun n => cumMeas_mono (An n)
  have hFn_lip : ∀ n s t, s ≤ t → Fn n t - Fn n s ≤ t - s := fun n s t h => cumMeas_lipschitz (An n) h
  have hFn_zero : ∀ n, Fn n 0 = 0 := fun n => cumMeas_zero (An n)
  have hFn_one_ge : ∀ n, 1 - εn n ≤ Fn n 1 := by
    intro n
    have hcomp : An n ∪ {ω | εn n ≤ |ω - Zn n ω|} = Set.univ := by
      ext ω
      simp only [An, Set.mem_union, Set.mem_univ, iff_true]
      exact lt_or_ge |ω - Zn n ω| (εn n)
    have h1 : (1 : ENNReal) ≤ lam (An n) + ENNReal.ofReal (εn n) := by
      calc (1 : ENNReal) = lam Set.univ := lam_univ.symm
        _ = lam (An n ∪ {ω | εn n ≤ |ω - Zn n ω|}) := by rw [hcomp]
        _ ≤ lam (An n) + lam {ω | εn n ≤ |ω - Zn n ω|} := measure_union_le _ _
        _ ≤ lam (An n) + ENNReal.ofReal (εn n) := add_le_add le_rfl (hZn_kf n)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (lam_ne_top _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by dsimp [εn]; positivity)] at htr
    have heq : Fn n 1 = (lam (An n)).toReal := cumMeas_one (An n)
    linarith
  have hGn_mono : ∀ n, Monotone (Gn n) := by
    intro n x y hxy
    exact ENNReal.toReal_mono (lam_ne_top _) (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iic_subset_Iic.mpr hxy))))
  have hGn_diff_le : ∀ n x y, x ≤ y → Gn n y - Gn n x ≤ (μ (Set.Ioc x y)).toReal := by
    intro n x y hxy
    have hsub : An n ∩ Zn n ⁻¹' Set.Iic y ⊆ (An n ∩ Zn n ⁻¹' Set.Iic x) ∪ Zn n ⁻¹' Set.Ioc x y := by
      intro ω ⟨hωA, hωy⟩
      by_cases hωx : Zn n ω ≤ x
      · exact Or.inl ⟨hωA, hωx⟩
      · exact Or.inr ⟨not_le.mp hωx, hωy⟩
    have h1 : lam (An n ∩ Zn n ⁻¹' Set.Iic y) ≤ lam (An n ∩ Zn n ⁻¹' Set.Iic x) + μ (Set.Ioc x y) := by
      calc lam (An n ∩ Zn n ⁻¹' Set.Iic y)
          ≤ lam ((An n ∩ Zn n ⁻¹' Set.Iic x) ∪ Zn n ⁻¹' Set.Ioc x y) := measure_mono hsub
        _ ≤ lam (An n ∩ Zn n ⁻¹' Set.Iic x) + lam (Zn n ⁻¹' Set.Ioc x y) := measure_union_le _ _
        _ = lam (An n ∩ Zn n ⁻¹' Set.Iic x) + (lam.map (Zn n)) (Set.Ioc x y) := by rw [Measure.map_apply (hZn_m n) measurableSet_Ioc]
        _ = lam (An n ∩ Zn n ⁻¹' Set.Iic x) + μ (Set.Ioc x y) := by rw [hZn_l n]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, measure_ne_top μ _⟩) h1
    rw [ENNReal.toReal_add (lam_ne_top _) (measure_ne_top μ _)] at htr
    linarith
  have hGn_le_μ : ∀ n x, Gn n x ≤ (μ (Set.Iic x)).toReal := by
    intro n x
    have h1 : lam (An n ∩ Zn n ⁻¹' Set.Iic x) ≤ μ (Set.Iic x) := by
      calc lam (An n ∩ Zn n ⁻¹' Set.Iic x) ≤ lam (Zn n ⁻¹' Set.Iic x) := measure_mono Set.inter_subset_right
        _ = (lam.map (Zn n)) (Set.Iic x) := (Measure.map_apply (hZn_m n) measurableSet_Iic).symm
        _ = μ (Set.Iic x) := by rw [hZn_l n]
    exact ENNReal.toReal_mono (measure_ne_top μ _) h1
  have hGn_le_Fn1 : ∀ n x, Gn n x ≤ Fn n 1 := by
    intro n x
    rw [show Fn n 1 = (lam (An n)).toReal from cumMeas_one (An n)]
    exact ENNReal.toReal_mono (lam_ne_top _) (measure_mono Set.inter_subset_left)
  have hFn1_sub_Gn : ∀ n x, Fn n 1 - Gn n x ≤ (μ (Set.Ioi x)).toReal := by
    intro n x
    have hsub : An n ⊆ (An n ∩ Zn n ⁻¹' Set.Iic x) ∪ Zn n ⁻¹' Set.Ioi x := by
      intro ω hωA
      by_cases hx : Zn n ω ≤ x
      · exact Or.inl ⟨hωA, hx⟩
      · exact Or.inr (not_le.mp hx)
    have h1 : lam (An n) ≤ lam (An n ∩ Zn n ⁻¹' Set.Iic x) + μ (Set.Ioi x) := by
      calc lam (An n) ≤ lam ((An n ∩ Zn n ⁻¹' Set.Iic x) ∪ Zn n ⁻¹' Set.Ioi x) := measure_mono hsub
        _ ≤ lam (An n ∩ Zn n ⁻¹' Set.Iic x) + lam (Zn n ⁻¹' Set.Ioi x) := measure_union_le _ _
        _ = lam (An n ∩ Zn n ⁻¹' Set.Iic x) + μ (Set.Ioi x) := by rw [← Measure.map_apply (hZn_m n) measurableSet_Ioi, hZn_l n]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, measure_ne_top μ _⟩) h1
    rw [ENNReal.toReal_add (lam_ne_top _) (measure_ne_top μ _)] at htr
    have heq : Fn n 1 = (lam (An n)).toReal := cumMeas_one (An n)
    linarith
  have hFn_le_Gn : ∀ n t, Fn n t ≤ Gn n (t + εn n) := by
    intro n t
    apply ENNReal.toReal_mono (lam_ne_top _)
    apply measure_mono
    intro ω ⟨hωA, hωt⟩
    refine ⟨hωA, ?_⟩
    have h1 : |ω - Zn n ω| < εn n := hωA
    have h2 : ω ≤ t := hωt
    have := (abs_lt.mp h1).1
    change Zn n ω ≤ t + εn n
    linarith
  have hGn_le_Fn : ∀ n t, Gn n (t - εn n) ≤ Fn n t := by
    intro n t
    apply ENNReal.toReal_mono (lam_ne_top _)
    apply measure_mono
    intro ω ⟨hωA, hωt⟩
    refine ⟨hωA, ?_⟩
    have h1 : |ω - Zn n ω| < εn n := hωA
    have h2 : Zn n ω ≤ t - εn n := hωt
    have := (abs_lt.mp h1).2
    change ω ≤ t
    linarith
  -- Step B: Extract a convergent subsequence on ℚ via SeqCompactSpace
  let seq : ℕ → (ℚ → Set.Icc (0 : ℝ) 1) × (ℚ → Set.Icc (0 : ℝ) 1) :=
    fun n => (fun q => ⟨Fn n q, hFn_bounds n q⟩, fun q => ⟨Gn n q, hGn_bounds n q⟩)
  obtain ⟨⟨F0_sub, G0_sub⟩, -, φ, hφ_mono, hφ_tendsto⟩ :=
    SeqCompactSpace.isSeqCompact_univ (x := seq) (fun _ => Set.mem_univ _)
  let F0 : ℚ → ℝ := fun q => (F0_sub q).1
  let G0 : ℚ → ℝ := fun q => (G0_sub q).1
  have hF0_tendsto : ∀ q : ℚ, Tendsto (fun k => Fn (φ k) q) atTop (𝓝 (F0 q)) := by
    intro q
    have h1 := ((continuous_apply q).comp continuous_fst).continuousAt.tendsto.comp hφ_tendsto
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hG0_tendsto : ∀ q : ℚ, Tendsto (fun k => Gn (φ k) q) atTop (𝓝 (G0 q)) := by
    intro q
    have h1 := ((continuous_apply q).comp continuous_snd).continuousAt.tendsto.comp hφ_tendsto
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hF0_tendsto_1 : Tendsto (fun k => Fn (φ k) 1) atTop (𝓝 (F0 1)) := by
    simpa using hF0_tendsto 1
  have hF0_mono : Monotone F0 := fun p q hpq =>
    le_of_tendsto_of_tendsto (hF0_tendsto p) (hF0_tendsto q)
      (Eventually.of_forall fun k => hFn_mono (φ k) (by exact_mod_cast hpq))
  have hF0_lip : ∀ p q : ℚ, p ≤ q → F0 q - F0 p ≤ (q : ℝ) - (p : ℝ) := fun p q hpq =>
    le_of_tendsto ((hF0_tendsto q).sub (hF0_tendsto p))
      (Eventually.of_forall fun k => hFn_lip (φ k) p q (by exact_mod_cast hpq))
  have hF0_zero : F0 0 = 0 := by
    have h1 := hF0_tendsto 0
    have h2 : (fun k => Fn (φ k) (0 : ℚ)) = fun _ => (0 : ℝ) := by
      ext k; simp [hFn_zero]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hF0_one_ge : 1 - εstar ≤ F0 1 := by
    have hεφ : Tendsto (fun k => 1 - εn (φ k)) atTop (𝓝 (1 - εstar)) := by
      have hinv : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have : (fun k => 1 - εn (φ k)) = fun k => 1 - εstar - 1 / (((φ k : ℕ) : ℝ) + 1) := by
        ext k; dsimp [εn]; ring
      rw [this]
      simpa using tendsto_const_nhds.sub hinv
    exact le_of_tendsto_of_tendsto hεφ hF0_tendsto_1 (Eventually.of_forall fun k => hFn_one_ge (φ k))
  have hG0_mono : Monotone G0 := fun p q hpq =>
    le_of_tendsto_of_tendsto (hG0_tendsto p) (hG0_tendsto q)
      (Eventually.of_forall fun k => hGn_mono (φ k) (by exact_mod_cast hpq))
  have hG0_diff_le : ∀ p q : ℚ, p ≤ q → G0 q - G0 p ≤ (μ (Set.Ioc (p : ℝ) q)).toReal := fun p q hpq =>
    le_of_tendsto ((hG0_tendsto q).sub (hG0_tendsto p))
      (Eventually.of_forall fun k => hGn_diff_le (φ k) p q (by exact_mod_cast hpq))
  have hG0_le_μ : ∀ q : ℚ, G0 q ≤ (μ (Set.Iic (q : ℝ))).toReal := fun q =>
    le_of_tendsto (hG0_tendsto q) (Eventually.of_forall fun k => hGn_le_μ (φ k) q)
  have hG0_nonneg : ∀ q : ℚ, 0 ≤ G0 q := fun q => (G0_sub q).2.1
  have hG0_le_F01 : ∀ q : ℚ, G0 q ≤ F0 1 := fun q =>
    le_of_tendsto_of_tendsto (hG0_tendsto q) hF0_tendsto_1
      (Eventually.of_forall fun k => hGn_le_Fn1 (φ k) q)
  have hF01_sub_G0 : ∀ q : ℚ, F0 1 - G0 q ≤ (μ (Set.Ioi (q : ℝ))).toReal := fun q =>
    le_of_tendsto (hF0_tendsto_1.sub (hG0_tendsto q))
      (Eventually.of_forall fun k => hFn1_sub_Gn (φ k) q)
  -- Define F and G on ℝ
  let F : ℝ → ℝ := fun t => sInf {y : ℝ | ∃ q : ℚ, t < (q : ℝ) ∧ y = F0 q}
  let G : ℝ → ℝ := fun x => sInf {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G0 q}
  have hF_ne : ∀ t, {y : ℝ | ∃ q : ℚ, t < (q : ℝ) ∧ y = F0 q}.Nonempty := fun t =>
    let ⟨q, hq⟩ := exists_rat_gt t; ⟨F0 q, q, hq, rfl⟩
  have hF_bdd : ∀ t, BddBelow {y : ℝ | ∃ q : ℚ, t < (q : ℝ) ∧ y = F0 q} := fun _ =>
    ⟨0, fun _ ⟨q, _, hq⟩ => hq ▸ (F0_sub q).2.1⟩
  have hG_ne : ∀ x, {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G0 q}.Nonempty := fun x =>
    let ⟨q, hq⟩ := exists_rat_gt x; ⟨G0 q, q, hq, rfl⟩
  have hG_bdd : ∀ x, BddBelow {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G0 q} := fun _ =>
    ⟨0, fun _ ⟨q, _, hq⟩ => hq ▸ hG0_nonneg q⟩
  have hF_rat : ∀ q : ℚ, F q = F0 q := by
    intro q
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (q : ℝ) < q + (F q - F0 q) / 2 by linarith)
      have h1 : F q ≤ F0 r := csInf_le (hF_bdd q) ⟨r, hr1, rfl⟩
      have h2 : F0 r - F0 q ≤ (r : ℝ) - (q : ℝ) := hF0_lip q r (by exact_mod_cast le_of_lt hr1)
      linarith
    · exact le_csInf (hF_ne q) fun _ ⟨r, hr, hreq⟩ => hreq ▸ hF0_mono (by exact_mod_cast le_of_lt hr)
  have hF_mono : Monotone F := by
    intro s t hst
    exact csInf_le_csInf (hF_bdd s) (hF_ne t) fun y ⟨q, hq, hy⟩ => ⟨q, lt_of_le_of_lt hst hq, hy⟩
  have hF_lip : ∀ s t, s ≤ t → F t - F s ≤ t - s := by
    intro s t hst
    by_contra hlt; push Not at hlt
    let δ := ((F t - F s) - (t - s)) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show s < s + δ by linarith)
    obtain ⟨_, ⟨p', hp', rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (hF_ne s) (show F s < F s + δ by linarith)
    let p0 := min p' p
    have hp0_gt : s < (p0 : ℝ) := by
      dsimp [p0]; rw [Rat.cast_min]; exact lt_min hp' hp1
    have hp0_lt : (p0 : ℝ) < s + δ := lt_of_le_of_lt (by exact_mod_cast min_le_right p' p) hp2
    have hFp0_lt : F0 p0 < F s + δ := lt_of_le_of_lt (hF0_mono (min_le_left p' p)) hy_lt
    obtain ⟨q0, hq0_gt, hq0_lt⟩ := exists_rat_btwn (show t < t + δ by linarith)
    by_cases h1 : (p0 : ℝ) ≤ t
    · have hp0_le_q0 : p0 ≤ q0 := by exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hq0_gt)
      have hFt_le_q0 : F t ≤ F0 q0 := csInf_le (hF_bdd t) ⟨q0, hq0_gt, rfl⟩
      have hlip := hF0_lip p0 q0 hp0_le_q0
      dsimp [δ] at hq0_lt hp0_lt hFp0_lt
      linarith
    · push Not at h1
      have hFt_le_p0 : F t ≤ F0 p0 := csInf_le (hF_bdd t) ⟨p0, h1, rfl⟩
      dsimp [δ] at hFp0_lt
      linarith
  have hF0_eq : F 0 = 0 := by
    have h0 := hF_rat 0
    rw [Rat.cast_zero, hF0_zero] at h0
    exact h0
  have hF1_eq : F 1 = F0 1 := by
    have h1 := hF_rat 1
    rw [Rat.cast_one] at h1
    exact h1
  set M := F 1
  have hM_ge : 1 - εstar ≤ M := by rw [← hF1_eq] at hF0_one_ge; exact hF0_one_ge
  have hM_pos : 0 < M := by linarith
  have hM_le1 : M ≤ 1 := by rw [hF1_eq]; exact (F0_sub 1).2.2
  have hG_mono : Monotone G := by
    intro x y hxy
    exact csInf_le_csInf (hG_bdd x) (hG_ne y) fun z ⟨q, hq, hz⟩ => ⟨q, lt_of_le_of_lt hxy hq, hz⟩
  have hG_nonneg : ∀ x, 0 ≤ G x := fun x => le_csInf (hG_ne x) fun _ ⟨q, _, hq⟩ => hq ▸ hG0_nonneg q
  have hG_le_M : ∀ x, G x ≤ M := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact le_trans (csInf_le (hG_bdd x) ⟨q, hq, rfl⟩) (hF1_eq ▸ hG0_le_F01 q)
  have hG_rc : ∀ x, Tendsto G (𝓝[>] x) (𝓝 (G x)) := by
    intro x
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (hG_ne x) (show G x < G x + η by linarith)
    refine ⟨(q : ℝ) - x, sub_pos.mpr hq, fun y hy hdist => ?_⟩
    simp only [Set.mem_Ioi] at hy
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_of_pos (sub_pos.mpr hy)] at hdist
    have hy_lt : y < (q : ℝ) := by linarith
    have h1 : G x ≤ G y := hG_mono (le_of_lt hy)
    have h2 : G y ≤ G0 q := csInf_le (hG_bdd y) ⟨q, hy_lt, rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hG_diff_le : ∀ x y, x ≤ y → G y - G x ≤ (μ (Set.Ioc x y)).toReal := by
    intro x y hxy
    by_contra hlt; push Not at hlt
    let η := (G y - G x - (μ (Set.Ioc x y)).toReal) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    have hrc_y := cdf_right_continuous μ y
    rw [Metric.tendsto_nhdsWithin_nhds] at hrc_y
    obtain ⟨δy, hδy, hδy_spec⟩ := hrc_y η hη
    obtain ⟨_, ⟨p1, hp1, rfl⟩, hp1_lt⟩ := exists_lt_of_csInf_lt (hG_ne x) (show G x < G x + η by linarith)
    obtain ⟨p2, hp2_gt, _⟩ := exists_rat_btwn (show x < x + δy by linarith)
    let p := min p1 p2
    have hp_gt : x < (p : ℝ) := by dsimp [p]; rw [Rat.cast_min]; exact lt_min hp1 hp2_gt
    have hGp_lt : G0 p < G x + η := lt_of_le_of_lt (hG0_mono (min_le_left p1 p2)) hp1_lt
    by_cases hpy : (p : ℝ) ≤ y
    · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show y < y + δy by linarith)
      have hpq : p ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt hpy hq_gt)
      have hGy_le : G y ≤ G0 q := csInf_le (hG_bdd y) ⟨q, hq_gt, rfl⟩
      have hdiff := hG0_diff_le p q hpq
      have hμ_sub : (μ (Set.Ioc (p : ℝ) q)).toReal ≤ (μ (Set.Iic (q : ℝ))).toReal - (μ (Set.Iic x)).toReal := by
        have hsub : Set.Ioc (p : ℝ) q ⊆ Set.Iic (q : ℝ) \ Set.Iic x := fun z ⟨hz1, hz2⟩ =>
          ⟨hz2, not_le.mpr (lt_trans hp_gt hz1)⟩
        have hdisj : Disjoint (Set.Iic x) (Set.Iic (q : ℝ) \ Set.Iic x) := disjoint_sdiff_self_right
        have hunion : Set.Iic x ∪ (Set.Iic (q : ℝ) \ Set.Iic x) = Set.Iic (q : ℝ) :=
          Set.union_sdiff_cancel (Set.Iic_subset_Iic.mpr (le_trans hxy (le_of_lt hq_gt)))
        have hm := measure_union (μ := μ) hdisj (measurableSet_Iic.diff measurableSet_Iic)
        rw [hunion] at hm
        have htr : (μ (Set.Iic (q : ℝ))).toReal = (μ (Set.Iic x)).toReal + (μ (Set.Iic (q : ℝ) \ Set.Iic x)).toReal := by
          rw [hm, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        have hm2 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        linarith
      have hμ_xy : (μ (Set.Ioc x y)).toReal = (μ (Set.Iic y)).toReal - (μ (Set.Iic x)).toReal := by
        have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := Set.disjoint_left.mpr fun z h1 h2 => not_lt.mpr h1 h2.1
        have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy
        have hm := measure_union (μ := μ) hdisj measurableSet_Ioc
        rw [hunion] at hm
        rw [hm, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        ring
      have hclose := hδy_spec (show (q : ℝ) ∈ Set.Ioi y from hq_gt)
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]; linarith)
      rw [Real.dist_eq, abs_lt] at hclose
      dsimp [η] at hGp_lt hclose
      linarith
    · push Not at hpy
      have hGy_le : G y ≤ G0 p := csInf_le (hG_bdd y) ⟨p, hpy, rfl⟩
      have hnonneg : 0 ≤ (μ (Set.Ioc x y)).toReal := ENNReal.toReal_nonneg
      dsimp [η] at hGp_lt
      linarith
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have hle : ∀ x, G x ≤ (μ (Set.Iic (x + 1))).toReal := by
      intro x
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + 1 by linarith)
      calc G x ≤ G0 q := csInf_le (hG_bdd x) ⟨q, hq1, rfl⟩
        _ ≤ (μ (Set.Iic (q : ℝ))).toReal := hG0_le_μ q
        _ ≤ (μ (Set.Iic (x + 1))).toReal := cdf_mono μ (le_of_lt hq2)
    have htop_b : Tendsto (fun x : ℝ => (μ (Set.Iic (x + 1))).toReal) atBot (𝓝 0) :=
      (cdf_tendsto_atBot μ).comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_b hG_nonneg hle
  have hG_top : Tendsto G atTop (𝓝 M) := by
    have hge : ∀ x, M - (μ (Set.Ioi x)).toReal ≤ G x := by
      intro x
      have h1 : ∀ q : ℚ, x < (q : ℝ) → M - (μ (Set.Ioi x)).toReal ≤ G0 q := by
        intro q hq
        have h2 := hF01_sub_G0 q
        have h3 : (μ (Set.Ioi (q : ℝ))).toReal ≤ (μ (Set.Ioi x)).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ioi_subset_Ioi (le_of_lt hq)))
        rw [← hF1_eq] at h2
        linarith
      exact le_csInf (hG_ne x) fun _ ⟨q, hq, hqeq⟩ => hqeq ▸ h1 q hq
    have hμ_ioi : Tendsto (fun x : ℝ => (μ (Set.Ioi x)).toReal) atTop (𝓝 0) := by
      have heq : (fun x : ℝ => (μ (Set.Ioi x)).toReal) = fun x => 1 - (μ (Set.Iic x)).toReal := by
        ext x
        have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) :=
          Set.disjoint_left.mpr fun z h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
        have hunion : Set.Iic x ∪ Set.Ioi x = Set.univ := Set.Iic_union_Ioi
        have hm := measure_union (μ := μ) hdisj measurableSet_Ioi
        rw [hunion, measure_univ] at hm
        have htr : (1 : ℝ) = (μ (Set.Iic x)).toReal + (μ (Set.Ioi x)).toReal := by
          simpa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] using congrArg ENNReal.toReal hm
        linarith
      rw [heq]
      have ht := cdf_tendsto_atTop μ
      rw [measure_univ, ENNReal.toReal_one] at ht
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have hlo : Tendsto (fun x : ℝ => M - (μ (Set.Ioi x)).toReal) atTop (𝓝 M) := by
      simpa using tendsto_const_nhds.sub hμ_ioi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds hge hG_le_M
  have hF_le_G : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ G (t + εstar) := by
    intro t _
    apply le_csInf (hG_ne (t + εstar))
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t < (q : ℝ) - εstar by linarith)
    have hFr_le_Gq : F0 r ≤ G0 q := by
      apply le_of_tendsto_of_tendsto (hF0_tendsto r) (hG0_tendsto q)
      have hinv : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hev : ∀ᶠ k in atTop, 1 / (((φ k : ℕ) : ℝ) + 1) < (q : ℝ) - (r : ℝ) - εstar :=
        hinv.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev] with k hk
      exact le_trans (hFn_le_Gn (φ k) r) (hGn_mono (φ k) (by dsimp [εn]; linarith))
    exact le_trans (csInf_le (hF_bdd t) ⟨r, hr1, rfl⟩) hFr_le_Gq
  have hG_le_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s < t - εstar, G s ≤ F t := by
    intro t _ s hs
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show s < t - εstar by linarith)
    have hGq1_le_Ft : G0 q1 ≤ F t := by
      apply le_csInf (hF_ne t)
      rintro _ ⟨q2, hq2, rfl⟩
      apply le_of_tendsto_of_tendsto (hG0_tendsto q1) (hF0_tendsto q2)
      have hinv : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hev : ∀ᶠ k in atTop, 1 / (((φ k : ℕ) : ℝ) + 1) < (q2 : ℝ) - (q1 : ℝ) - εstar :=
        hinv.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev] with k hk
      exact le_trans (hGn_mono (φ k) (by dsimp [εn]; linarith)) (hGn_le_Fn (φ k) q2)
    exact le_trans (csInf_le (hG_bdd s) ⟨q1, hq1_gt, rfl⟩) hGq1_le_Ft
  -- Step C: Construct A ⊆ (0, 1) with ValidOn F G εstar 1
  obtain ⟨A, hA_meas, hA_sub, hA_vol, hA_up, hA_lo⟩ :=
    exists_valid_set hε_pos hF_mono hF_lip hF0_eq hG_mono hF_le_G hG_le_F
  -- Step D: Build Y on A and Aᶜ
  let Y1 : ℝ → ℝ := fun ω => quantile G M (cumMeas A ω)
  have hY1_meas : Measurable Y1 :=
    (quantile_measurable hG_mono hG_rc hG_bot hG_top).comp (cumMeas_continuous A).measurable
  have hY1_map : ∀ x, ((lam.restrict A).map Y1) (Set.Iic x) = ENNReal.ofReal (G x) := by
    intro x
    have hcomp : (lam.restrict A).map Y1 = ((lam.restrict A).map (cumMeas A)).map (quantile G M) := by
      rw [Measure.map_map (quantile_measurable hG_mono hG_rc hG_bot hG_top) (cumMeas_continuous A).measurable]
      rfl
    rw [hcomp, map_cumMeas_eq_volume A, hA_vol,
      map_quantile_Iic hG_mono hG_rc hG_bot hG_top hG_le_M x]
  let H2 : ℝ → ℝ := fun x => (μ (Set.Iic x)).toReal - G x
  have hH2_mono : Monotone H2 := by
    intro x y hxy
    have h1 := hG_diff_le x y hxy
    have hμ_xy : (μ (Set.Ioc x y)).toReal = (μ (Set.Iic y)).toReal - (μ (Set.Iic x)).toReal := by
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := Set.disjoint_left.mpr fun z h1 h2 => not_lt.mpr h1 h2.1
      have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy
      have hm := measure_union (μ := μ) hdisj measurableSet_Ioc
      rw [hunion] at hm
      rw [hm, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      ring
    dsimp [H2]
    linarith
  have hH2_rc : ∀ x, Tendsto H2 (𝓝[>] x) (𝓝 (H2 x)) := fun x =>
    (cdf_right_continuous μ x).sub (hG_rc x)
  have hH2_bot : Tendsto H2 atBot (𝓝 0) := by
    simpa using (cdf_tendsto_atBot μ).sub hG_bot
  have hH2_top : Tendsto H2 atTop (𝓝 (1 - M)) := by
    have ht := cdf_tendsto_atTop μ
    rw [measure_univ, ENNReal.toReal_one] at ht
    exact ht.sub hG_top
  have hH2_nonneg : ∀ x, 0 ≤ H2 x := by
    intro x
    have hle : G x ≤ (μ (Set.Iic x)).toReal := by
      by_contra hlt; push Not at hlt
      have hrc := cdf_right_continuous μ x
      rw [Metric.tendsto_nhdsWithin_nhds] at hrc
      obtain ⟨δ, hδ, hδ_spec⟩ := hrc (G x - (μ (Set.Iic x)).toReal) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
      have h1 : G x ≤ G0 q := csInf_le (hG_bdd x) ⟨q, hq1, rfl⟩
      have h2 : G0 q ≤ (μ (Set.Iic (q : ℝ))).toReal := hG0_le_μ q
      have hclose := hδ_spec hq1 (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    dsimp [H2]; linarith
  have hH2_le : ∀ x, H2 x ≤ 1 - M := by
    intro x
    exact ge_of_tendsto hH2_top ((eventually_ge_atTop x).mono fun y hy => hH2_mono hy)
  have hAc_vol : (lam Aᶜ).toReal = 1 - M := by
    have hm := measure_union (μ := lam) disjoint_compl_right hA_meas.compl
    rw [Set.union_compl_self, lam_univ] at hm
    have htr : (1 : ℝ) = (lam A).toReal + (lam Aᶜ).toReal := by
      simpa [ENNReal.toReal_add (lam_ne_top _) (lam_ne_top _)] using congrArg ENNReal.toReal hm
    linarith
  let Y2 : ℝ → ℝ := fun ω => quantile H2 (1 - M) (cumMeas Aᶜ ω)
  have hY2_meas : Measurable Y2 :=
    (quantile_measurable hH2_mono hH2_rc hH2_bot hH2_top).comp (cumMeas_continuous Aᶜ).measurable
  have hY2_map : ∀ x, ((lam.restrict Aᶜ).map Y2) (Set.Iic x) = ENNReal.ofReal (H2 x) := by
    intro x
    by_cases hM1 : M = 1
    · have hH20 : H2 x = 0 := le_antisymm (by linarith [hH2_le x]) (hH2_nonneg x)
      have hAc0 : lam Aᶜ = 0 := by
        rw [← ENNReal.ofReal_toReal (lam_ne_top Aᶜ), hAc_vol, hM1, sub_self, ENNReal.ofReal_zero]
      rw [hH20, ENNReal.ofReal_zero, Measure.map_apply hY2_meas measurableSet_Iic,
        Measure.restrict_apply (hY2_meas measurableSet_Iic)]
      exact measure_mono_null Set.inter_subset_right hAc0
    · have hcomp : (lam.restrict Aᶜ).map Y2 = ((lam.restrict Aᶜ).map (cumMeas Aᶜ)).map (quantile H2 (1 - M)) := by
        rw [Measure.map_map (quantile_measurable hH2_mono hH2_rc hH2_bot hH2_top) (cumMeas_continuous Aᶜ).measurable]
        rfl
      rw [hcomp, map_cumMeas_eq_volume Aᶜ, hAc_vol,
        map_quantile_Iic hH2_mono hH2_rc hH2_bot hH2_top hH2_le x]
  classical
  let Y : ℝ → ℝ := A.piecewise Y1 Y2
  have hY_meas : Measurable Y := hY1_meas.piecewise hA_meas hY2_meas
  have hY_law : lam.map Y = μ := by
    have : IsFiniteMeasure (lam.map Y) := by
      constructor; rw [Measure.map_apply hY_meas MeasurableSet.univ]; simp
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply hY_meas measurableSet_Iic]
    have hsplit : Y ⁻¹' Set.Iic x = (Y1 ⁻¹' Set.Iic x ∩ A) ∪ (Y2 ⁻¹' Set.Iic x ∩ Aᶜ) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [Y, Set.piecewise, hω]
      · simp [Y, Set.piecewise, hω]
    have hdisj : Disjoint (Y1 ⁻¹' Set.Iic x ∩ A) (Y2 ⁻¹' Set.Iic x ∩ Aᶜ) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    rw [hsplit, measure_union hdisj ((hY2_meas measurableSet_Iic).inter hA_meas.compl),
      ← Measure.restrict_apply (hY1_meas measurableSet_Iic),
      ← Measure.restrict_apply (hY2_meas measurableSet_Iic),
      ← Measure.map_apply hY1_meas measurableSet_Iic,
      ← Measure.map_apply hY2_meas measurableSet_Iic,
      hY1_map x, hY2_map x, ← ENNReal.ofReal_add (hG_nonneg x) (hH2_nonneg x)]
    have : G x + H2 x = (μ (Set.Iic x)).toReal := by dsimp [H2]; ring
    rw [this, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hY_kf : kyFan id Y ≤ εstar := by
    apply kyFan_le_of_forall_gt
    intro ε hε
    refine ⟨lt_trans hε_pos hε, ?_⟩
    have hbadA_null : lam ({ω | ω ∈ A ∧ εstar < |ω - Y1 ω|}) = 0 := by
      let B0 := {ω | ω ∈ A ∧ (cumMeas A ω ≤ 0 ∨ M ≤ cumMeas A ω)}
      let Bq : ℚ → Set ℝ := fun q => {ω | ω ∈ A ∧ cumMeas A ω = G q}
      have hsub : {ω | ω ∈ A ∧ εstar < |ω - Y1 ω|} ⊆ B0 ∪ (⋃ q : ℚ, Bq q) := by
        intro ω ⟨hωA, hω_bad⟩
        by_cases hmid : cumMeas A ω ∈ Set.Ioo 0 M
        · right
          have hω01 : ω ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (hA_sub hωA).1, le_of_lt (hA_sub hωA).2⟩
          have hY1_le : Y1 ω ≤ ω + εstar :=
            (quantile_le_iff hG_mono hG_rc hG_bot hG_top hmid (ω + εstar)).mpr (hA_up ω hω01)
          have hlt_lo : Y1 ω < ω - εstar := by
            by_contra hge; push Not at hge
            have : |ω - Y1 ω| ≤ εstar := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_lo
          refine Set.mem_iUnion.mpr ⟨q, hωA, ?_⟩
          have h1 : cumMeas A ω ≤ G q :=
            (quantile_le_iff hG_mono hG_rc hG_bot hG_top hmid q).mp (le_of_lt hq1)
          have h2 : G q ≤ cumMeas A ω := hA_lo ω hω01 q hq2
          exact le_antisymm h1 h2
        · left
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hmid
          exact ⟨hωA, hmid⟩
      have hB0_null : lam B0 = 0 := by
        have h1 : B0 = cumMeas A ⁻¹' (Set.Iic 0 ∪ Set.Ici M) ∩ A := by
          ext ω; simp [B0]; tauto
        rw [h1, ← Measure.restrict_apply ((cumMeas_continuous A).measurable (measurableSet_Iic.union measurableSet_Ici)),
          ← Measure.map_apply (cumMeas_continuous A).measurable (measurableSet_Iic.union measurableSet_Ici),
          map_cumMeas_eq_volume A, hA_vol,
          Measure.restrict_apply (measurableSet_Iic.union measurableSet_Ici)]
        have hempty : (Set.Iic 0 ∪ Set.Ici M) ∩ Set.Ioo 0 M = ∅ := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1 | h1, h2, h3⟩ <;> linarith
        rw [hempty, measure_empty]
      have hBq_null : ∀ q : ℚ, lam (Bq q) = 0 := by
        intro q
        have h1 : Bq q = cumMeas A ⁻¹' {G q} ∩ A := by ext ω; simp [Bq, and_comm]
        rw [h1, ← Measure.restrict_apply ((cumMeas_continuous A).measurable (measurableSet_singleton _)),
          ← Measure.map_apply (cumMeas_continuous A).measurable (measurableSet_singleton _),
          map_cumMeas_eq_volume A, hA_vol, Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      exact measure_mono_null hsub (measure_union_null hB0_null (measure_iUnion_null hBq_null))
    have hsub_all : {ω | ε ≤ |ω - Y ω|} ⊆ {ω | ω ∈ A ∧ εstar < |ω - Y1 ω|} ∪ Aᶜ := by
      intro ω hω
      by_cases hωA : ω ∈ A
      · left
        refine ⟨hωA, ?_⟩
        have : Y ω = Y1 ω := by simp [Y, hωA]
        rw [← this]
        exact lt_of_lt_of_le hε hω
      · exact Or.inr hωA
    calc lam {ω | ε ≤ |ω - Y ω|}
        ≤ lam ({ω | ω ∈ A ∧ εstar < |ω - Y1 ω|} ∪ Aᶜ) := measure_mono hsub_all
      _ ≤ lam {ω | ω ∈ A ∧ εstar < |ω - Y1 ω|} + lam Aᶜ := measure_union_le _ _
      _ = lam Aᶜ := by rw [hbadA_null, zero_add]
      _ = ENNReal.ofReal (1 - M) := by rw [← ENNReal.ofReal_toReal (lam_ne_top Aᶜ), hAc_vol]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨Y, hY_meas, hY_law, fun Z hZm hZl => le_trans hY_kf (hle_all Z hZm hZl)⟩

end OMA.Mo35695Proof

theorem OMA.solution : type_of% @OMA.S_mo_35695.main :=
  OMA.Mo35695Proof.main_proof
