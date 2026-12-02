import OMAStatements.S_mo_94599

-- Problem: elliptic system;  bounds on $v$ when $u$ is small
-- Upstream: formal-conjectures statements/mo-94599.lean:0 (declaration OMA.S_mo_94599.main)
-- Credit: @ding

private lemma neg_laplacian_mul_sin (a x : ℝ) :
    -Laplacian.laplacian (fun t : ℝ => a * Real.sin t) x = a * Real.sin x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun t : ℝ => a * Real.sin t) = fun t => a * Real.cos t := by
    ext t
    exact ((Real.hasDerivAt_sin t).const_mul a).deriv
  rw [h1]
  have h2 : deriv (fun t : ℝ => a * Real.cos t) x = a * (-Real.sin x) :=
    ((Real.hasDerivAt_cos x).const_mul a).deriv
  rw [h2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  constructor
  · intro E _ _ _ Ω F G hΩ u v huv C hC
    rcases hΩ with ⟨hΩ_open, _, hΩ_bdd⟩
    rcases huv with ⟨_, _, hu_cont, hv_cont, hbdry, hpos⟩
    let K : Set E := closure Ω ∩ v ⁻¹' Set.Ici C
    have hK_closed : IsClosed K :=
      hv_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hK_compact : IsCompact K :=
      hΩ_bdd.isCompact_closure.of_isClosed_subset hK_closed Set.inter_subset_left
    have hK_sub : K ⊆ Ω := by
      intro x hx
      by_contra hxΩ
      have hx_fr : x ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨hx.1, hxΩ⟩
      have hv0 : v x = 0 := (hbdry x hx_fr).2
      have hCx : C ≤ v x := hx.2
      linarith
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx _
      by_contra hvc
      have hxK : x ∈ K := ⟨subset_closure hx, le_of_not_ge hvc⟩
      rw [hK_empty] at hxK
      exact hxK
    · have hu_K : ContinuousOn u K := hu_cont.mono Set.inter_subset_left
      obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn hK_ne hu_K
      have hu₀_pos : 0 < u x₀ := (hpos x₀ (hK_sub hx₀K)).1
      refine ⟨u x₀, hu₀_pos, ?_⟩
      intro x hx hux
      by_contra hvc
      have hxK : x ∈ K := ⟨subset_closure hx, le_of_not_ge hvc⟩
      have hle : u x₀ ≤ u x := hx₀min hxK
      linarith
  · intro hall
    let Ω : Set ℝ := Set.Ioo (0 : ℝ) Real.pi
    have hΩ : OMA.S_mo_94599.Domain Ω := by
      refine ⟨isOpen_Ioo, ?_, Metric.isBounded_Ioo 0 Real.pi⟩
      exact ⟨⟨Real.pi / 2, by constructor <;> linarith [Real.pi_pos]⟩, isPreconnected_Ioo⟩
    obtain ⟨C, ε, hC, hε, hbound⟩ := hall ℝ Ω (fun u _ => u) (fun _ v => v) hΩ
    let u : ℝ → ℝ := fun x => (ε / 2) * Real.sin x
    let v : ℝ → ℝ := fun x => (2 * C) * Real.sin x
    have hsolves : OMA.S_mo_94599.Solves Ω (fun u _ => u) (fun _ v => v) u v := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (contDiff_const.mul Real.contDiff_sin).contDiffOn
      · exact (contDiff_const.mul Real.contDiff_sin).contDiffOn
      · exact (continuous_const.mul Real.continuous_sin).continuousOn
      · exact (continuous_const.mul Real.continuous_sin).continuousOn
      · intro x hx
        rw [frontier_Ioo Real.pi_pos] at hx
        rcases hx with rfl | rfl
        · simp [u, v]
        · simp [u, v]
      · intro x hx
        have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
        refine ⟨by positivity, by positivity, ?_, ?_⟩
        · exact neg_laplacian_mul_sin (ε / 2) x
        · exact neg_laplacian_mul_sin (2 * C) x
    have hmem : Real.pi / 2 ∈ Ω := by
      constructor <;> linarith [Real.pi_pos]
    have hu_lt : u (Real.pi / 2) < ε := by
      dsimp [u]
      rw [Real.sin_pi_div_two]
      linarith
    have hv_le : v (Real.pi / 2) ≤ C := hbound u v hsolves (Real.pi / 2) hmem hu_lt
    dsimp [v] at hv_le
    rw [Real.sin_pi_div_two] at hv_le
    linarith
