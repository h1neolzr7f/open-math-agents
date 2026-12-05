import OMAStatements.S_mo_288103

namespace Mo288103Disproof

abbrev E3 := OMA.S_mo_288103.E 3

noncomputable def mkVec (a b c d : ℝ) : E3 :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp] lemma mkVec_0 (a b c d : ℝ) : mkVec a b c d 0 = a := rfl
@[simp] lemma mkVec_1 (a b c d : ℝ) : mkVec a b c d 1 = b := rfl
@[simp] lemma mkVec_2 (a b c d : ℝ) : mkVec a b c d 2 = c := rfl
@[simp] lemma mkVec_3 (a b c d : ℝ) : mkVec a b c d 3 = d := rfl

noncomputable def rotFun (α β : ℝ) (x : E3) : E3 :=
  mkVec
    (Real.cos α * x 0 - Real.sin α * x 1)
    (Real.sin α * x 0 + Real.cos α * x 1)
    (Real.cos β * x 2 - Real.sin β * x 3)
    (Real.sin β * x 2 + Real.cos β * x 3)

lemma rotFun_add (α β : ℝ) (x y : E3) :
    rotFun α β (x + y) = rotFun α β x + rotFun α β y := by
  ext i
  fin_cases i <;> simp [rotFun] <;> ring

lemma rotFun_smul (α β c : ℝ) (x : E3) :
    rotFun α β (c • x) = c • rotFun α β x := by
  ext i
  fin_cases i <;> simp [rotFun] <;> ring

lemma rotFun_comp (α₁ β₁ α₂ β₂ : ℝ) (x : E3) :
    rotFun α₁ β₁ (rotFun α₂ β₂ x) = rotFun (α₁ + α₂) (β₁ + β₂) x := by
  ext i
  fin_cases i <;> simp [rotFun, Real.cos_add, Real.sin_add] <;> ring

lemma rotFun_zero (x : E3) : rotFun 0 0 x = x := by
  ext i
  fin_cases i <;> simp [rotFun]

lemma norm_sq_E3 (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  change ∑ i : Fin 4, ‖x i‖ ^ 2 = _
  rw [Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

lemma rotFun_norm (α β : ℝ) (x : E3) : ‖rotFun α β x‖ = ‖x‖ := by
  have hsq : ‖rotFun α β x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    simp only [rotFun, mkVec_0, mkVec_1, mkVec_2, mkVec_3]
    calc
      (Real.cos α * x 0 - Real.sin α * x 1) ^ 2 + (Real.sin α * x 0 + Real.cos α * x 1) ^ 2 +
          (Real.cos β * x 2 - Real.sin β * x 3) ^ 2 + (Real.sin β * x 2 + Real.cos β * x 3) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * (x 0 ^ 2 + x 1 ^ 2) +
          (Real.cos β ^ 2 + Real.sin β ^ 2) * (x 2 ^ 2 + x 3 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
  nlinarith [norm_nonneg (rotFun α β x), norm_nonneg x]

noncomputable def rot (α β : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotFun α β
  invFun := rotFun (-α) (-β)
  map_add' := rotFun_add α β
  map_smul' := rotFun_smul α β
  left_inv x := by rw [rotFun_comp]; simp [rotFun_zero]
  right_inv x := by rw [rotFun_comp]; simp [rotFun_zero]
  norm_map' := rotFun_norm α β

lemma rot_apply (α β : ℝ) (x : E3) : rot α β x = rotFun α β x := rfl

lemma rot_zero : rot 0 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  exact rotFun_zero x

lemma rot_mul (α₁ β₁ α₂ β₂ : ℝ) : rot α₁ β₁ * rot α₂ β₂ = rot (α₁ + α₂) (β₁ + β₂) := by
  apply LinearIsometryEquiv.ext
  intro x
  exact rotFun_comp α₁ β₁ α₂ β₂ x

lemma rot_pow (α β : ℝ) (k : ℕ) : (rot α β) ^ k = rot ((k : ℝ) * α) ((k : ℝ) * β) := by
  induction k with
  | zero => simp [rot_zero]
  | succ k ih =>
    rw [pow_succ, ih, rot_mul]
    congr 1 <;> push_cast <;> ring

lemma inner_E3 (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply]
  change ∑ i : Fin 4, inner ℝ (x i) (y i) = _
  rw [Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_rot (α β : ℝ) (x : E3) :
    inner ℝ x (rot α β x) =
      Real.cos α * (x 0 ^ 2 + x 1 ^ 2) + Real.cos β * (x 2 ^ 2 + x 3 ^ 2) := by
  rw [inner_E3, rot_apply]
  simp only [rotFun, mkVec_0, mkVec_1, mkVec_2, mkVec_3]
  ring

noncomputable def g : E3 ≃ₗᵢ[ℝ] E3 := rot (2 * Real.pi / 5) (4 * Real.pi / 5)

noncomputable def Γ : Subgroup (E3 ≃ₗᵢ[ℝ] E3) := Subgroup.zpowers g

lemma g_pow_five : g ^ (5 : ℕ) = 1 := by
  rw [g, rot_pow]
  have h1 : ((5 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi := by push_cast; ring
  have h2 : ((5 : ℕ) : ℝ) * (4 * Real.pi / 5) = 2 * Real.pi + 2 * Real.pi := by push_cast; ring
  rw [h1, h2]
  ext x i
  fin_cases i <;>
    simp [rot_apply, rotFun, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_two_pi, Real.sin_two_pi]

lemma mem_Γ_eq_pow {h : E3 ≃ₗᵢ[ℝ] E3} (hh : h ∈ Γ) : ∃ k : Fin 5, h = g ^ (k : ℕ) := by
  obtain ⟨m, rfl⟩ := hh
  have hr0 : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
  have hr5 : m % 5 < 5 := Int.emod_lt_of_pos m (by norm_num)
  refine ⟨⟨(m % 5).toNat, by omega⟩, ?_⟩
  have hm : m = m % 5 + 5 * (m / 5) := (Int.emod_add_mul_ediv m 5).symm
  have hg5 : g ^ (5 : ℤ) = 1 := by exact_mod_cast g_pow_five
  dsimp only
  conv_lhs => rw [hm]
  rw [zpow_add, zpow_mul, hg5, one_zpow, mul_one]
  have htoNat : ((m % 5).toNat : ℤ) = m % 5 := Int.toNat_of_nonneg hr0
  conv_lhs => rw [← htoNat]
  rw [zpow_natCast]

lemma Γ_finite : (Γ : Set (E3 ≃ₗᵢ[ℝ] E3)).Finite := by
  refine (Set.finite_range (fun k : Fin 5 => g ^ (k : ℕ))).subset ?_
  intro h hh
  obtain ⟨k, rfl⟩ := mem_Γ_eq_pow hh
  exact ⟨k, rfl⟩

lemma cos_lt_one_of_pos_of_lt_pi {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) :
    Real.cos t < 1 := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hsq : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith [sq_pos_of_pos hsin]

lemma cos_two_pi_div_five_lt_one : Real.cos (2 * Real.pi / 5) < 1 :=
  cos_lt_one_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma cos_four_pi_div_five_lt_one : Real.cos (4 * Real.pi / 5) < 1 :=
  cos_lt_one_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma cos_two_pi_div_five_add_cos_four_pi_div_five_neg :
    Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) < 0 := by
  have h1 : 2 * Real.pi / 5 = 3 * Real.pi / 5 - Real.pi / 5 := by ring
  have h2 : 4 * Real.pi / 5 = 3 * Real.pi / 5 + Real.pi / 5 := by ring
  have h3 : 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 := by ring
  have hsum : Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) =
      - (2 * Real.cos (2 * Real.pi / 5) * Real.cos (Real.pi / 5)) := by
    have hc : Real.cos (3 * Real.pi / 5) = -Real.cos (2 * Real.pi / 5) := by
      rw [h3, Real.cos_pi_sub]
    conv_lhs => rw [h1, h2, Real.cos_sub, Real.cos_add, hc]
    ring
  rw [hsum]
  have hc1 : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc2 : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  nlinarith

lemma cos_angles_props (k : Fin 5) (hk : k ≠ 0) :
    Real.cos ((k : ℕ) * (2 * Real.pi / 5)) < 1 ∧
    Real.cos ((k : ℕ) * (4 * Real.pi / 5)) < 1 ∧
    Real.cos ((k : ℕ) * (2 * Real.pi / 5)) + Real.cos ((k : ℕ) * (4 * Real.pi / 5)) =
      Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) := by
  have h6 : Real.cos (6 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have h8 : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have h12 : Real.cos (12 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 12 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have h16 : Real.cos (16 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
    rw [show 16 * Real.pi / 5 = 6 * Real.pi / 5 + 2 * Real.pi by ring, Real.cos_add_two_pi, h6]
  fin_cases k
  · exact absurd rfl hk
  · dsimp only
    simp only [Nat.cast_one, one_mul]
    exact ⟨cos_two_pi_div_five_lt_one, cos_four_pi_div_five_lt_one, trivial⟩
  · have e1 : ((2 : ℕ) : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
    have e2 : ((2 : ℕ) : ℝ) * (4 * Real.pi / 5) = 8 * Real.pi / 5 := by push_cast; ring
    change Real.cos (((2 : ℕ) : ℝ) * (2 * Real.pi / 5)) < 1 ∧
      Real.cos (((2 : ℕ) : ℝ) * (4 * Real.pi / 5)) < 1 ∧
      Real.cos (((2 : ℕ) : ℝ) * (2 * Real.pi / 5)) + Real.cos (((2 : ℕ) : ℝ) * (4 * Real.pi / 5)) = _
    rw [e1, e2, h8]
    exact ⟨cos_four_pi_div_five_lt_one, cos_two_pi_div_five_lt_one, add_comm _ _⟩
  · have e1 : ((3 : ℕ) : ℝ) * (2 * Real.pi / 5) = 6 * Real.pi / 5 := by push_cast; ring
    have e2 : ((3 : ℕ) : ℝ) * (4 * Real.pi / 5) = 12 * Real.pi / 5 := by push_cast; ring
    change Real.cos (((3 : ℕ) : ℝ) * (2 * Real.pi / 5)) < 1 ∧
      Real.cos (((3 : ℕ) : ℝ) * (4 * Real.pi / 5)) < 1 ∧
      Real.cos (((3 : ℕ) : ℝ) * (2 * Real.pi / 5)) + Real.cos (((3 : ℕ) : ℝ) * (4 * Real.pi / 5)) = _
    rw [e1, e2, h6, h12]
    exact ⟨cos_four_pi_div_five_lt_one, cos_two_pi_div_five_lt_one, add_comm _ _⟩
  · have e1 : ((4 : ℕ) : ℝ) * (2 * Real.pi / 5) = 8 * Real.pi / 5 := by push_cast; ring
    have e2 : ((4 : ℕ) : ℝ) * (4 * Real.pi / 5) = 16 * Real.pi / 5 := by push_cast; ring
    change Real.cos (((4 : ℕ) : ℝ) * (2 * Real.pi / 5)) < 1 ∧
      Real.cos (((4 : ℕ) : ℝ) * (4 * Real.pi / 5)) < 1 ∧
      Real.cos (((4 : ℕ) : ℝ) * (2 * Real.pi / 5)) + Real.cos (((4 : ℕ) : ℝ) * (4 * Real.pi / 5)) = _
    rw [e1, e2, h8, h16]
    exact ⟨cos_two_pi_div_five_lt_one, cos_four_pi_div_five_lt_one, rfl⟩

noncomputable def p : E3 := mkVec 1 0 0 0

noncomputable def q : E3 := mkVec (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2) 0

lemma p_mem_sphere : p ∈ Metric.sphere (0 : E3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖p‖ ^ 2 = 1 := by
    rw [norm_sq_E3]; simp [p]
  nlinarith [norm_nonneg p]

lemma q_mem_sphere : q ∈ Metric.sphere (0 : E3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖q‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    simp only [q, mkVec_0, mkVec_1, mkVec_2, mkVec_3]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg q]

lemma inner_p_gp : inner ℝ p (g p) = Real.cos (2 * Real.pi / 5) := by
  rw [g, inner_rot]
  simp [p]

lemma g_ne_one : g ≠ 1 := by
  intro hg
  have h1 : inner ℝ p (g p) = 1 := by
    rw [hg]
    change inner ℝ p p = 1
    rw [inner_E3]
    simp [p]
  linarith [inner_p_gp, cos_two_pi_div_five_lt_one]

lemma Γ_ne_bot : Γ ≠ ⊥ := by
  intro hbot
  have hg : g ∈ Γ := Subgroup.mem_zpowers g
  rw [hbot, Subgroup.mem_bot] at hg
  exact g_ne_one hg

lemma Γ_free : ∀ h ∈ Γ, ∀ x ∈ Metric.sphere (0 : E3) 1, h x = x → h = 1 := by
  intro h hh x hx hfix
  obtain ⟨k, rfl⟩ := mem_Γ_eq_pow hh
  by_cases hk : k = 0
  · subst hk; simp
  · exfalso
    obtain ⟨hc1, hc2, _⟩ := cos_angles_props k hk
    have hnorm : ‖x‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hx
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
      rw [← norm_sq_E3, hnorm, one_pow]
    have hinner1 : inner ℝ x ((g ^ (k : ℕ)) x) = 1 := by
      rw [hfix, inner_E3]
      linarith
    have hinner2 : inner ℝ x ((g ^ (k : ℕ)) x) =
        Real.cos ((k : ℕ) * (2 * Real.pi / 5)) * (x 0 ^ 2 + x 1 ^ 2) +
        Real.cos ((k : ℕ) * (4 * Real.pi / 5)) * (x 2 ^ 2 + x 3 ^ 2) := by
      rw [g, rot_pow, inner_rot]
    have ha : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    have hb : 0 ≤ x 2 ^ 2 + x 3 ^ 2 := by positivity
    by_cases ha0 : 0 < x 0 ^ 2 + x 1 ^ 2
    · nlinarith
    · have haeq : x 0 ^ 2 + x 1 ^ 2 = 0 := by linarith
      have hb1 : x 2 ^ 2 + x 3 ^ 2 = 1 := by linarith
      nlinarith

lemma r_p_lt_pi_div_two : OMA.S_mo_288103.r Γ p < Real.pi / 2 := by
  change sInf {d | ∃ h ∈ Γ, h ≠ 1 ∧ d = Real.arccos (inner ℝ p (h p))} < Real.pi / 2
  have hbdd : BddBelow {d | ∃ h ∈ Γ, h ≠ 1 ∧ d = Real.arccos (inner ℝ p (h p))} := by
    refine ⟨0, ?_⟩
    rintro d ⟨h, _, _, rfl⟩
    exact Real.arccos_nonneg _
  have hmem : Real.arccos (inner ℝ p (g p)) ∈
      {d | ∃ h ∈ Γ, h ≠ 1 ∧ d = Real.arccos (inner ℝ p (h p))} :=
    ⟨g, Subgroup.mem_zpowers g, g_ne_one, rfl⟩
  have hle : sInf {d | ∃ h ∈ Γ, h ≠ 1 ∧ d = Real.arccos (inner ℝ p (h p))} ≤
      Real.arccos (inner ℝ p (g p)) := csInf_le hbdd hmem
  rw [inner_p_gp, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hle
  linarith [Real.pi_pos]

lemma pi_div_two_le_r_q : Real.pi / 2 ≤ OMA.S_mo_288103.r Γ q := by
  change Real.pi / 2 ≤ sInf {d | ∃ h ∈ Γ, h ≠ 1 ∧ d = Real.arccos (inner ℝ q (h q))}
  refine le_csInf ⟨Real.arccos (inner ℝ q (g q)), g, Subgroup.mem_zpowers g, g_ne_one, rfl⟩ ?_
  rintro d ⟨h, hh, hne, rfl⟩
  obtain ⟨k, rfl⟩ := mem_Γ_eq_pow hh
  have hk : k ≠ 0 := by
    intro hk0
    apply hne
    subst hk0
    simp
  obtain ⟨_, _, hsum⟩ := cos_angles_props k hk
  have hinner : inner ℝ q ((g ^ (k : ℕ)) q) =
      (Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5)) / 2 := by
    rw [g, rot_pow, inner_rot]
    simp only [q, mkVec_0, mkVec_1, mkVec_2, mkVec_3, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hneg : inner ℝ q ((g ^ (k : ℕ)) q) ≤ 0 := by
    rw [hinner]
    linarith [cos_two_pi_div_five_add_cos_four_pi_div_five_neg]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have harcsin : Real.arcsin (inner ℝ q ((g ^ (k : ℕ)) q)) ≤ 0 :=
    Real.arcsin_nonpos.mpr hneg
  linarith

end Mo288103Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro hmain
  have heq := hmain 3 (by norm_num)
    Mo288103Disproof.Γ
    Mo288103Disproof.Γ_ne_bot
    Mo288103Disproof.Γ_finite
    Mo288103Disproof.Γ_free
    Mo288103Disproof.p
    Mo288103Disproof.p_mem_sphere
    Mo288103Disproof.q
    Mo288103Disproof.q_mem_sphere
  linarith [Mo288103Disproof.r_p_lt_pi_div_two, Mo288103Disproof.pi_div_two_le_r_q]
