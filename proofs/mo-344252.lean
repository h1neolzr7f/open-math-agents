import OMAStatements.S_mo_344252

-- Problem: Strong approximation, Chinese remainder theorem and surjectivity of reduction
-- Upstream: formal-conjectures statements/mo-344252.lean:0 (declaration OMA.S_mo_344252.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_344252_proof

open OMA.S_mo_344252

private lemma reduce_surjective (m : ℕ+) : Function.Surjective (reduce m) := by
  intro M
  have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  set aN : ℕ := (M.1 0 0).val
  set bN : ℕ := (M.1 0 1).val
  set cN : ℕ := (M.1 1 0).val + (m : ℕ)
  set dN : ℕ := (M.1 1 1).val
  have hcN : cN ≠ 0 := by
    dsimp [cN]
    exact Nat.ne_of_gt (Nat.add_pos_right _ m.pos)
  have ha_cast : (aN : ZMod (m : ℕ)) = M.1 0 0 := by
    simp [aN]
  have hb_cast : (bN : ZMod (m : ℕ)) = M.1 0 1 := by
    simp [bN]
  have hc_cast : (cN : ZMod (m : ℕ)) = M.1 1 0 := by
    simp [cN]
  have hd_cast : (dN : ZMod (m : ℕ)) = M.1 1 1 := by
    simp [dN]
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.2
  have hdvd_det : ((m : ℕ) : ℤ) ∣ (aN : ℤ) * (dN : ℤ) - (bN : ℤ) * (cN : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha_cast, hb_cast, hc_cast, hd_cast, hdetM, sub_self]
  rcases hdvd_det with ⟨t, ht⟩
  have hdet_eq : (aN : ℤ) * (dN : ℤ) - (bN : ℤ) * (cN : ℤ) = 1 + ((m : ℕ) : ℤ) * t := by
    linarith
  set S : Finset ℕ := cN.primeFactors.filter (fun p => ¬ p ∣ aN)
  set k : ℕ := ∏ p ∈ S, p
  have hcop : Nat.Coprime (aN + k * (m : ℕ)) cN := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpd⟩
    have hpa : p ∣ aN + k * (m : ℕ) := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ cN := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    by_cases hpa0 : p ∣ aN
    · have hpkm : p ∣ k * (m : ℕ) := (Nat.dvd_add_right hpa0).mp hpa
      rcases hp.dvd_mul.mp hpkm with hpk | hpm
      · rcases (hp.prime.dvd_finsetProd_iff _).mp hpk with ⟨q, hqS, hpq⟩
        have hq_mem : q ∈ cN.primeFactors := (Finset.mem_filter.mp hqS).1
        have hq_ndvd : ¬ q ∣ aN := (Finset.mem_filter.mp hqS).2
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        exact hq_ndvd (hpq_eq ▸ hpa0)
      · have hp1_int : (p : ℤ) ∣ 1 := by
          have h1 : (p : ℤ) ∣ (aN : ℤ) := Int.ofNat_dvd.mpr hpa0
          have h2 : (p : ℤ) ∣ (cN : ℤ) := Int.ofNat_dvd.mpr hpc
          have h3 : (p : ℤ) ∣ ((m : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpm
          have heq : (1 : ℤ) = (aN : ℤ) * (dN : ℤ) - (bN : ℤ) * (cN : ℤ) - ((m : ℕ) : ℤ) * t := by
            linarith
          rw [heq]
          exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _))
            (dvd_mul_of_dvd_left h3 _)
        exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1_int)
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpc, hcN⟩, hpa0⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem id hpS
      have hpkm : p ∣ k * (m : ℕ) := dvd_mul_of_dvd_left hpk _
      exact hpa0 ((Nat.dvd_add_left hpkm).mp hpa)
  have hbez : ((aN : ℤ) + (k : ℤ) * ((m : ℕ) : ℤ)) * Nat.gcdA (aN + k * (m : ℕ)) cN +
      (cN : ℤ) * Nat.gcdB (aN + k * (m : ℕ)) cN = 1 := by
    have h := Nat.gcd_eq_gcd_ab (aN + k * (m : ℕ)) cN
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linarith
  set s : ℤ := t + (k : ℤ) * (dN : ℤ)
  set u : ℤ := Nat.gcdA (aN + k * (m : ℕ)) cN * s
  set v : ℤ := Nat.gcdB (aN + k * (m : ℕ)) cN * s
  have huv : ((aN : ℤ) + (k : ℤ) * ((m : ℕ) : ℤ)) * u + (cN : ℤ) * v = s := by
    dsimp [u, v]
    linear_combination s * hbez
  let A_mat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(aN : ℤ) + (k : ℤ) * ((m : ℕ) : ℤ), (bN : ℤ) + v * ((m : ℕ) : ℤ);
       (cN : ℤ), (dN : ℤ) - u * ((m : ℕ) : ℤ)]
  have hA_det : A_mat.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet_eq - ((m : ℕ) : ℤ) * huv
  refine ⟨⟨A_mat, hA_det⟩, ?_⟩
  apply Subtype.ext
  ext i j
  change ((A_mat i j : ℤ) : ZMod (m : ℕ)) = M.1 i j
  fin_cases i <;> fin_cases j <;> simp [A_mat, ha_cast, hb_cast, hc_cast, hd_cast]

private lemma lcm_pos (S : Finset ℕ+) : 0 < S.lcm (fun n => (n : ℕ)) := by
  refine Nat.pos_of_ne_zero ?_
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero a.ne_zero ih

private lemma denseRange_embed (hsurj : ∀ m : ℕ+, Function.Surjective (reduce m)) :
    DenseRange embed := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨B, hBU⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  rcases hV B.1 hBU with ⟨S, u, hu, hpi⟩
  let N : ℕ+ := ⟨S.lcm (fun n => (n : ℕ)), lcm_pos S⟩
  rcases hsurj N (B.1 N) with ⟨A, hA⟩
  refine ⟨embed A, ?_, A, rfl⟩
  apply hpi
  intro n hn
  have hdiv : (n : ℕ) ∣ (N : ℕ) := Finset.dvd_lcm hn
  have heq : (embed A).1 n = B.1 n := by
    apply Subtype.ext
    ext i j
    have hcomp := B.2 n N hdiv i j
    rw [← hA] at hcomp
    rw [← hcomp]
    change ((A.1 i j : ℤ) : ZMod (n : ℕ)) =
      (ZMod.castHom hdiv (ZMod (n : ℕ))) ((A.1 i j : ℤ) : ZMod (N : ℕ))
    rw [map_intCast]
  rw [heq]
  exact (hu n hn).2

end OMA.S_mo_344252_proof

theorem OMA.solution : type_of% @OMA.S_mo_344252.main :=
  ⟨fun _ => OMA.S_mo_344252_proof.reduce_surjective,
   OMA.S_mo_344252_proof.denseRange_embed⟩
