import OMAStatements.S_mo_332514

-- Problem: Interpretation of determinants on commutative rings
-- Upstream: formal-conjectures statements/mo-332514.lean:0 (declaration OMA.S_mo_332514.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ e
  refine ⟨fun f => ?_, fun S _ φ A => ?_⟩
  · have hg : exteriorPower.ιMulti R n =
        (LinearMap.toSpanSingleton R (⋀[R]^n M) (exteriorPower.ιMulti R n e)).compAlternatingMap
          e.det := by
      refine Module.Basis.ext_alternating e fun v hv => ?_
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
      change exteriorPower.ιMulti R n (e ∘ σ) =
        e.det (e ∘ σ) • exteriorPower.ιMulti R n e
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm, e.det_self, smul_assoc, one_smul]
    apply exteriorPower.alternatingMapLinearEquiv.symm.injective
    refine AlternatingMap.ext fun v => ?_
    simp only [exteriorPower.alternatingMapLinearEquiv_symm_apply,
      LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hmap := DFunLike.congr_fun (exteriorPower.map_comp_ιMulti (n := n) f) v
    have h1 := DFunLike.congr_fun hg (f ∘ v)
    have h2 := DFunLike.congr_fun hg v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply,
      AlternatingMap.compLinearMap_apply] at hmap h1 h2
    rw [hmap]
    change exteriorPower.ιMulti R n (f ∘ v) = LinearMap.det f • exteriorPower.ιMulti R n v
    rw [h1, h2, e.det_comp, mul_smul]
  · exact Matrix.GeneralLinearGroup.map_det φ A
