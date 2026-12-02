import OMAStatements.S_mo_484483

-- Problem: Graded isomorphisms of quadratic quotients of tensor algebras (MathOverflow 484483)
-- Credit: @h1neolzr7f

namespace OMA.Mo484483Proof

open TensorAlgebra OMA.S_mo_484483

/-- Square-zero extension `k ⊕ V` with `V * V = 0`, avoiding `kᵐᵒᵖ` module instances. -/
private structure SqZero (k V : Type) where
  fst : k
  snd : V

private lemma SqZero.ext {k V : Type} {x y : SqZero k V}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance {k V : Type} [Field k] [AddCommGroup V] [Module k V] : Ring (SqZero k V) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  one := ⟨1, 0⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := SqZero.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := SqZero.ext (zero_add _) (zero_add _)
  add_zero x := SqZero.ext (add_zero _) (add_zero _)
  nsmul_zero x := SqZero.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := SqZero.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := SqZero.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := SqZero.ext
    (by change ((n.succ : ℕ) : ℤ) • x.fst = (n : ℤ) • x.fst + x.fst
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n.succ : ℕ) : ℤ) • x.snd = (n : ℤ) • x.snd + x.snd
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := SqZero.ext
    (by change Int.negSucc n • x.fst = -(((n.succ : ℕ) : ℤ) • x.fst)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • x.snd = -(((n.succ : ℕ) : ℤ) • x.snd)
        rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := SqZero.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := SqZero.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm x y := SqZero.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := SqZero.ext (mul_add _ _ _) (by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    rw [smul_add, add_smul]
    abel)
  right_distrib x y z := SqZero.ext (add_mul _ _ _) (by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    rw [add_smul, smul_add]
    abel)
  zero_mul x := SqZero.ext (zero_mul _) (by change (0 : k) • x.snd + x.fst • (0 : V) = 0; simp)
  mul_zero x := SqZero.ext (mul_zero _) (by change x.fst • (0 : V) + (0 : k) • x.snd = 0; simp)
  mul_assoc x y z := SqZero.ext (mul_assoc _ _ _) (by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [mul_comm z.fst x.fst, mul_comm z.fst y.fst]
    abel)
  one_mul x := SqZero.ext (one_mul _) (by change (1 : k) • x.snd + x.fst • (0 : V) = x.snd; simp)
  mul_one x := SqZero.ext (mul_one _) (by change x.fst • (0 : V) + (1 : k) • x.snd = x.snd; simp)

private instance {k V : Type} [Field k] [AddCommGroup V] [Module k V] :
    Algebra k (SqZero k V) where
  smul c x := ⟨c * x.fst, c • x.snd⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => SqZero.ext rfl (by change (0 : V) = a • (0 : V) + b • (0 : V); simp)
      map_zero' := rfl
      map_add' := fun a b => SqZero.ext rfl (by change (0 : V) = 0 + 0; simp) }
  commutes' c x := SqZero.ext (mul_comm _ _)
    (by change c • x.snd + x.fst • (0 : V) = x.fst • (0 : V) + c • x.snd; simp)
  smul_def' c x := SqZero.ext rfl
    (by change c • x.snd = c • x.snd + x.fst • (0 : V); simp)

private def inrSqZero {k V : Type} [Field k] [AddCommGroup V] [Module k V] :
    V →ₗ[k] SqZero k V where
  toFun v := ⟨0, v⟩
  map_add' x y := SqZero.ext (by change (0 : k) = 0 + 0; simp) rfl
  map_smul' c x := SqZero.ext (by change (0 : k) = c * 0; simp) rfl

private lemma inrSqZero_mul {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v w : V) :
    inrSqZero (k := k) v * inrSqZero (k := k) w = 0 := by
  apply SqZero.ext
  · change (0 : k) * 0 = 0; simp
  · change (0 : k) • w + (0 : k) • v = 0; simp

private lemma mem_quadratic_ker_sqZero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {I : Ideal (TensorAlgebra k V)} (hI : Quadratic I) :
    let π : TensorAlgebra k V →ₐ[k] SqZero k V :=
      TensorAlgebra.lift k (inrSqZero (k := k) (V := V))
    ∀ x ∈ I, π x = 0 := by
  intro π
  rcases hI with ⟨S, hSquad, rfl⟩
  have hquad_zero : ∀ q ∈ quadrics k V, π q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) hq
    rintro _ ⟨⟨v, w⟩, rfl⟩
    simp [π, TensorAlgebra.lift_ι_apply, inrSqZero_mul]
  intro x hx
  have hle : Ideal.span {y : TensorAlgebra k V | ∃ q ∈ S, ∃ a : TensorAlgebra k V, y = q * a} ≤
      RingHom.ker π.toRingHom := by
    rw [Ideal.span_le]
    rintro y ⟨q, hqS, a, rfl⟩
    change π (q * a) = 0
    rw [map_mul, hquad_zero q (hSquad hqS), zero_mul]
  exact hle hx

private lemma injective_mk_comp_iota {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {I : Ideal (TensorAlgebra k V)} [I.IsTwoSided] (hI : Quadratic I) :
    Function.Injective ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmem : ι k v ∈ I := by
    have h0 : Ideal.Quotient.mk I (ι k v) = 0 := hv
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  have hpi := mem_quadratic_ker_sqZero hI (ι k v) hmem
  have hinr : inrSqZero (k := k) v = 0 := by
    simpa [TensorAlgebra.lift_ι_apply] using hpi
  exact congrArg SqZero.snd hinr

private lemma ideal_map_algEquiv_eq {k R : Type} [CommSemiring k] [Ring R] [Algebra k R]
    (F : R ≃ₐ[k] R) (I J : Ideal R) (hiff : ∀ a : R, a ∈ I ↔ F a ∈ J) :
    I.map F.toRingHom = J := by
  apply le_antisymm
  · rw [Ideal.map, Ideal.span_le]
    rintro y ⟨a, haI, rfl⟩
    exact (hiff a).1 haI
  · intro y hyJ
    have hmem : F.symm y ∈ I := (hiff (F.symm y)).2 (by simpa using hyJ)
    have hy : F (F.symm y) = y := F.apply_symm_apply y
    rw [← hy]
    exact Ideal.mem_map_of_mem F.toRingHom hmem

theorem main_proof :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (I J : Ideal (TensorAlgebra k V)) [I.IsTwoSided] [J.IsTwoSided],
      Quadratic I → Quadratic J →
      ∀ E : (TensorAlgebra k V ⧸ I) ≃ₐ[k] (TensorAlgebra k V ⧸ J),
      let jI := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (ι k)
      let jJ := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (ι k)
      (jI.range.map E.toLinearMap = jJ.range) →
      ∃ e : V ≃ₗ[k] V, ∃ F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V,
        (∀ v : V, F (ι k v) = ι k (e v)) ∧
        (∀ a : TensorAlgebra k V, Ideal.Quotient.mkₐ k J (F a) =
          E (Ideal.Quotient.mkₐ k I a)) ∧
        I.map F.toRingHom = J := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hrange
  have hjI_inj : Function.Injective jI := injective_mk_comp_iota hI
  have hjJ_inj : Function.Injective jJ := injective_mk_comp_iota hJ
  let eI : V ≃ₗ[k] jI.range := LinearEquiv.ofInjective jI hjI_inj
  let eJ : V ≃ₗ[k] jJ.range := LinearEquiv.ofInjective jJ hjJ_inj
  let eRange : jI.range ≃ₗ[k] jJ.range :=
    { toFun := fun x => ⟨E x.1, by
        rw [← hrange]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨E.symm y.1, by
        have hy : y.1 ∈ jI.range.map E.toLinearMap := by rw [hrange]; exact y.2
        rcases hy with ⟨x, hx, hEx⟩
        have : E.symm y.1 = x := by rw [← hEx]; exact E.symm_apply_apply x
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (E.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add E x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul E c x.1) }
  let e : V ≃ₗ[k] V := (eI.trans eRange).trans eJ.symm
  have he_spec : ∀ v : V, jJ (e v) = E (jI v) := by
    intro v
    have h1 : eJ (e v) = eRange (eI v) := eJ.apply_symm_apply (eRange (eI v))
    have h2 := congrArg Subtype.val h1
    simpa [eI, eJ, eRange, LinearEquiv.ofInjective_apply] using h2
  let fFwd : TensorAlgebra k V →ₐ[k] TensorAlgebra k V :=
    TensorAlgebra.lift k ((ι k).comp e.toLinearMap)
  let fInv : TensorAlgebra k V →ₐ[k] TensorAlgebra k V :=
    TensorAlgebra.lift k ((ι k).comp e.symm.toLinearMap)
  have hcomp_left : fInv.comp fFwd = AlgHom.id k (TensorAlgebra k V) := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [fFwd, fInv, TensorAlgebra.lift_ι_apply]
  have hcomp_right : fFwd.comp fInv = AlgHom.id k (TensorAlgebra k V) := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [fFwd, fInv, TensorAlgebra.lift_ι_apply]
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V :=
    AlgEquiv.ofAlgHom fFwd fInv hcomp_right hcomp_left
  have hF_iota : ∀ v : V, F (ι k v) = ι k (e v) := by
    intro v
    simp [F, fFwd, TensorAlgebra.lift_ι_apply]
  have hF_comm : ∀ a : TensorAlgebra k V,
      Ideal.Quotient.mkₐ k J (F a) = E (Ideal.Quotient.mkₐ k I a) := by
    have hhom : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom =
        E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
      apply TensorAlgebra.hom_ext
      ext v
      change Ideal.Quotient.mkₐ k J (F (ι k v)) = E (Ideal.Quotient.mkₐ k I (ι k v))
      rw [hF_iota v]
      exact he_spec v
    intro a
    exact AlgHom.congr_fun hhom a
  have hF_ideal : I.map F.toRingHom = J := by
    refine ideal_map_algEquiv_eq F I J fun a => ?_
    have h1 : a ∈ I ↔ Ideal.Quotient.mkₐ k I a = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := a)).symm
    have h2 : F a ∈ J ↔ Ideal.Quotient.mkₐ k J (F a) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := J) (a := F a)).symm
    rw [h1, h2, hF_comm a]
    exact (map_eq_zero_iff E E.injective).symm
  exact ⟨e, F, hF_iota, hF_comm, hF_ideal⟩

end OMA.Mo484483Proof

theorem OMA.solution : type_of% @OMA.S_mo_484483.main :=
  OMA.Mo484483Proof.main_proof
