import OMAStatements.S_mo_291485

open OMA.S_mo_291485

section Proof

variable {R : Type*} [Ring R]

private lemma mem_bot_iff' {x : R} : x ∈ (⊥ : Submodule Rᵐᵒᵖ R) ↔ x = 0 := by simp

private lemma eq_bot_iff' {K : Submodule Rᵐᵒᵖ R} : K = ⊥ ↔ ∀ x ∈ K, x = 0 := by
  constructor
  · rintro rfl x hx
    exact mem_bot_iff'.mp hx
  · intro h
    exact le_antisymm (fun x hx => mem_bot_iff'.mpr (h x hx)) bot_le

private lemma mul_mem_right_ideal {I : Submodule Rᵐᵒᵖ R} {x : R} (hx : x ∈ I) (r : R) :
    x * r ∈ I :=
  I.smul_mem (MulOpposite.op r) hx

private def mulLeftLin (a : R) : R →ₗ[Rᵐᵒᵖ] R where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := by
    change a * (x * c.unop) = (a * x) * c.unop
    rw [mul_assoc]

private lemma isAtom_or_eq_bot_map {M : Submodule Rᵐᵒᵖ R} (hM : IsAtom M) (a : R) :
    M.map (mulLeftLin a) = ⊥ ∨ IsAtom (M.map (mulLeftLin a)) := by
  by_cases hbot : M.map (mulLeftLin a) = ⊥
  · exact Or.inl hbot
  · refine Or.inr ⟨hbot, fun K hK => ?_⟩
    by_contra hKne
    have ⟨k, hkK, hk0⟩ : ∃ k ∈ K, k ≠ 0 := by
      by_contra h
      push Not at h
      exact hKne (eq_bot_iff'.mpr h)
    have hkM : k ∈ M.map (mulLeftLin a) := hK.le hkK
    obtain ⟨m, hmM, rfl⟩ := Submodule.mem_map.mp hkM
    have hm0 : m ≠ 0 := fun h => hk0 (by simp [mulLeftLin, h])
    let P : Submodule Rᵐᵒᵖ R := M ⊓ K.comap (mulLeftLin a)
    have hPne : P ≠ ⊥ := by
      intro hP
      have hmP : m ∈ P := ⟨hmM, hkK⟩
      rw [hP] at hmP
      exact hm0 (mem_bot_iff'.mp hmP)
    have hPeq : P = M := by
      rcases lt_or_eq_of_le (inf_le_left : P ≤ M) with hlt | heq
      · exact absurd (hM.2 P hlt) hPne
      · exact heq
    have hMle : M ≤ K.comap (mulLeftLin a) := by
      rw [← hPeq]
      exact inf_le_right
    exact not_le_of_gt hK (Submodule.map_le_iff_le_comap.mpr hMle)

private lemma mul_mem_rightSocle_left (a : R) {x : R} (hx : x ∈ rightSocle R) :
    a * x ∈ rightSocle R := by
  have hle : rightSocle R ≤ (rightSocle R).comap (mulLeftLin a) := by
    refine sSup_le ?_
    rintro M hM
    rw [← Submodule.map_le_iff_le_comap]
    rcases isAtom_or_eq_bot_map hM a with hbot | hatom
    · rw [hbot]
      exact bot_le
    · exact le_sSup hatom
  exact hle hx

private inductive IsFinSocle : Submodule Rᵐᵒᵖ R → Prop
  | bot : IsFinSocle ⊥
  | sup_atom {I M : Submodule Rᵐᵒᵖ R} : IsFinSocle I → IsAtom M → IsFinSocle (I ⊔ M)

private lemma IsFinSocle.le_rightSocle {I : Submodule Rᵐᵒᵖ R} (hI : IsFinSocle I) :
    I ≤ rightSocle R := by
  induction hI with
  | bot => exact bot_le
  | sup_atom _ hM ih => exact sup_le ih (le_sSup hM)

private lemma IsFinSocle.sup {I J : Submodule Rᵐᵒᵖ R} (hI : IsFinSocle I) (hJ : IsFinSocle J) :
    IsFinSocle (I ⊔ J) := by
  induction hJ with
  | bot => simpa using hI
  | sup_atom _ hM ih =>
    rw [← sup_assoc]
    exact .sup_atom ih hM

private lemma IsFinSocle.map {I : Submodule Rᵐᵒᵖ R} (hI : IsFinSocle I) (a : R) :
    IsFinSocle (I.map (mulLeftLin a)) := by
  induction hI with
  | bot =>
    rw [Submodule.map_bot]
    exact .bot
  | sup_atom _ hM ih =>
    rw [Submodule.map_sup]
    rcases isAtom_or_eq_bot_map hM a with hbot | hatom
    · rw [hbot, sup_bot_eq]
      exact ih
    · exact .sup_atom ih hatom

private lemma exists_isFinSocle_of_mem_rightSocle {x : R} (hx : x ∈ rightSocle R) :
    ∃ I : Submodule Rᵐᵒᵖ R, IsFinSocle I ∧ x ∈ I := by
  let U : Submodule Rᵐᵒᵖ R :=
    { carrier := { y | ∃ I : Submodule Rᵐᵒᵖ R, IsFinSocle I ∧ y ∈ I }
      add_mem' := fun ⟨I, hI, ha⟩ ⟨J, hJ, hb⟩ =>
        ⟨I ⊔ J, hI.sup hJ, add_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)⟩
      zero_mem' := ⟨⊥, .bot, Submodule.zero_mem ⊥⟩
      smul_mem' := fun c _ ⟨I, hI, ha⟩ => ⟨I, hI, I.smul_mem c ha⟩ }
  have hle : rightSocle R ≤ U := by
    refine sSup_le ?_
    rintro M hM y hy
    exact ⟨⊥ ⊔ M, .sup_atom .bot hM, by simpa using hy⟩
  exact hle hx

private def socAnn (x : R) : Prop :=
  x ∈ rightSocle R ∧ ∀ s ∈ rightSocle R, s * x = 0

private lemma socAnn_zero : socAnn (0 : R) :=
  ⟨Submodule.zero_mem _, fun s _ => mul_zero s⟩

private lemma socAnn_add {x y : R} (hx : socAnn x) (hy : socAnn y) : socAnn (x + y) :=
  ⟨add_mem hx.1 hy.1, fun s hs => by rw [mul_add, hx.2 s hs, hy.2 s hs, add_zero]⟩

private lemma socAnn_sub {x y : R} (hx : socAnn x) (hy : socAnn y) : socAnn (x - y) :=
  ⟨sub_mem hx.1 hy.1, fun s hs => by rw [mul_sub, hx.2 s hs, hy.2 s hs, sub_zero]⟩

private lemma socAnn_mul_left (a : R) {x : R} (hx : socAnn x) : socAnn (a * x) :=
  ⟨mul_mem_rightSocle_left a hx.1, fun s hs => by
    rw [← mul_assoc]
    exact hx.2 (s * a) (mul_mem_right_ideal hs a)⟩

private lemma socAnn_mul_right (a : R) {x : R} (hx : socAnn x) : socAnn (x * a) :=
  ⟨mul_mem_right_ideal hx.1 a, fun s hs => by
    rw [← mul_assoc, hx.2 s hs, zero_mul]⟩

private lemma socAnn_mul_self {x : R} (hx : socAnn x) : x * x = 0 :=
  hx.2 x hx.1

private lemma atom_mul_sq_zero {L M : Submodule Rᵐᵒᵖ R} (hL : IsAtom L)
    (hsq : ∀ a ∈ M, ∀ b ∈ M, a * b = 0) {m x : R} (hm : m ∈ L) (hx : x ∈ M) :
    m * x = 0 := by
  let K : Submodule Rᵐᵒᵖ R := M.map (mulLeftLin m)
  have hKL : K ≤ L := by
    rintro z hz
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz
    exact mul_mem_right_ideal hm y
  rcases lt_or_eq_of_le hKL with hlt | heq
  · have hKbot : K = ⊥ := hL.2 K hlt
    have hmxK : m * x ∈ K := ⟨x, hx, rfl⟩
    rw [hKbot] at hmxK
    exact mem_bot_iff'.mp hmxK
  · have hmK : m ∈ K := heq.symm ▸ hm
    obtain ⟨a, ha, ham⟩ := Submodule.mem_map.mp hmK
    change m * a = m at ham
    have hm0 : m = 0 := by
      calc m = m * a := ham.symm
        _ = (m * a) * a := congrArg (· * a) ham.symm
        _ = m * (a * a) := by rw [mul_assoc]
        _ = m * 0 := by rw [hsq a ha a ha]
        _ = 0 := mul_zero m
    rw [hm0, zero_mul]

private lemma socAnn_of_sq_zero {M : Submodule Rᵐᵒᵖ R} (hM : IsAtom M)
    (hsq : ∀ a ∈ M, ∀ b ∈ M, a * b = 0) {x : R} (hx : x ∈ M) : socAnn x := by
  have hMle : M ≤ rightSocle R := le_sSup hM
  refine ⟨hMle hx, fun s hs => ?_⟩
  obtain ⟨I, hI, hsI⟩ := exists_isFinSocle_of_mem_rightSocle hs
  clear hs
  induction hI generalizing s with
  | bot =>
    rw [mem_bot_iff'.mp hsI, zero_mul]
  | sup_atom _ hL ih =>
    obtain ⟨j, hj, l, hl, rfl⟩ := Submodule.mem_sup.mp hsI
    rw [add_mul, ih _ hj, atom_mul_sq_zero hL hsq hl hx, add_zero]

private lemma brauer_idempotent {M : Submodule Rᵐᵒᵖ R} (hM : IsAtom M)
    (hne : ∃ a ∈ M, ∃ b ∈ M, a * b ≠ 0) :
    ∃ f ∈ M, f * f = f ∧ ∀ w ∈ M, f * w = w := by
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  let K : Submodule Rᵐᵒᵖ R := M.map (mulLeftLin a)
  have hKM_le : K ≤ M := by
    rintro z hz
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz
    exact mul_mem_right_ideal ha y
  have hKne : K ≠ ⊥ := by
    intro hK
    have habK : a * b ∈ K := ⟨b, hb, rfl⟩
    rw [hK] at habK
    exact hab (mem_bot_iff'.mp habK)
  have hKM : K = M := by
    rcases lt_or_eq_of_le hKM_le with hlt | heq
    · exact absurd (hM.2 K hlt) hKne
    · exact heq
  have haK : a ∈ K := hKM.symm ▸ ha
  obtain ⟨f, hf, haf⟩ := Submodule.mem_map.mp haK
  change a * f = a at haf
  let Ann : Submodule Rᵐᵒᵖ R := M ⊓ (⊥ : Submodule Rᵐᵒᵖ R).comap (mulLeftLin a)
  have hAnn_lt : Ann < M := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hEq
    have hbAnn : b ∈ Ann := hEq.symm ▸ hb
    have hab0 : a * b = 0 := mem_bot_iff'.mp hbAnn.2
    exact hab hab0
  have hAnn_bot : Ann = ⊥ := hM.2 Ann hAnn_lt
  have hff : f * f = f := by
    have hmem : f * f - f ∈ Ann := by
      refine ⟨sub_mem (mul_mem_right_ideal hf f) hf, ?_⟩
      change a * (f * f - f) ∈ (⊥ : Submodule Rᵐᵒᵖ R)
      rw [mem_bot_iff', mul_sub, ← mul_assoc, haf, haf, sub_self]
    rw [hAnn_bot] at hmem
    exact sub_eq_zero.mp (mem_bot_iff'.mp hmem)
  refine ⟨f, hf, hff, fun w hw => ?_⟩
  have hmem : f * w - w ∈ Ann := by
    refine ⟨sub_mem (mul_mem_right_ideal hf w) hw, ?_⟩
    change a * (f * w - w) ∈ (⊥ : Submodule Rᵐᵒᵖ R)
    rw [mem_bot_iff', mul_sub, ← mul_assoc, haf, sub_self]
  rw [hAnn_bot] at hmem
  exact sub_eq_zero.mp (mem_bot_iff'.mp hmem)

private lemma exists_idem_of_isFinSocle {I : Submodule Rᵐᵒᵖ R} (hI : IsFinSocle I) :
    ∃ e ∈ I, e * e = e ∧ ∀ x ∈ I, socAnn ((1 - e) * x) := by
  induction hI with
  | bot =>
    refine ⟨0, Submodule.zero_mem _, zero_mul 0, fun x hx => ?_⟩
    rw [mem_bot_iff'.mp hx, mul_zero]
    exact socAnn_zero
  | @sup_atom J M _ hM ih =>
    obtain ⟨e, heJ, hee, heann⟩ := ih
    let M' : Submodule Rᵐᵒᵖ R := M.map (mulLeftLin (1 - e))
    rcases isAtom_or_eq_bot_map hM (1 - e) with hbot | hatom
    · refine ⟨e, Submodule.mem_sup_left heJ, hee, fun z hz => ?_⟩
      obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.mp hz
      have hm0 : (1 - e) * m = 0 := by
        have hmem : (1 - e) * m ∈ M' := ⟨m, hm, rfl⟩
        change (1 - e) * m ∈ M.map (mulLeftLin (1 - e)) at hmem
        rw [hbot] at hmem
        exact mem_bot_iff'.mp hmem
      rw [mul_add, hm0, add_zero]
      exact heann x hx
    · by_cases hsq : ∀ a ∈ M', ∀ b ∈ M', a * b = 0
      · refine ⟨e, Submodule.mem_sup_left heJ, hee, fun z hz => ?_⟩
        obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.mp hz
        rw [mul_add]
        exact socAnn_add (heann x hx) (socAnn_of_sq_zero hatom hsq ⟨m, hm, rfl⟩)
      · push Not at hsq
        obtain ⟨f, hfM', hff, hfw⟩ := brauer_idempotent hatom hsq
        obtain ⟨m₀, hm₀, hfm₀⟩ := Submodule.mem_map.mp hfM'
        change (1 - e) * m₀ = f at hfm₀
        have hf_mem : f ∈ J ⊔ M := by
          rw [← hfm₀, sub_mul, one_mul]
          exact sub_mem (Submodule.mem_sup_right hm₀)
            (Submodule.mem_sup_left (mul_mem_right_ideal heJ m₀))
        have hef : e * f = 0 := by
          rw [← hfm₀, ← mul_assoc, mul_sub, mul_one, hee, sub_self, zero_mul]
        let e' : R := e + f - f * e
        have he'_mem : e' ∈ J ⊔ M :=
          sub_mem (add_mem (Submodule.mem_sup_left heJ) hf_mem) (mul_mem_right_ideal hf_mem e)
        have he'2 : e' * e' = e' := by
          have h1 : e' * e = e := by
            dsimp [e']
            rw [sub_mul, add_mul, hee, mul_assoc, hee, add_sub_cancel_right]
          have h2 : e' * f = f := by
            dsimp [e']
            rw [sub_mul, add_mul, hef, zero_add, mul_assoc, hef, mul_zero, sub_zero, hff]
          calc e' * e'
              = e' * e + e' * f - (e' * f) * e := by
                  dsimp [e']
                  rw [mul_sub, mul_add, mul_assoc]
            _ = e + f - f * e := by rw [h1, h2]
        have h1e' : 1 - e' = (1 - f) * (1 - e) := by
          dsimp [e']
          rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]
          abel
        refine ⟨e', he'_mem, he'2, fun z hz => ?_⟩
        obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.mp hz
        rw [mul_add, h1e', mul_assoc, mul_assoc]
        have hm0 : (1 - f) * ((1 - e) * m) = 0 := by
          rw [sub_mul, one_mul, hfw ((1 - e) * m) ⟨m, hm, rfl⟩, sub_self]
        rw [hm0, add_zero]
        exact socAnn_mul_left (1 - f) (heann x hx)

private lemma mem_rightSocle_of_sq_mem
    (hnil : ∀ x : R, IsNilpotent x → x ∈ rightSocle R)
    {y : R} (hy2 : y * y ∈ rightSocle R) : y ∈ rightSocle R := by
  obtain ⟨I₁, hI₁, hy2I₁⟩ := exists_isFinSocle_of_mem_rightSocle hy2
  let I₂ : Submodule Rᵐᵒᵖ R := I₁ ⊔ I₁.map (mulLeftLin y)
  have hI₂ : IsFinSocle I₂ := hI₁.sup (hI₁.map y)
  obtain ⟨e, heI₂, _, heann⟩ := exists_idem_of_isFinSocle hI₂
  have h1 : socAnn ((1 - e) * (y * y)) := heann (y * y) (Submodule.mem_sup_left hy2I₁)
  have hyeI₂ : y * e ∈ I₂ := by
    obtain ⟨a, ha, b', hb', he_eq⟩ := Submodule.mem_sup.mp heI₂
    obtain ⟨b, hb, hb_eq⟩ := Submodule.mem_map.mp hb'
    change y * b = b' at hb_eq
    have hye : y * e = y * a + (y * y) * b := by
      rw [← he_eq, mul_add, ← hb_eq, mul_assoc]
    rw [hye]
    exact add_mem (Submodule.mem_sup_right ⟨a, ha, rfl⟩)
      (Submodule.mem_sup_left (mul_mem_right_ideal hy2I₁ b))
  have h2 : socAnn ((1 - e) * (y * e)) := heann (y * e) hyeI₂
  let z : R := (1 - e) * y
  have hsub : (1 - e) * y = y - e * y := by rw [sub_mul, one_mul]
  have hz2_eq : z * z = (1 - e) * (y * y) - ((1 - e) * (y * e)) * y := by
    dsimp [z]
    calc (1 - e) * y * ((1 - e) * y)
        = (1 - e) * (y * ((1 - e) * y)) := by rw [mul_assoc]
      _ = (1 - e) * (y * (y - e * y)) := by rw [hsub]
      _ = (1 - e) * (y * y - y * (e * y)) := by rw [mul_sub]
      _ = (1 - e) * (y * y) - (1 - e) * (y * (e * y)) := by rw [mul_sub]
      _ = (1 - e) * (y * y) - ((1 - e) * (y * e)) * y := by simp only [mul_assoc]
  have hz2 : socAnn (z * z) := hz2_eq ▸ socAnn_sub h1 (socAnn_mul_right y h2)
  have hznil : IsNilpotent z := by
    refine ⟨4, ?_⟩
    have h4 : z ^ 4 = (z * z) * (z * z) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    rw [h4]
    exact socAnn_mul_self hz2
  have hzS : z ∈ rightSocle R := hnil z hznil
  have heS : e ∈ rightSocle R := hI₂.le_rightSocle heI₂
  have heyS : e * y ∈ rightSocle R := mul_mem_right_ideal heS y
  have hy_eq : y = e * y + z := by
    dsimp [z]
    rw [sub_mul, one_mul, add_sub_cancel]
  rw [hy_eq]
  exact add_mem heyS hzS

private def socRingCon (R : Type*) [Ring R] : RingCon R where
  r a b := a - b ∈ rightSocle R
  iseqv :=
    { refl := fun a => by rw [sub_self]; exact Submodule.zero_mem _
      symm := fun h => by
        rw [← neg_sub]
        exact Submodule.neg_mem _ h
      trans := fun h1 h2 => by
        simpa [sub_add_sub_cancel] using add_mem h1 h2 }
  add' := fun {w x y z} h1 h2 => by
    have heq : w + y - (x + z) = (w - x) + (y - z) := by abel
    rw [heq]
    exact add_mem h1 h2
  mul' := fun {w x y z} h1 h2 => by
    have heq : w * y - x * z = (w - x) * y + x * (y - z) := by
      rw [sub_mul, mul_sub]
      abel
    rw [heq]
    exact add_mem (mul_mem_right_ideal h1 y) (mul_mem_rightSocle_left x h2)

private lemma rightSocleIdeal_ringCon_le :
    (rightSocleIdeal R).ringCon ≤ socRingCon R :=
  ((RingCon.gi R).gc (fun a b => a - b ∈ (rightSocle R : Set R)) (socRingCon R)).mpr
    fun _ _ h => h

private lemma sq_zero_imp_zero_quot
    (hnil : ∀ x : R, IsNilpotent x → x ∈ rightSocle R)
    (u : (rightSocleIdeal R).ringCon.Quotient) (hu : u * u = 0) : u = 0 := by
  let I := rightSocleIdeal R
  obtain ⟨y, rfl⟩ := Quotient.exists_rep u
  have hq : I.ringCon.mk' (y * y) = I.ringCon.mk' 0 := by
    rw [map_mul, map_zero]
    exact hu
  have hrel : I.ringCon (y * y) 0 := Quotient.eq'.mp hq
  have hy2 : y * y ∈ rightSocle R := by
    have h := rightSocleIdeal_ringCon_le hrel
    simpa [socRingCon] using h
  have hy : y ∈ rightSocle R := mem_rightSocle_of_sq_mem hnil hy2
  have hrel' : I.ringCon y 0 := RingConGen.Rel.of y 0 (by simpa using hy)
  exact Quotient.sound hrel'

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_291485.main := by
  intro R _ hnil e he x
  have he2 : e * e = e := he
  have hu0 : e * x * (1 - e) = 0 := by
    apply sq_zero_imp_zero_quot hnil
    calc e * x * (1 - e) * (e * x * (1 - e))
        = e * x * ((1 - e) * e) * x * (1 - e) := by simp only [mul_assoc]
      _ = e * x * (e - e * e) * x * (1 - e) := by rw [sub_mul, one_mul]
      _ = 0 := by simp [he2]
  have hv0 : (1 - e) * x * e = 0 := by
    apply sq_zero_imp_zero_quot hnil
    calc (1 - e) * x * e * ((1 - e) * x * e)
        = (1 - e) * x * (e * (1 - e)) * x * e := by simp only [mul_assoc]
      _ = (1 - e) * x * (e - e * e) * x * e := by rw [mul_sub, mul_one]
      _ = 0 := by simp [he2]
  have h1 : e * x = e * x * e := by
    have : e * x - e * x * e = 0 := by
      simpa [mul_sub, mul_one] using hu0
    exact sub_eq_zero.mp this
  have h2 : x * e = e * x * e := by
    have : x * e - e * x * e = 0 := by
      simpa [sub_mul, one_mul] using hv0
    exact sub_eq_zero.mp this
  rw [h1, h2]
