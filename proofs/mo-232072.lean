import OMAStatements.S_mo_232072
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz

open Topology

private lemma preimage_pointToPoint_zeroLocus {n : ℕ} (s : Set (MvPolynomial (Fin n) ℂ)) :
    MvPolynomial.pointToPoint (k := ℂ) ⁻¹' PrimeSpectrum.zeroLocus s =
      MvPolynomial.zeroLocus ℂ (Ideal.span s) := by
  ext x
  rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, MvPolynomial.zeroLocus_span]
  constructor
  · intro h p hp
    exact h hp x rfl
  · intro h p hp y hy
    rcases hy with rfl
    exact h p hp

private lemma preimage_pointToPoint_zeroLocus_ideal {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    MvPolynomial.pointToPoint (k := ℂ) ⁻¹' PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) =
      MvPolynomial.zeroLocus ℂ I := by
  rw [preimage_pointToPoint_zeroLocus, Ideal.span_eq]

private lemma isConstructible_zeroLocus_ideal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    IsConstructible (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ))) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have heq : PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) =
      ⋂ f ∈ (s : Set (MvPolynomial (Fin n) ℂ)), (PrimeSpectrum.basicOpen f : Set _)ᶜ := by
    rw [← hs, PrimeSpectrum.zeroLocus_span]
    ext p
    simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]
  rw [heq]
  exact IsConstructible.biInter s.finite_toSet fun f _ =>
    (PrimeSpectrum.isConstructible_basicOpen (f := f)).compl

private lemma exists_isConstructible_preimage_eq {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : OMA.S_mo_232072.IsZariskiConstructible S) :
    ∃ U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
      IsConstructible U ∧ MvPolynomial.pointToPoint (k := ℂ) ⁻¹' U = S := by
  let L : BooleanSubalgebra (Set (Fin n → ℂ)) :=
    { carrier := {T | ∃ U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
        IsConstructible U ∧ MvPolynomial.pointToPoint (k := ℂ) ⁻¹' U = T}
      supClosed' := fun _ ⟨U₁, hU₁, h₁⟩ _ ⟨U₂, hU₂, h₂⟩ =>
        ⟨U₁ ∪ U₂, hU₁.union hU₂, by rw [Set.preimage_union, h₁, h₂]; rfl⟩
      infClosed' := fun _ ⟨U₁, hU₁, h₁⟩ _ ⟨U₂, hU₂, h₂⟩ =>
        ⟨U₁ ∩ U₂, hU₁.inter hU₂, by rw [Set.preimage_inter, h₁, h₂]; rfl⟩
      compl_mem' := fun ⟨U, hU, h⟩ =>
        ⟨Uᶜ, hU.compl, by rw [Set.preimage_compl, h]⟩
      bot_mem' := ⟨∅, IsConstructible.empty, rfl⟩ }
  have hle : BooleanSubalgebra.closure
      {Z : Set (Fin n → ℂ) | ∃ I : Ideal (MvPolynomial (Fin n) ℂ), Z = MvPolynomial.zeroLocus ℂ I} ≤ L := by
    refine BooleanSubalgebra.closure_le.mpr ?_
    rintro Z ⟨I, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), isConstructible_zeroLocus_ideal I,
      preimage_pointToPoint_zeroLocus_ideal I⟩
  exact hle hS

private lemma isZariskiConstructible_preimage_pointToPoint {m : ℕ}
    {V : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))} (hV : IsConstructible V) :
    OMA.S_mo_232072.IsZariskiConstructible (MvPolynomial.pointToPoint (k := ℂ) ⁻¹' V) := by
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hV
  have heq : MvPolynomial.pointToPoint (k := ℂ) ⁻¹' T.toSet =
      ⋃ C ∈ (T : Set (PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m) ℂ))),
        (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range C.g)) \
          MvPolynomial.zeroLocus ℂ (Ideal.span {C.f})) := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, PrimeSpectrum.BasicConstructibleSetData.toSet,
      Set.preimage_iUnion, Set.preimage_sdiff, preimage_pointToPoint_zeroLocus]
    rfl
  rw [heq]
  exact BooleanSubalgebra.biSup_mem T.finite_toSet fun C _ =>
    BooleanSubalgebra.sdiff_mem
      (BooleanSubalgebra.subset_closure ⟨Ideal.span (Set.range C.g), rfl⟩)
      (BooleanSubalgebra.subset_closure ⟨Ideal.span {C.f}, rfl⟩)

private lemma finitePresentation_aeval {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval (R := ℂ) P).toRingHom.FinitePresentation := by
  have : Algebra.FinitePresentation ℂ ℂ := Algebra.FinitePresentation.self ℂ
  have h1 : ((MvPolynomial.aeval (R := ℂ) P).toRingHom.comp
      (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).FinitePresentation := by
    have hcomp : (MvPolynomial.aeval (R := ℂ) P).toRingHom.comp
        (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) =
        algebraMap ℂ (MvPolynomial (Fin n) ℂ) :=
      (MvPolynomial.aeval (R := ℂ) P).comp_algebraMap
    rw [hcomp, RingHom.finitePresentation_algebraMap]
    exact Algebra.FinitePresentation.mvPolynomial_of_finitePresentation (Fin n)
  have h2 : (algebraMap ℂ (MvPolynomial (Fin m) ℂ)).FiniteType :=
    RingHom.FiniteType.of_finitePresentation <|
      RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.mvPolynomial_of_finitePresentation (Fin m))
  exact RingHom.FinitePresentation.of_comp_finiteType _ h1 h2

private lemma aeval_comp_aeval_apply {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.aeval x (MvPolynomial.aeval (R := ℂ) P f) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (P j)) f := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (R := ℂ) P) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (P j)) := by
    ext j
    simp [MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  exact AlgHom.congr_fun h f

private lemma comap_aeval_pointToPoint {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) :
    PrimeSpectrum.comap (MvPolynomial.aeval (R := ℂ) P).toRingHom
        (MvPolynomial.pointToPoint (k := ℂ) x) =
      MvPolynomial.pointToPoint (k := ℂ) (fun j => MvPolynomial.eval x (P j)) := by
  ext f
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, MvPolynomial.pointToPoint,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change (∀ z ∈ ({x} : Set (Fin n → ℂ)), MvPolynomial.aeval z (MvPolynomial.aeval (R := ℂ) P f) = 0) ↔
    (∀ z ∈ ({fun j => MvPolynomial.eval x (P j)} : Set (Fin m → ℂ)), MvPolynomial.aeval z f = 0)
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [aeval_comp_aeval_apply]

theorem OMA.solution : type_of% @OMA.S_mo_232072.main := by
  intro n m P S hS
  obtain ⟨U, hU, hUS⟩ := exists_isConstructible_preimage_eq hS
  let φ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.aeval (R := ℂ) P).toRingHom
  have hImg : IsConstructible (PrimeSpectrum.comap φ '' U) :=
    PrimeSpectrum.isConstructible_comap_image (finitePresentation_aeval P) hU
  have heq : (fun x j => MvPolynomial.eval x (P j)) '' S =
      MvPolynomial.pointToPoint (k := ℂ) ⁻¹' (PrimeSpectrum.comap φ '' U) := by
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      rw [Set.mem_preimage]
      refine ⟨MvPolynomial.pointToPoint (k := ℂ) x, ?_, comap_aeval_pointToPoint P x⟩
      rwa [← hUS] at hxS
    · rintro ⟨p, hpU, hpy⟩
      obtain ⟨T, hTU⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hU
      rw [← hTU] at hpU
      simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hpU
      obtain ⟨C, hCT, hpC⟩ := hpU
      rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
        PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hpC
      let J : Ideal (MvPolynomial (Fin n) ℂ) :=
        Ideal.span (Set.range C.g) ⊔ Ideal.map φ (MvPolynomial.pointToPoint (k := ℂ) y).asIdeal
      have hJp : J ≤ p.asIdeal := by
        refine sup_le (Ideal.span_le.mpr hpC.1) ?_
        rw [Ideal.map_le_iff_le_comap]
        exact le_of_eq (congrArg PrimeSpectrum.asIdeal hpy).symm
      have hf_not_rad : C.f ∉ J.radical := by
        intro hrad
        obtain ⟨k, hk⟩ := hrad
        exact hpC.2 (p.isPrime.mem_of_pow_mem k (hJp hk))
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J] at hf_not_rad
      have hex : ∃ x ∈ MvPolynomial.zeroLocus ℂ J, MvPolynomial.aeval x C.f ≠ 0 := by
        by_contra hall
        exact hf_not_rad fun x hx => not_not.mp fun hne => hall ⟨x, hx, hne⟩
      obtain ⟨x, hxJ, hxf⟩ := hex
      refine ⟨x, ?_, ?_⟩
      · rw [← hUS, Set.mem_preimage, ← hTU]
        simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
        refine ⟨C, hCT, ?_⟩
        rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
          PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
        refine ⟨?_, ?_⟩
        · intro r hr z hz
          rcases hz with rfl
          exact hxJ r (Ideal.mem_sup_left (Ideal.subset_span hr))
        · intro hf
          exact hxf (hf x rfl)
      · funext j
        let q : MvPolynomial (Fin m) ℂ := MvPolynomial.X j - MvPolynomial.C (y j)
        have hq : q ∈ (MvPolynomial.pointToPoint (k := ℂ) y).asIdeal := by
          intro z hz
          rcases hz with rfl
          simp [q]
        have hφq : φ q ∈ J := Ideal.mem_sup_right (Ideal.mem_map_of_mem φ hq)
        have heval : MvPolynomial.aeval x (φ q) = 0 := hxJ (φ q) hφq
        have hφq_eq : φ q = P j - MvPolynomial.C (y j) := by
          simp [φ, q]
        rw [hφq_eq, map_sub, MvPolynomial.aeval_C, sub_eq_zero] at heval
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using heval
  rw [heq]
  exact isZariskiConstructible_preimage_pointToPoint hImg
