import OMAStatements.S_mo_455832

open Polynomial Finset

namespace Sub1Mo455832

private lemma eval_finSuccEquiv {R : Type*} [CommRing R] (m : ℕ)
    (x : R) (u : Fin m → R) (P : MvPolynomial (Fin (m + 1)) R) :
    Polynomial.eval₂ (MvPolynomial.eval u) x (MvPolynomial.finSuccEquiv R m P) =
      MvPolynomial.eval (Fin.cons x u) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ (m : ℕ) {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
      (P : MvPolynomial (Fin m) R),
      (∀ v : Fin m → R, MvPolynomial.eval v P = 0) → P = 0 := by
  intro m
  induction m with
  | zero =>
    intro R _ _ _ P hP
    have hC : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      clear hP
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add, map_add, ← hp, ← hq]
      | mul_X p i _ => exact Fin.elim0 i
    rw [hC, hP Fin.elim0, map_zero]
  | succ m ih =>
    intro R _ _ _ P hP
    classical
    let e := MvPolynomial.finSuccEquiv R m
    by_contra hP0
    have heP0 : e P ≠ 0 := fun h => hP0 (e.injective (by simpa using h))
    have hex : ∃ d : ℕ, (e P).coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      apply heP0
      apply Polynomial.ext
      intro d
      simpa using hall d
    obtain ⟨d, hd⟩ := hex
    have hex_u : ∃ u : Fin m → R, MvPolynomial.eval u ((e P).coeff d) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (ih ((e P).coeff d) hall)
    obtain ⟨u, hu⟩ := hex_u
    let q : Polynomial R := (e P).map (MvPolynomial.eval u)
    have hq0 : q ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial R => p.coeff d) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hu this
    have hq_eval : ∀ x : R, q.eval x = 0 := by
      intro x
      rw [show q.eval x = Polynomial.eval₂ (MvPolynomial.eval u) x (e P) by
        simp [q, Polynomial.eval_map], eval_finSuccEquiv]
      exact hP (Fin.cons x u)
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hmem : x ∈ q.roots := (Polynomial.mem_roots hq0).mpr (hq_eval x)
    exact hx (Multiset.mem_toFinset.mpr hmem)

private lemma eval₂_bind₁_eq {K S : Type*} {σ τ : Type*} [CommRing K] [CommRing S]
    (φ : K →+* S) (v : τ → S) (f : σ → MvPolynomial τ K) (F : MvPolynomial σ K) :
    MvPolynomial.eval₂ φ v (MvPolynomial.bind₁ f F) =
      MvPolynomial.eval₂ φ (fun i => MvPolynomial.eval₂ φ v (f i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [map_mul, MvPolynomial.eval₂_mul, hp]

private noncomputable def univPoly (K : Type*) [CommRing K] (n : ℕ) :
    Polynomial (MvPolynomial (Fin (n + 1)) K) :=
  Polynomial.C (MvPolynomial.X 0) *
    ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j.succ))

private noncomputable def vieta (K : Type*) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K :=
  (univPoly K n).coeff (i : ℕ)

private lemma eval₂_vieta {K S : Type*} [CommRing K] [CommRing S] (φ : K →+* S)
    (n : ℕ) (v : Fin (n + 1) → S) (i : Fin (n + 1)) :
    MvPolynomial.eval₂ φ v (vieta K n i) =
      (Polynomial.C (v 0) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (v j.succ))).coeff (i : ℕ) := by
  unfold vieta univPoly
  change (MvPolynomial.eval₂Hom φ v)
    ((Polynomial.C (MvPolynomial.X 0) *
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j.succ))).coeff (i : ℕ)) = _
  rw [← Polynomial.coeff_map (MvPolynomial.eval₂Hom φ v)]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma split_mem_E {K : Type*} [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (c : K) (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    Polynomial.C c * ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) ∈
      OMA.S_mo_455832.E K n G := by
  set prodP : Polynomial K := ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))
  set p : Polynomial K := Polynomial.C c * prodP
  have hmonic : prodP.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)
  have hdeg_prod : prodP.natDegree = n := by
    unfold prodP
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)]
    simp
  have hdeg : p.natDegree = n := by
    rw [Polynomial.natDegree_C_mul hc, hdeg_prod]
  have hsep_prod : prodP.Separable := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).Separable := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.separable_one]
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk]
        refine Polynomial.Separable.mul (Polynomial.separable_X_sub_C) ih ?_
        refine IsCoprime.prod_right fun j hj => ?_
        have hne : a k ≠ a j := fun h => hk (ha h ▸ hj)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    exact hgen Finset.univ
  have hsep : p.Separable := by
    refine Polynomial.Separable.mul ((Polynomial.separable_C c).mpr hc.isUnit) hsep_prod ?_
    exact ⟨Polynomial.C c⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hc, map_one, zero_mul, add_zero]⟩
  have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hmonic.ne_zero
  let f : Fin n → p.rootSet p.SplittingField := fun i =>
    ⟨algebraMap K p.SplittingField (a i), by
      rw [Polynomial.mem_rootSet]
      refine ⟨hp0, ?_⟩
      simp only [p, prodP, map_mul, Polynomial.aeval_C, map_prod, map_sub, Polynomial.aeval_X]
      have hzero : ∏ j : Fin n,
          (algebraMap K p.SplittingField (a i) - algebraMap K p.SplittingField (a j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      rw [hzero, mul_zero]⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := congrArg Subtype.val hij
    exact ha ((algebraMap K p.SplittingField).injective h1)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Polynomial.mem_rootSet] at hx
    have h0 := hx.2
    simp only [p, prodP, map_mul, Polynomial.aeval_C, map_prod, map_sub, Polynomial.aeval_X] at h0
    have hc' : algebraMap K p.SplittingField c ≠ 0 := by
      intro h
      exact hc ((algebraMap K p.SplittingField).injective (by simpa using h))
    have hprod0 : ∏ j : Fin n, (x - algebraMap K p.SplittingField (a j)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hc'
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
    refine ⟨j, Subtype.ext ?_⟩
    exact (sub_eq_zero.mp hj).symm
  let r : Fin n ≃ p.rootSet p.SplittingField := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨hdeg, hsep, r, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
  change σ (algebraMap K p.SplittingField (a i)) = algebraMap K p.SplittingField (a i)
  exact σ.commutes (a i)

private lemma exists_roots_factor {L : Type*} [Field L] [IsAlgClosed L]
    (n : ℕ) (w : Fin (n + 1) → L) (hw : w (Fin.last n) ≠ 0) :
    ∃ b : Fin n → L,
      ∀ i : Fin (n + 1),
        (Polynomial.C (w (Fin.last n)) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (b j))).coeff (i : ℕ) =
          w i := by
  let f : Polynomial L := ∑ i : Fin (n + 1), Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)
  have hf_coeff : ∀ k : ℕ, f.coeff k = if hk : k < n + 1 then w ⟨k, hk⟩ else 0 := by
    intro k
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n + 1
    · rw [dif_pos hk]
      have h1 : ∀ i : Fin (n + 1),
          w i * (if k = (i : ℕ) then (1 : L) else 0) = if i = ⟨k, hk⟩ then w i else 0 := by
        intro i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp
        · have hki : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
          simp [hi, hki]
      simp_rw [h1]
      simp
    · rw [dif_neg hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hki : k ≠ (i : ℕ) := by omega
      simp [hki]
  have hf_deg_le : f.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hf_coeff k, dif_neg (by omega)]
  have hf_coeff_n : f.coeff n = w (Fin.last n) := by
    rw [hf_coeff n, dif_pos (by omega)]
    rfl
  have hf_deg : f.natDegree = n :=
    le_antisymm hf_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hf_coeff_n]; exact hw))
  have hf_lead : f.leadingCoeff = w (Fin.last n) := by
    rw [Polynomial.leadingCoeff, hf_deg, hf_coeff_n]
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hf_deg]
  have hprod : f = Polynomial.C f.leadingCoeff * (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    hsplits.eq_prod_roots
  let l : List L := f.roots.toList
  have hl_len : l.length = n := by
    rw [Multiset.length_toList, hcard]
  let b : Fin n → L := fun j => l.get ⟨j.1, by omega⟩
  have hprod_eq : (∏ j : Fin n, (Polynomial.X - Polynomial.C (b j))) =
      (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    have h1 : (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        (l.map fun a => Polynomial.X - Polynomial.C a).prod := by
      have hcoe : (l : Multiset L) = f.roots := Multiset.coe_toList f.roots
      rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
    rw [h1]
    have h2 : (List.ofFn b) = l := by
      apply List.ext_get (by simp [hl_len])
      intro i hi1 hi2
      simp [b]
    rw [← h2, List.map_ofFn, List.prod_ofFn]
    rfl
  refine ⟨b, fun i => ?_⟩
  rw [hprod_eq, ← hf_lead, ← hprod, hf_coeff (i : ℕ), dif_pos i.2]

end Sub1Mo455832

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  let Q : MvPolynomial (Fin (n + 1)) K := MvPolynomial.bind₁ (Sub1Mo455832.vieta K n) F
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let disc : MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.X 0 * ∏ p ∈ pairs, (MvPolynomial.X p.1.succ - MvPolynomial.X p.2.succ)
  have hdisc0 : disc ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero 0) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1.succ ≠ p.2.succ := fun h => ne_of_lt hlt (Fin.succ_injective _ h)
    intro hsub
    have hev := congrArg (MvPolynomial.eval (fun i : Fin (n + 1) => if i = p.1.succ then (1 : K) else 0)) hsub
    simp [hne.symm] at hev
  have hQdisc : Q * disc = 0 := by
    apply Sub1Mo455832.mvPoly_eq_zero_of_eval_eq_zero (n + 1)
    intro v
    rw [map_mul]
    by_cases hv0 : v 0 = 0
    · simp [disc, hv0]
    · by_cases hinj : Function.Injective (fun j : Fin n => v j.succ)
      · have hmem := Sub1Mo455832.split_mem_E n G (v 0) hv0 (fun j => v j.succ) hinj
        have hQ0 : MvPolynomial.eval v Q = 0 := by
          unfold Q
          change MvPolynomial.eval₂ (RingHom.id K) v (MvPolynomial.bind₁ (Sub1Mo455832.vieta K n) F) = 0
          rw [Sub1Mo455832.eval₂_bind₁_eq]
          have harg : (fun i : Fin (n + 1) => MvPolynomial.eval₂ (RingHom.id K) v (Sub1Mo455832.vieta K n i)) =
              (fun i : Fin (n + 1) => (Polynomial.C (v 0) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (v j.succ))).coeff (i : ℕ)) := by
            ext i
            exact Sub1Mo455832.eval₂_vieta (RingHom.id K) n v i
          rw [harg]
          exact hF _ hmem
        rw [hQ0, zero_mul]
      · unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨j1, j2, heq, hne⟩ := hinj
        have hzero : MvPolynomial.eval v disc = 0 := by
          unfold disc
          rw [map_mul, map_prod]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : (j1, j2) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [Finset.prod_eq_zero hmem (by simp [heq]), mul_zero]
          · have hmem : (j2, j1) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
            rw [Finset.prod_eq_zero hmem (by simp [heq]), mul_zero]
        rw [hzero, mul_zero]
  have hQ0 : Q = 0 := (mul_eq_zero.mp hQdisc).resolve_right hdisc0
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have : Infinite L := Infinite.of_injective ι ι.injective
  let FL : MvPolynomial (Fin (n + 1)) L := MvPolynomial.map ι F
  have hFLX : FL * MvPolynomial.X (Fin.last n) = 0 := by
    apply Sub1Mo455832.mvPoly_eq_zero_of_eval_eq_zero (n + 1)
    intro w
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hw : w (Fin.last n) = 0
    · rw [hw, mul_zero]
    · obtain ⟨b, hb⟩ := Sub1Mo455832.exists_roots_factor n w hw
      let v : Fin (n + 1) → L := Fin.cons (w (Fin.last n)) b
      have heval_FL : MvPolynomial.eval w FL = MvPolynomial.eval₂ ι v Q := by
        unfold FL Q
        rw [MvPolynomial.eval_map, Sub1Mo455832.eval₂_bind₁_eq]
        congr 1
        ext i
        rw [Sub1Mo455832.eval₂_vieta ι n v i]
        simpa [v] using (hb i).symm
      rw [heval_FL, hQ0, MvPolynomial.eval₂_zero, zero_mul]
  have hFL0 : FL = 0 := (mul_eq_zero.mp hFLX).resolve_right (MvPolynomial.X_ne_zero _)
  exact MvPolynomial.map_injective ι ι.injective (by simpa [FL] using hFL0)
