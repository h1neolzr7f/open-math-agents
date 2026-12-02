import OMAStatements.S_mo_402105

-- Problem: An algebraic view of graph reconstruction (MathOverflow 402105)
-- Disproof: n = 4, G = 2K_2 is reconstructible (AllReconstructionsIso G holds),
-- while AlgebraicStatement G fails because Psi G S produces both 2K_2 and P_3 ∪ K_1.
-- Credit: @h1neolzr7f

namespace OMA.Mo402105Disproof

open Matrix OMA.S_mo_402105

/-- The graph 2K_2 on Fin 4 with edges {0, 1} and {2, 3}. -/
private def twoK2 : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun a b h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> exact absurd h1 (by decide)⟩

private instance : DecidableRel twoK2.Adj := fun a b => by
  unfold twoK2
  infer_instance

/-! ### Part 1: AllReconstructionsIso twoK2 -/

private lemma induced_edges_twoK2 (i : Fin 4) :
    (Finset.univ.filter (fun p : ({i}ᶜ : Set (Fin 4)) × ({i}ᶜ : Set (Fin 4)) =>
      (twoK2.induce ({i}ᶜ : Set (Fin 4))).Adj p.1 p.2)).card = 2 := by
  fin_cases i <;> decide

private lemma card_induced_edges_eq {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
    {i j : Fin 4}
    (e : twoK2.induce ({i}ᶜ : Set (Fin 4)) ≃g H.induce ({j}ᶜ : Set (Fin 4))) :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card = 2 := by
  classical
  have h1 := induced_edges_twoK2 i
  have h2 : (Finset.univ.filter (fun p : ({i}ᶜ : Set (Fin 4)) × ({i}ᶜ : Set (Fin 4)) =>
      (twoK2.induce ({i}ᶜ : Set (Fin 4))).Adj p.1 p.2)).card =
      (Finset.univ.filter (fun p : ({j}ᶜ : Set (Fin 4)) × ({j}ᶜ : Set (Fin 4)) =>
        (H.induce ({j}ᶜ : Set (Fin 4))).Adj p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact e.map_rel_iff.2 hp
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e.injective heq.1) (e.injective heq.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (twoK2.induce ({i}ᶜ : Set (Fin 4))).Adj (e.symm q.1) (e.symm q.2) ↔
          (H.induce ({j}ᶜ : Set (Fin 4))).Adj (e (e.symm q.1)) (e (e.symm q.2)) :=
        e.map_rel_iff.symm
      rw [this]
      simpa using hq
  have h3 : (Finset.univ.filter (fun p : ({j}ᶜ : Set (Fin 4)) × ({j}ᶜ : Set (Fin 4)) =>
      (H.induce ({j}ᶜ : Set (Fin 4))).Adj p.1 p.2)).card =
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp, p.1.2, p.2.2⟩
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(⟨q.1, hq.2.1⟩, ⟨q.2, hq.2.2⟩), by simp [hq.1], rfl⟩
  omega

private lemma deg_eq_one_of_hypomorphic {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
    (hhyp : Hypomorphic twoK2 H) :
    ∀ v : Fin 4, (Finset.univ.filter (fun w : Fin 4 => H.Adj v w)).card = 1 := by
  classical
  rcases hhyp with ⟨σ, hσ⟩
  have hcard : ∀ j : Fin 4,
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card = 2 := by
    intro j
    rcases hσ (σ.symm j) with ⟨e⟩
    have hσj : σ (σ.symm j) = j := σ.apply_symm_apply j
    rw [hσj] at e
    exact card_induced_edges_eq e
  let E : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2)
  have hdouble : ∑ j : Fin 4,
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card =
      2 * E.card := by
    have hsum : ∀ j : Fin 4,
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card =
        ∑ p ∈ E, if p.1 ≠ j ∧ p.2 ≠ j then 1 else 0 := by
      intro j
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext p
      simp [E]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ E, (∑ j : Fin 4, if p.1 ≠ j ∧ p.2 ≠ j then 1 else 0) = 2 := by
      intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := H.ne_of_adj hp
      have hset : (Finset.univ.filter (fun j : Fin 4 => p.1 ≠ j ∧ p.2 ≠ j)) =
          (Finset.univ : Finset (Fin 4)) \ {p.1, p.2} := by
        ext j
        simp [ne_comm]
      rw [Finset.sum_boole, Nat.cast_id, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hpair : ({p.1, p.2} : Finset (Fin 4)).card = 2 := Finset.card_pair hne
      have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_card : E.card = 4 := by
    have h8 : ∑ j : Fin 4,
        (Finset.univ.filter (fun p : Fin 4 × Fin 4 => H.Adj p.1 p.2 ∧ p.1 ≠ j ∧ p.2 ≠ j)).card = 8 := by
      simp_rw [hcard]
      decide
    omega
  intro v
  let A : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)
  let B : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ p.1 = v)
  let C : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => H.Adj p.1 p.2 ∧ p.2 = v)
  have hdisjAB : Disjoint A B := Finset.disjoint_filter.2 fun p _ h1 h2 => h1.2.1 h2.2
  have hdisjAC : Disjoint A C := Finset.disjoint_filter.2 fun p _ h1 h2 => h1.2.2 h2.2
  have hdisjBC : Disjoint B C := Finset.disjoint_filter.2 fun p _ h1 h2 =>
    H.ne_of_adj h1.1 (h1.2.trans h2.2.symm)
  have hunion : E = A ∪ (B ∪ C) := by
    ext p
    simp only [E, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases h1 : p.1 = v
      · exact Or.inr (Or.inl ⟨h, h1⟩)
      · by_cases h2 : p.2 = v
        · exact Or.inr (Or.inr ⟨h, h2⟩)
        · exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hB_card : B.card = (Finset.univ.filter (fun w : Fin 4 => H.Adj v w)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp.2]; exact hp.1
    · intro p1 hp1 p2 hp2 heq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(v, w), by simp [B, hw], rfl⟩
  have hC_card : C.card = (Finset.univ.filter (fun w : Fin 4 => H.Adj v w)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (by rw [← hp.2]; exact hp.1 : H.Adj p.1 v).symm
    · intro p1 hp1 p2 hp2 heq
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Prod.ext heq (hp1.2.trans hp2.2.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(w, v), by simp [C, hw.symm], rfl⟩
  have htot : E.card = A.card + B.card + C.card := by
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hdisjAB, hdisjAC⟩),
      Finset.card_union_of_disjoint hdisjBC, add_assoc]
  have hA2 : A.card = 2 := hcard v
  omega

private lemma allReconstructionsIso_twoK2 : AllReconstructionsIso twoK2 := by
  classical
  intro H hhyp
  have hdeg := deg_eq_one_of_hypomorphic hhyp
  have huniq : ∀ v : Fin 4, ∃! w : Fin 4, H.Adj v w := by
    intro v
    rcases Finset.card_eq_one.1 (hdeg v) with ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · have : w ∈ Finset.univ.filter (fun x : Fin 4 => H.Adj v x) := by rw [hw]; simp
      simpa using this
    · intro u hu
      have : u ∈ Finset.univ.filter (fun x : Fin 4 => H.Adj v x) := by simpa using hu
      rw [hw, Finset.mem_singleton] at this
      exact this
  rcases huniq 0 with ⟨a, h0a, h0a_uniq⟩
  have ha0 : a ≠ 0 := (H.ne_of_adj h0a).symm
  have hb_ex : ∃ b : Fin 4, b ≠ 0 ∧ b ≠ a := by
    have hcard_lt : ({0, a} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      rw [Finset.card_pair ha0.symm]
      decide
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨b, _, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact ⟨b, hb.1, hb.2⟩
  rcases hb_ex with ⟨b, hb0, hba⟩
  rcases huniq b with ⟨c, hbc, hbc_uniq⟩
  have hcb : c ≠ b := (H.ne_of_adj hbc).symm
  have hc0 : c ≠ 0 := by
    intro h
    subst h
    exact hba (h0a_uniq b hbc.symm)
  have hca : c ≠ a := by
    intro h
    rw [h] at hbc
    rcases huniq a with ⟨u, _, hu_uniq⟩
    have h1 : 0 = u := hu_uniq 0 h0a.symm
    have h2 : b = u := hu_uniq b hbc.symm
    exact hb0 (h2.trans h1.symm)
  let f : Fin 4 → Fin 4 := fun x =>
    match x with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => b
    | ⟨3, _⟩ => c
  have hfinj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp only [f] at hxy ⊢
    all_goals first | rfl | exact absurd hxy ha0.symm | exact absurd hxy hb0.symm |
      exact absurd hxy hc0.symm | exact absurd hxy ha0 | exact absurd hxy hba.symm |
      exact absurd hxy hca.symm | exact absurd hxy hb0 | exact absurd hxy hba |
      exact absurd hxy hcb.symm | exact absurd hxy hc0 | exact absurd hxy hca |
      exact absurd hxy hcb
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have huniq_a : ∀ w, H.Adj a w ↔ w = 0 := by
    intro w
    constructor
    · intro haw
      rcases huniq a with ⟨u, _, hu⟩
      exact (hu w haw).trans (hu 0 h0a.symm).symm
    · rintro rfl; exact h0a.symm
  have huniq_c : ∀ w, H.Adj c w ↔ w = b := by
    intro w
    constructor
    · intro hcw
      rcases huniq c with ⟨u, _, hu⟩
      exact (hu w hcw).trans (hu b hbc.symm).symm
    · rintro rfl; exact hbc.symm
  have huniq_0 : ∀ w, H.Adj 0 w ↔ w = a := fun w => ⟨h0a_uniq w, fun h => h ▸ h0a⟩
  have huniq_b : ∀ w, H.Adj b w ↔ w = c := fun w => ⟨hbc_uniq w, fun h => h ▸ hbc⟩
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  fin_cases x <;> fin_cases y
  all_goals
    simp only [e, Equiv.ofBijective_apply, f, twoK2, huniq_0, huniq_a, huniq_b, huniq_c]
    try simp [ha0, ha0.symm, hb0, hb0.symm, hc0, hc0.symm, hba, hba.symm, hca, hca.symm, hcb, hcb.symm]

/-! ### Part 2: ¬ AlgebraicStatement twoK2 -/

private def S1 : Fin 4 → Equiv.Perm (Fin 4) := fun _ => 1

private def S2 : Fin 4 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.swap 1 3
  | ⟨1, _⟩ => Equiv.swap 1 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

private lemma permMatrix_entry (P : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    P.permMatrix ℚ i j = if P i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma permMatrix_conj_apply (P : Equiv.Perm (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℚ)
    (a b : Fin 4) :
    (P.permMatrix ℚ * M * (P.permMatrix ℚ)ᵀ) a b = M (P a) (P b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_entry]
  have hleft : ∀ x : Fin 4, (∑ y : Fin 4, (if P a = y then (1 : ℚ) else 0) * M y x) = M (P a) x := by
    intro x
    simp
  simp_rw [hleft]
  simp

private lemma psi_S1_apply (a b : Fin 4) :
    Psi twoK2 S1 a b = if twoK2.Adj a b then 1 else 0 := by
  unfold Psi S1
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, permMatrix_conj_apply,
    Equiv.Perm.one_apply]
  unfold cardMatrix
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [twoK2] <;> norm_num

private lemma psi_S2_apply (a b : Fin 4) :
    Psi twoK2 S2 a b =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0 := by
  unfold Psi
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, permMatrix_conj_apply]
  unfold cardMatrix
  rw [Fin.sum_univ_four]
  simp only [S2, Equiv.Perm.one_apply]
  fin_cases a <;> fin_cases b <;>
    simp [twoK2, Equiv.swap_apply_def] <;> norm_num

private lemma coherent_S1 : Coherent twoK2 S1 := by
  unfold Coherent
  ext a b
  simp only [Matrix.hadamard_apply, psi_S1_apply]
  split_ifs <;> norm_num

private lemma coherent_S2 : Coherent twoK2 S2 := by
  unfold Coherent
  ext a b
  simp only [Matrix.hadamard_apply, psi_S2_apply]
  split_ifs <;> norm_num

private lemma psi_S1_row_has_one (x : Fin 4) : ∃ b : Fin 4, Psi twoK2 S1 x b = 1 := by
  fin_cases x
  · exact ⟨1, by rw [psi_S1_apply]; simp [twoK2]⟩
  · exact ⟨0, by rw [psi_S1_apply]; simp [twoK2]⟩
  · exact ⟨3, by rw [psi_S1_apply]; simp [twoK2]⟩
  · exact ⟨2, by rw [psi_S1_apply]; simp [twoK2]⟩

private lemma not_algebraicStatement_twoK2 : ¬ AlgebraicStatement twoK2 := by
  intro halg
  rcases halg S1 S2 coherent_S1 coherent_S2 with ⟨Q, hQ⟩
  set a : Fin 4 := Q.symm 3
  have hrow0 : ∀ b : Fin 4, Psi twoK2 S1 a b = 0 := by
    intro b
    have h := congrFun (congrFun hQ a) b
    rw [permMatrix_conj_apply] at h
    have hQa : Q a = 3 := Q.apply_symm_apply 3
    rw [hQa, psi_S2_apply] at h
    have hcond : ¬ ((3 : Fin 4) = 0 ∧ Q b = 1 ∨ (3 : Fin 4) = 1 ∧ Q b = 0 ∨
        (3 : Fin 4) = 1 ∧ Q b = 2 ∨ (3 : Fin 4) = 2 ∧ Q b = 1) := by simp
    rw [if_neg hcond] at h
    exact h
  rcases psi_S1_row_has_one a with ⟨b, hb⟩
  have h01 : (0 : ℚ) = 1 := (hrow0 b).symm.trans hb
  norm_num at h01

theorem disproof_proof : ¬ (∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n),
    AllReconstructionsIso G ↔ AlgebraicStatement G) := by
  intro hmain
  have hiff := hmain 4 (by norm_num) twoK2
  exact not_algebraicStatement_twoK2 (hiff.1 allReconstructionsIso_twoK2)

end OMA.Mo402105Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402105.main) :=
  OMA.Mo402105Disproof.disproof_proof
