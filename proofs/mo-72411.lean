import OMAStatements.S_mo_72411

open Finset

namespace Sub1Mo72411

private lemma ramsey_aux :
    ∀ k i j : ℕ, i + j = k →
      ∀ {α : Type} [DecidableEq α] (G : SimpleGraph α) (S : Finset α),
        (i + j).choose i ≤ S.card →
        (∃ s, s ⊆ S ∧ G.IsNClique (i + 1) s) ∨ (∃ t, t ⊆ S ∧ Gᶜ.IsNClique (j + 1) t) := by
  intro k
  induction k with
  | zero =>
    intro i j hij α _ G S hcard
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp only [Nat.choose_zero_right] at hcard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    left
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_⟩
    simp [SimpleGraph.isNClique_iff]
  | succ k ih =>
    intro i j hij α _ G S hcard
    cases i with
    | zero =>
      simp only [Nat.choose_zero_right] at hcard
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_⟩
      simp [SimpleGraph.isNClique_iff]
    | succ i =>
      cases j with
      | zero =>
        simp only [Nat.add_zero, Nat.choose_self] at hcard
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_⟩
        simp [SimpleGraph.isNClique_iff]
      | succ j =>
        classical
        have hpos : 0 < ((i + 1) + (j + 1)).choose (i + 1) :=
          Nat.choose_pos (by omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        set S' := S.erase v
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hv
        set N := S'.filter (fun w => G.Adj v w)
        set M := S'.filter (fun w => ¬ G.Adj v w)
        have hpart : N.card + M.card = S'.card :=
          Finset.card_filter_add_card_filter_not (s := S') (fun w => G.Adj v w)
        have hpascal : ((i + 1) + (j + 1)).choose (i + 1) =
            (i + (j + 1)).choose i + ((i + 1) + j).choose (i + 1) := by
          have heq : (i + 1) + (j + 1) = (i + j + 1) + 1 := by omega
          rw [heq, Nat.choose_succ_succ]
          congr 1 <;> congr 1 <;> omega
        have hor : (i + (j + 1)).choose i ≤ N.card ∨ ((i + 1) + j).choose (i + 1) ≤ M.card := by
          omega
        rcases hor with hN | hM
        · have hrec := ih i (j + 1) (by omega) G N hN
          rcases hrec with ⟨s, hsN, hscl⟩ | ⟨t, htN, htcl⟩
          · left
            have hvNs : v ∉ s := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hsN h)).1).1 rfl
            refine ⟨insert v s, Finset.insert_subset_iff.mpr ⟨hv, hsN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩, ?_⟩
            rw [SimpleGraph.isNClique_iff] at hscl ⊢
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hvNs, hscl.2]⟩
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact (Finset.mem_filter.mp (hsN hy)).2
            · exact G.adj_symm (Finset.mem_filter.mp (hsN hx)).2
            · exact hscl.1 hx hy hxy
          · right
            exact ⟨t, htN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), htcl⟩
        · have hrec := ih (i + 1) j (by omega) G M hM
          rcases hrec with ⟨s, hsM, hscl⟩ | ⟨t, htM, htcl⟩
          · left
            exact ⟨s, hsM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hscl⟩
          · right
            have hvMt : v ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (htM h)).1).1 rfl
            refine ⟨insert v t, Finset.insert_subset_iff.mpr ⟨hv, htM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩, ?_⟩
            rw [SimpleGraph.isNClique_iff] at htcl ⊢
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hvMt, htcl.2]⟩
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact (hxy rfl).elim
            · exact ⟨hxy, (Finset.mem_filter.mp (htM hy)).2⟩
            · exact ⟨hxy, fun hadj => (Finset.mem_filter.mp (htM hx)).2 (G.adj_symm hadj)⟩
            · exact htcl.1 hx hy hxy

private lemma count_eq_zero_of_ge (i j n : ℕ) (hn : (i + j).choose i ≤ n) :
    OMA.S_mo_72411.count i j n = 0 := by
  unfold OMA.S_mo_72411.count
  have hempty : {G : SimpleGraph (Fin n) |
      (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcfG, _, hcfGc⟩
    have hcard : (i + j).choose i ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using hn
    rcases ramsey_aux (i + j) i j rfl G Finset.univ hcard with ⟨s, _, hs⟩ | ⟨t, _, ht⟩
    · exact hcfG s hs
    · exact hcfGc t ht
  rw [hempty, Set.ncard_empty]

private lemma card_lt_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m.choose 2 := by
  set A := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  set B := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
  set C := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hC : C.card = m := by
    have : C = Finset.univ.image (fun i : Fin m => (i, i)) := by
      ext ⟨a, b⟩
      simp [C, eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA hpB
  have hdisjABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hpAB hpC
    rcases hpAB with h | h <;> exact (ne_of_lt h) (by first | exact hpC | exact hpC.symm)
  have hunion : (A ∪ B) ∪ C = Finset.univ := by
    ext ⟨a, b⟩
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : A.card + B.card + C.card = m * m := by
    have h1 : ((A ∪ B) ∪ C).card = m * m := by
      rw [hunion]
      simp
    rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB] at h1
    exact h1
  have hchoose : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have hmul : m * (m - 1) + m = m * m := by
    cases m with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.add_comm]
  omega

private lemma count_le_pow (i j m : ℕ) :
    OMA.S_mo_72411.count i j m ≤ 2 ^ m.choose 2 := by
  classical
  unfold OMA.S_mo_72411.count
  set P := {p : Fin m × Fin m // p.1 < p.2}
  let f : SimpleGraph (Fin m) → (P → Bool) := fun G p => decide (G.Adj p.1.1 p.1.2)
  have hf : Function.Injective f := by
    intro G₁ G₂ h
    ext a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h1 := congrFun h ⟨(a, b), hab⟩
      simpa [f] using h1
    · simp
    · have h1 := congrFun h ⟨(b, a), hba⟩
      have h2 : G₁.Adj b a ↔ G₂.Adj b a := by simpa [f] using h1
      exact ⟨fun h => G₂.adj_symm (h2.mp (G₁.adj_symm h)), fun h => G₁.adj_symm (h2.mpr (G₂.adj_symm h))⟩
  have hcard_le : Fintype.card (SimpleGraph (Fin m)) ≤ Fintype.card (P → Bool) :=
    Fintype.card_le_of_injective f hf
  have hPcard : Fintype.card P = m.choose 2 := by
    rw [Fintype.card_subtype]
    exact card_lt_pairs m
  have hpow : Fintype.card (P → Bool) = 2 ^ m.choose 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, hPcard]
  calc ({G : SimpleGraph (Fin m) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)}).ncard
      ≤ (Set.univ : Set (SimpleGraph (Fin m))).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card (SimpleGraph (Fin m)) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ 2 ^ m.choose 2 := hcard_le.trans_eq hpow

end Sub1Mo72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  dsimp only
  set R := (i + j).choose i
  have hRpos : 1 ≤ R := Nat.choose_pos (Nat.le_add_right i j)
  refine ⟨fun n hn => Sub1Mo72411.count_eq_zero_of_ge i j n hn, ?_⟩
  have htsum : (∑' n : ℕ, OMA.S_mo_72411.count i j (n + 1)) =
      ∑ n ∈ Finset.range (R - 1), OMA.S_mo_72411.count i j (n + 1) := by
    refine tsum_eq_sum fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    exact Sub1Mo72411.count_eq_zero_of_ge i j (n + 1) (by omega)
  rw [htsum]
  exact Finset.sum_le_sum fun n _ => Sub1Mo72411.count_le_pow i j (n + 1)
