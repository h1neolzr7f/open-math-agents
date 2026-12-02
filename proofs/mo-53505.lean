import OMAStatements.S_mo_53505

-- Problem: Subgroups of the direct product intersecting trivially with the direct sum (MO 53505)
-- Credit: @h1neolzr7f

namespace OMA.Mo53505Proof

open OMA.S_mo_53505

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : y = x := by
  calc y = 0 + y := (zero_add y).symm
    _ = (x + x) + y := by rw [zmod2_add_self]
    _ = x + (x + y) := add_assoc x x y
    _ = x + 0 := by rw [h]
    _ = x := add_zero x

private lemma periodic_add_mul {f : ℕ → ZMod 2} {m : ℕ} (hper : ∀ n, f (n + m) = f n)
    (n k : ℕ) : f (n + k * m) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + (k + 1) * m = (n + k * m) + m := by ring
    rw [h1, hper, ih]

private lemma periodic_zero : (0 : ℕ → ZMod 2) ∈ periodic :=
  ⟨1, le_rfl, fun _ => rfl⟩

private lemma periodic_add {f g : ℕ → ZMod 2} (hf : f ∈ periodic) (hg : g ∈ periodic) :
    f + g ∈ periodic := by
  rcases hf with ⟨m1, hm1, hf⟩
  rcases hg with ⟨m2, hm2, hg⟩
  refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, fun n => ?_⟩
  show f (n + m1 * m2) + g (n + m1 * m2) = f n + g n
  have h1 : f (n + m1 * m2) = f n := by
    rw [Nat.mul_comm]
    exact periodic_add_mul hf n m2
  have h2 : g (n + m1 * m2) = g n :=
    periodic_add_mul hg n m1
  rw [h1, h2]

private lemma periodic_inter_finSupp {f : ℕ → ZMod 2} (hf : f ∈ periodic) (hfs : f ∈ finSupp) :
    f = 0 := by
  rcases hf with ⟨m, hm, hper⟩
  rcases hfs with ⟨N, hN⟩
  funext n
  have hle : N ≤ n + N * m := by
    have : N ≤ N * m := Nat.le_mul_of_pos_right N hm
    omega
  rw [← periodic_add_mul hper n N]
  exact hN (n + N * m) hle

private noncomputable def sqSeq : ℕ → ZMod 2 :=
  fun n => by
    classical
    exact if ∃ k : ℕ, n = k * k then 1 else 0

private lemma sqSeq_add_self : sqSeq + sqSeq = 0 := by
  funext n
  exact zmod2_add_self (sqSeq n)

private lemma not_eventually_periodic_sq (m N : ℕ) (hm : 1 ≤ m) :
    ∃ n : ℕ, N ≤ n ∧ sqSeq (n + m) ≠ sqSeq n := by
  classical
  set k : ℕ := max N m + 1
  refine ⟨k * k, ?_, ?_⟩
  · have hNk : N ≤ k := le_trans (le_max_left N m) (Nat.le_succ _)
    have hk2 : k ≤ k * k := Nat.le_mul_self k
    exact le_trans hNk hk2
  · have h1 : sqSeq (k * k) = 1 := by
      simp only [sqSeq]
      rw [if_pos ⟨k, rfl⟩]
    have h0 : sqSeq (k * k + m) = 0 := by
      simp only [sqSeq]
      rw [if_neg]
      rintro ⟨j, hj⟩
      have hk_lt_j : k < j := by
        by_contra hle
        push Not at hle
        have hsq : j * j ≤ k * k := Nat.mul_le_mul hle hle
        omega
      have hj_ge : k + 1 ≤ j := hk_lt_j
      have hsq : (k + 1) * (k + 1) ≤ j * j := Nat.mul_le_mul hj_ge hj_ge
      have hm_lt_k : m < k := Nat.lt_succ_of_le (le_max_right N m)
      have hbound : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      omega
    rw [h0, h1]
    decide

private noncomputable def KSubgroup : AddSubgroup (ℕ → ZMod 2) where
  carrier := {f | f ∈ periodic ∨ ∃ p ∈ periodic, f = p + sqSeq}
  zero_mem' := Or.inl periodic_zero
  add_mem' := by
    rintro f g (hf | ⟨p1, hp1, rfl⟩) (hg | ⟨p2, hp2, rfl⟩)
    · exact Or.inl (periodic_add hf hg)
    · refine Or.inr ⟨f + p2, periodic_add hf hp2, ?_⟩
      abel
    · refine Or.inr ⟨p1 + g, periodic_add hp1 hg, ?_⟩
      abel
    · refine Or.inl ?_
      have heq : (p1 + sqSeq) + (p2 + sqSeq) = p1 + p2 := by
        calc (p1 + sqSeq) + (p2 + sqSeq)
            = (p1 + p2) + (sqSeq + sqSeq) := by abel
          _ = (p1 + p2) + 0 := by rw [sqSeq_add_self]
          _ = p1 + p2 := add_zero _
      rw [heq]
      exact periodic_add hp1 hp2
  neg_mem' := by
    intro f hf
    have hneg : -f = f := by
      funext n
      exact zmod2_neg_eq (f n)
    rwa [hneg]

theorem main_proof :
    (∀ f ∈ periodic, f ∈ finSupp → f = 0) ∧
      ∃ K : AddSubgroup (ℕ → ZMod 2), periodic ⊆ (K : Set (ℕ → ZMod 2)) ∧
        (∃ h ∈ K, h ∉ periodic) ∧ ∀ f ∈ K, f ∈ finSupp → f = 0 := by
  refine ⟨fun f hf hfs => periodic_inter_finSupp hf hfs, KSubgroup, ?_, ?_, ?_⟩
  · intro f hf
    exact Or.inl hf
  · refine ⟨sqSeq, Or.inr ⟨0, periodic_zero, by simp⟩, ?_⟩
    rintro ⟨m, hm, hper⟩
    rcases not_eventually_periodic_sq m 0 hm with ⟨n, _, hne⟩
    exact hne (hper n)
  · rintro f (hf | ⟨p, ⟨m, hm, hper⟩, rfl⟩) hfs
    · exact periodic_inter_finSupp hf hfs
    · exfalso
      rcases hfs with ⟨N, hN⟩
      rcases not_eventually_periodic_sq m N hm with ⟨n, hnN, hne⟩
      have h1 : sqSeq n = p n := zmod2_eq_of_add_eq_zero (hN n hnN)
      have h2 : sqSeq (n + m) = p (n + m) := zmod2_eq_of_add_eq_zero (hN (n + m) (by omega))
      rw [h2, h1, hper n] at hne
      exact hne rfl

end OMA.Mo53505Proof

theorem OMA.solution : type_of% @OMA.S_mo_53505.main :=
  OMA.Mo53505Proof.main_proof
