import OMAStatements.S_mo_436350
import Mathlib

-- Problem: Comparing a residue tuple with half the modulus
-- Upstream: formal-conjectures statements/mo-436350.lean (declaration OMA.S_mo_436350.main)
-- Credit: @h1neolzr7f

/-!
Each table entry lookup(i, z % p_i) lies in [0, N) and satisfies the CRT congruences
(z % p_i mod p_i and 0 mod p_j for j != i). By induction on the list, combine N computes
the sum modulo N, which lies in [0, N) and agrees with z modulo every pairwise-coprime p_j,
hence equals z modulo N and therefore equals z. Since N is odd, z < (N + 1) / 2 iff 2 * z < N.
-/

namespace OMA.P436350

open OMA.S_mo_436350

private lemma combine_eq_mod (N : ℕ) (hN : 0 < N) :
    ∀ l : List ℕ, (∀ x ∈ l, x < N) → combine N l = l.sum % N
  | [], _ => by simp [combine]
  | a :: tail, hl => by
    have ha : a < N := hl a (List.mem_cons_self ..)
    have htail : combine N tail = tail.sum % N :=
      combine_eq_mod N hN tail (fun x hx => hl x (List.mem_cons_of_mem a hx))
    have hmod_lt : tail.sum % N < N := Nat.mod_lt _ hN
    simp only [combine, htail, List.sum_cons]
    have hadd_mod : (a + tail.sum) % N = (a + tail.sum % N) % N := (Nat.add_mod_mod a tail.sum N).symm
    rw [hadd_mod]
    split_ifs with hle
    · have hlt : a + tail.sum % N - N < N := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma odd_list_prod : ∀ l : List ℕ, (∀ x ∈ l, Odd x) → Odd l.prod
  | [], _ => by simp
  | a :: tail, hl => by
    rw [List.prod_cons]
    exact (hl a (List.mem_cons_self ..)).mul
      (odd_list_prod tail (fun x hx => hl x (List.mem_cons_of_mem a hx)))

private lemma finset_sum_modEq {α : Type*} (s : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

end OMA.P436350

open OMA.S_mo_436350 OMA.P436350 in
theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hodd N z hz_pos hz_lt
  have hN_pos : 0 < N := lt_trans hz_pos hz_lt
  have hN_eq : N = ((List.finRange k).map p).prod := by
    simp [N, List.ofFn_eq_map]
  have hN_odd : Odd N := by
    apply odd_list_prod
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hodd i).2
  let L : List ℕ := List.ofFn (fun i => lookup p hp hc i (z % p i))
  have hL_lt : ∀ x ∈ L, x < N := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hN_eq]
    exact Nat.chineseRemainderOfList_lt_prod _ p (List.finRange k) hc (fun j _ => hp j)
  have hc_eq : combine N L = L.sum % N := combine_eq_mod N hN_pos L hL_lt
  have hc_lt : combine N L < N := by
    rw [hc_eq]
    exact Nat.mod_lt _ hN_pos
  have hc_mod : ∀ j ∈ List.finRange k, combine N L ≡ z [MOD p j] := by
    intro j _
    have hdvd : p j ∣ N := by
      apply List.dvd_prod
      rw [List.mem_ofFn]
      exact ⟨j, rfl⟩
    have h1 : combine N L ≡ L.sum [MOD p j] := by
      rw [hc_eq]
      exact (Nat.mod_modEq L.sum N).of_dvd hdvd
    have hLsum : L.sum = ∑ i : Fin k, lookup p hp hc i (z % p i) := by
      simp [L, List.sum_ofFn]
    have h2 : L.sum ≡ ∑ i : Fin k, (if j = i then z % p i else 0) [MOD p j] := by
      rw [hLsum]
      refine finset_sum_modEq Finset.univ _ _ (p j) (fun i _ => ?_)
      exact (Nat.chineseRemainderOfList _ p (List.finRange k) hc).prop j (List.mem_finRange j)
    have h3 : (∑ i : Fin k, if j = i then z % p i else 0) = z % p j := by
      simp
    have h4 : z % p j ≡ z [MOD p j] := Nat.mod_modEq z (p j)
    exact (h1.trans h2).trans (h3 ▸ h4)
  have hcz_modN : combine N L ≡ z [MOD N] := by
    have h1 := Nat.chineseRemainderOfList_modEq_unique (fun _ => z) p (List.finRange k) hc hc_mod
    have h2 := Nat.chineseRemainderOfList_modEq_unique (fun _ => z) p (List.finRange k) hc
      (fun j _ => Nat.ModEq.refl z)
    have h3 := h1.trans h2.symm
    rwa [← hN_eq] at h3
  have hcz : combine N L = z := by
    change combine N L % N = z % N at hcz_modN
    rw [Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt hz_lt] at hcz_modN
    exact hcz_modN
  rw [hcz]
  obtain ⟨m, hm⟩ := hN_odd
  omega
