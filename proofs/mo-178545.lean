import OMAStatements.S_mo_178545
import Mathlib

-- Problem: Duration and critical group order in chip-firing games on paths and stars
-- Upstream: formal-conjectures statements/mo-178545.lean (declaration OMA.S_mo_178545.main)
-- Credit: @h1neolzr7f

/-!
For any tree G on Fin (k + 2), the unique spanning tree is G itself, so criticalOrder G = 1.
For the star graph S = starGraph 0 on Fin (k + 2), the center has degree k + 1 > k so it can
never fire, while each leaf firing increases the center chip count by 1; hence max duration is k.
For the path graph P = pathGraph (k + 2), placing k chips at vertex 0 achieves (k + 2).choose 3
firings via an inductive shift-push cascade. Conversely, tracking firing counts and last-firing
timestamps shows every fired interval [L, R] of vertices is self-contained with internal final
chip sum >= R - L, yielding c_j - c_{j+1} <= k_I - (j - L) and sum_{i in I} c_i <= (k_I + 2).choose 3;
strong induction over prefixes and superadditivity of choose 3 gives l <= (k + 2).choose 3.
-/

namespace OMA.P178545

open Finset SimpleGraph
open scoped Classical

open OMA.S_mo_178545

/-! ### Section 1: Critical order of trees (pathGraph and starGraph) -/

private lemma criticalOrder_eq_one_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) : criticalOrder G = 1 := by
  have hne : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨G, le_rfl, hG⟩⟩
  have hsub : Subsingleton {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    ⟨fun ⟨T1, hle1, hT1⟩ ⟨T2, hle2, hT2⟩ => by
      have e1 : T1 = G := le_antisymm hle1 ((isTree_iff_minimal_connected.mp hG).2 hT1.connected hle1)
      have e2 : T2 = G := le_antisymm hle2 ((isTree_iff_minimal_connected.mp hG).2 hT2.connected hle2)
      exact Subtype.ext (e1.trans e2.symm)⟩
  exact Nat.card_unique

private lemma isTree_pathGraph (m : ℕ) : (pathGraph (m + 1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected m, ?_⟩
  let e : Fin m ≃ (pathGraph (m + 1)).edgeSet :=
    { toFun := fun i =>
        ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by
          rw [mem_edgeSet, pathGraph_adj]; left; rfl⟩
      invFun := fun ⟨ep, hep⟩ =>
        ⟨min (Quot.out ep).1.val (Quot.out ep).2.val, by
          have hout : s((Quot.out ep).1, (Quot.out ep).2) = ep := Quot.out_eq ep
          have hab : (pathGraph (m + 1)).Adj (Quot.out ep).1 (Quot.out ep).2 := by
            have hmem : s((Quot.out ep).1, (Quot.out ep).2) ∈ (pathGraph (m + 1)).edgeSet := by
              rw [hout]; exact hep
            simpa only [mem_edgeSet] using hmem
          rw [pathGraph_adj] at hab
          omega⟩
      left_inv := fun i => by
        ext
        set ep : Sym2 (Fin (m + 1)) := s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
        have hout : s((Quot.out ep).1, (Quot.out ep).2) = ep := Quot.out_eq ep
        rw [Sym2.eq_iff] at hout
        change min (Quot.out ep).1.val (Quot.out ep).2.val = i.val
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; dsimp; omega
        · rw [h1, h2]; dsimp; omega
      right_inv := fun ⟨ep, hep⟩ => by
        ext1
        set a : Fin (m + 1) := (Quot.out ep).1
        set b : Fin (m + 1) := (Quot.out ep).2
        have hout : s(a, b) = ep := Quot.out_eq ep
        have hab : (pathGraph (m + 1)).Adj a b := by
          have hmem : s(a, b) ∈ (pathGraph (m + 1)).edgeSet := by rw [hout]; exact hep
          simpa only [mem_edgeSet] using hmem
        rw [pathGraph_adj] at hab
        change s(⟨min a.val b.val, _⟩, ⟨min a.val b.val + 1, _⟩) = ep
        refine Eq.trans ?_ hout
        rcases hab with h | h
        · apply Sym2.eq_iff.mpr; left
          constructor <;> ext <;> dsimp <;> omega
        · apply Sym2.eq_iff.mpr; right
          constructor <;> ext <;> dsimp <;> omega }
  have hcard : Nat.card (pathGraph (m + 1)).edgeSet = m := by
    rw [← Nat.card_congr e]; simp
  rw [hcard]
  simp

/-! ### Section 2: General chip-firing invariants -/

private lemma fire_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x : V → ℤ} {v : V}
    (hx : ∀ i, 0 ≤ x i) (hleg : (G.degree v : ℤ) ≤ x v) :
    ∀ u, 0 ≤ fire G x v u := by
  intro u
  unfold fire
  by_cases huv : u = v
  · subst huv; simp; linarith
  · have := hx u
    simp only [huv, ↓reduceIte, sub_zero]
    split_ifs <;> linarith

private lemma fire_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℤ) (v : V) :
    ∑ u : V, fire G x v u = ∑ u : V, x u := by
  unfold fire
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ u : V, (if u = v then (G.degree v : ℤ) else 0) = (G.degree v : ℤ) := by
    simp
  have h2 : ∑ u : V, (if G.Adj v u then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun u => G.Adj v u)) = G.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, G.card_neighborFinset_eq_degree]
  rw [h1, h2]
  ring

private lemma plays_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ}
    (hp : Plays G x l y) (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ y i := by
  induction hp with
  | nil _ => exact hx
  | cons v hleg _ ih => exact ih (fire_nonneg G hx hleg)

private lemma plays_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ}
    (hp : Plays G x l y) : ∑ i, y i = ∑ i, x i := by
  induction hp with
  | nil _ => rfl
  | cons v _ _ ih => rw [ih, fire_sum]

private lemma plays_trans {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y z : V → ℤ} {l1 l2 : ℕ}
    (h1 : Plays G x l1 y) (h2 : Plays G y l2 z) : Plays G x (l1 + l2) z := by
  induction h1 with
  | nil _ => simpa using h2
  | cons v hleg _ ih =>
    rw [Nat.add_right_comm]
    exact Plays.cons v hleg (ih h2)

private lemma plays_add_const {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y c : V → ℤ} {l : ℕ}
    (hp : Plays G x l y) (hc : ∀ i, 0 ≤ c i) :
    Plays G (fun i => x i + c i) l (fun i => y i + c i) := by
  induction hp with
  | nil _ => exact Plays.nil _
  | @cons a b m v hleg _ ih =>
    have hleg' : (G.degree v : ℤ) ≤ a v + c v := by linarith [hc v]
    have hfire : fire G (fun i => a i + c i) v = fun i => fire G a v i + c i := by
      funext u; unfold fire; ring
    exact Plays.cons v hleg' (hfire ▸ ih)

/-! ### Section 3: Star graph exact duration = k -/

private lemma star_deg_center (k : ℕ) [DecidableRel (starGraph (0 : Fin (k + 2))).Adj] :
    (starGraph (0 : Fin (k + 2))).degree 0 = k + 1 := by
  have hnb : (starGraph (0 : Fin (k + 2))).neighborFinset 0 = Finset.univ.erase 0 := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      starGraph_adj]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private lemma star_deg_leaf (k : ℕ) [DecidableRel (starGraph (0 : Fin (k + 2))).Adj]
    {v : Fin (k + 2)} (hv : v ≠ 0) :
    (starGraph (0 : Fin (k + 2))).degree v = 1 := by
  have hnb : (starGraph (0 : Fin (k + 2))).neighborFinset v = {0} := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, starGraph_adj]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hv
      · rfl
    · rintro rfl
      exact ⟨hv, Or.inr rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma star_upper (k : ℕ) :
    ∀ l ∈ lengths (starGraph (0 : Fin (k + 2))) k, l ≤ k := by
  rintro l ⟨x, y, hx, hsum, hp⟩
  have hstep : ∀ {a b : Fin (k + 2) → ℤ} {m : ℕ},
      Plays (starGraph (0 : Fin (k + 2))) a m b →
      (∀ i, 0 ≤ a i) → (∑ i, a i = (k : ℤ)) → b 0 = a 0 + (m : ℤ) := by
    intro a b m hpl
    induction hpl with
    | nil _ => intros; simp
    | @cons a' b' m' v hleg tail ih =>
      intro ha hsm
      have hv0 : v ≠ 0 := by
        intro hv
        subst hv
        have hdeg := @star_deg_center k (Classical.decRel _)
        have hle : a' 0 ≤ ∑ i, a' i :=
          Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ 0)
        rw [hdeg] at hleg
        omega
      have hf0 : fire (starGraph (0 : Fin (k + 2))) a' v 0 = a' 0 + 1 := by
        unfold fire
        have hadj : (starGraph (0 : Fin (k + 2))).Adj v 0 := starGraph_center_adj' hv0.symm
        have hne : (0 : Fin (k + 2)) ≠ v := hv0.symm
        simp only [hne, ↓reduceIte, sub_zero, hadj]
      have hih := ih (fire_nonneg _ ha hleg) (by rw [fire_sum, hsm])
      rw [hih, hf0]
      push_cast; ring
  have hy0 := hstep hp hx hsum
  have hyn := plays_nonneg hp hx
  have hys := plays_sum hp
  have hle : y 0 ≤ ∑ i, y i := Finset.single_le_sum (fun i _ => hyn i) (Finset.mem_univ 0)
  have hx0 := hx 0
  omega

private lemma star_mem (k : ℕ) : k ∈ lengths (starGraph (0 : Fin (k + 2))) k := by
  let v1 : Fin (k + 2) := ⟨1, by omega⟩
  have hv1 : v1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = 0 at hv
    omega
  have hdeg := @star_deg_leaf k (Classical.decRel _) v1 hv1
  have hplay : ∀ m : ℕ, ∃ y : Fin (k + 2) → ℤ,
      Plays (starGraph (0 : Fin (k + 2)))
        (fun i => if i = v1 then (m : ℤ) else if i = 0 then ((k : ℤ) - m) else 0) m y := by
    intro m
    induction m with
    | zero => exact ⟨_, Plays.nil _⟩
    | succ m ih =>
      rcases ih with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have hleg : (@SimpleGraph.degree _ (starGraph (0 : Fin (k + 2))) v1 (Fintype.ofFinite _) : ℤ) ≤
          (if v1 = v1 then ((m + 1 : ℕ) : ℤ) else if v1 = 0 then ((k : ℤ) - (m + 1 : ℕ)) else 0) := by
        have hd' : @SimpleGraph.degree _ (starGraph (0 : Fin (k + 2))) v1 (Fintype.ofFinite _) = 1 := by
          convert hdeg
        rw [hd']; simp
      have hfeq : fire (starGraph (0 : Fin (k + 2)))
          (fun i => if i = v1 then ((m + 1 : ℕ) : ℤ) else if i = 0 then ((k : ℤ) - (m + 1 : ℕ)) else 0) v1 =
          (fun i => if i = v1 then (m : ℤ) else if i = 0 then ((k : ℤ) - m) else 0) := by
        funext u
        unfold fire
        by_cases hu1 : u = v1
        · subst hu1
          have hnadj : ¬ (starGraph (0 : Fin (k + 2))).Adj v1 v1 :=
            (starGraph (0 : Fin (k + 2))).loopless.irrefl v1
          simp only [↓reduceIte, hnadj, add_zero]
          have hsub : ∀ d : ℕ, d = 1 → ((m + 1 : ℕ) : ℤ) - (d : ℤ) = (m : ℤ) := by
            intro d hd; subst hd; push_cast; ring
          exact hsub _ (by convert star_deg_leaf k hv1)
        · by_cases hu0 : u = 0
          · subst hu0
            have hadj : (starGraph (0 : Fin (k + 2))).Adj v1 0 := starGraph_center_adj' hv1.symm
            simp only [hu1, ↓reduceIte, hadj, sub_zero]
            push_cast; ring
          · have hnadj : ¬ (starGraph (0 : Fin (k + 2))).Adj v1 u := by
              rw [starGraph_adj]; rintro ⟨_, h | h⟩
              · exact hv1 h
              · exact hu0 h
            simp only [hu1, hu0, hnadj, ↓reduceIte, sub_zero, add_zero]
      exact Plays.cons v1 (by convert hleg) (hfeq ▸ hy)
  rcases hplay k with ⟨y, hy⟩
  refine ⟨fun i => if i = v1 then (k : ℤ) else if i = 0 then ((k : ℤ) - k) else 0, y, ?_, ?_, hy⟩
  · intro i
    by_cases h1 : i = v1
    · simp [h1]
    · simp [h1]
  · have heq : (fun i : Fin (k + 2) => if i = v1 then (k : ℤ) else if i = 0 then ((k : ℤ) - k) else 0) =
        (fun i => if i = v1 then (k : ℤ) else 0) := by
      funext i; simp
    rw [heq]; simp

/-! ### Section 4: Path graph degrees and lower bound (k + 2).choose 3 -/

private lemma pathGraph_degree_zero (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
    dsimp; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma pathGraph_degree_last (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma pathGraph_degree_mid (n : ℕ) (v : Fin n) (h0 : 0 < v.val) (hl : v.val + 1 < n) :
    (pathGraph n).degree v = 2 := by
  have hnb : (pathGraph n).neighborFinset v = {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      pathGraph_adj, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private def onesRange (n a b : ℕ) : Fin n → ℤ :=
  fun i => if a ≤ i.val ∧ i.val ≤ b then 1 else 0

private def cascadeState (n m r : ℕ) : Fin n → ℤ :=
  fun i =>
    if i.val = r then (if r = 0 then 1 else 2)
    else if i.val = r + 1 then 0
    else if 1 ≤ i.val ∧ i.val ≤ m + 1 then 1
    else 0

private lemma path_cascade (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m + 1 < n) :
    ∀ r : ℕ, r ≤ m →
      Plays (pathGraph n) (cascadeState n m r) (r + 1) (onesRange n 1 (m + 1)) := by
  intro r
  induction r with
  | zero =>
    intro _
    let v0 : Fin n := ⟨0, by omega⟩
    have hdeg : (pathGraph n).degree v0 = 1 := pathGraph_degree_zero n hn
    have hleg : ((pathGraph n).degree v0 : ℤ) ≤ cascadeState n m 0 v0 := by
      rw [hdeg]; simp [cascadeState, v0]
    have hfeq : fire (pathGraph n) (cascadeState n m 0) v0 = onesRange n 1 (m + 1) := by
      funext u
      unfold fire cascadeState onesRange
      rw [hdeg]
      have hadj : (pathGraph n).Adj v0 u ↔ u.val = 1 := by
        rw [pathGraph_adj]; simp [v0]; omega
      have heq_iff : (u = v0) ↔ u.val = 0 := by simp [v0, Fin.ext_iff]
      simp only [hadj, heq_iff]
      split_ifs <;> omega
    exact Plays.cons v0 hleg (hfeq ▸ Plays.nil _)
  | succ r ih =>
    intro hr
    let vr : Fin n := ⟨r + 1, by omega⟩
    have hdeg : (pathGraph n).degree vr = 2 :=
      pathGraph_degree_mid n vr (by dsimp [vr]; omega) (by dsimp [vr]; omega)
    have hleg : ((pathGraph n).degree vr : ℤ) ≤ cascadeState n m (r + 1) vr := by
      rw [hdeg]; simp [cascadeState, vr]
    have hfeq : fire (pathGraph n) (cascadeState n m (r + 1)) vr = cascadeState n m r := by
      funext u
      have hadj : (pathGraph n).Adj vr u ↔ u.val = r ∨ u.val = r + 2 := by
        rw [pathGraph_adj]; dsimp [vr]; omega
      have heq_iff : (u = vr) ↔ u.val = r + 1 := by simp [vr, Fin.ext_iff]
      simp only [fire, cascadeState, hdeg, hadj, heq_iff]
      by_cases h1 : u.val = r
      · rcases r with _ | r'
        · simp [h1]
        · have hle : 1 ≤ r' + 1 ∧ r' + 1 ≤ m + 1 := by omega
          simp [h1, hle]
      · by_cases h2 : u.val = r + 1
        · simp [h2]
        · by_cases h3 : u.val = r + 2
          · have hle : 1 ≤ r + 2 ∧ r + 2 ≤ m + 1 := by omega
            simp [h3, hle]
          · simp [h1, h2, h3]
    exact Plays.cons vr hleg (hfeq ▸ ih (by omega))

private lemma path_shift_push (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, m + 1 < n →
      Plays (pathGraph n) (onesRange n 0 m) ((m + 2).choose 2) (onesRange n 1 (m + 1)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hstart : onesRange n 0 0 = cascadeState n 0 0 := by
      funext u; unfold onesRange cascadeState
      split_ifs <;> omega
    rw [hstart]
    exact path_cascade n hn 0 hm 0 le_rfl
  | succ m ih =>
    intro hm
    let c : Fin n → ℤ := fun i => if i.val = m + 1 then 1 else 0
    have hc : ∀ i, 0 ≤ c i := fun i => by dsimp [c]; split_ifs <;> omega
    have hstart : onesRange n 0 (m + 1) = fun i => onesRange n 0 m i + c i := by
      funext u; unfold onesRange; dsimp [c]
      split_ifs <;> omega
    have hmid : (fun i => onesRange n 1 (m + 1) i + c i) = cascadeState n (m + 1) (m + 1) := by
      funext u; unfold onesRange cascadeState; dsimp [c]
      split_ifs <;> omega
    have hp1 : Plays (pathGraph n) (onesRange n 0 (m + 1)) ((m + 2).choose 2)
        (cascadeState n (m + 1) (m + 1)) := by
      rw [hstart, ← hmid]
      exact plays_add_const (ih (by omega)) hc
    have hp2 : Plays (pathGraph n) (cascadeState n (m + 1) (m + 1)) (m + 2)
        (onesRange n 1 (m + 2)) :=
      path_cascade n hn (m + 1) hm (m + 1) le_rfl
    have hcomb := plays_trans hp1 hp2
    have hch : (m + 2).choose 2 + (m + 2) = (m + 3).choose 2 := by
      have : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 := Nat.choose_succ_succ (m + 2) 1
      rw [Nat.choose_one_right] at this
      omega
    rwa [hch] at hcomb

private lemma path_mem (k : ℕ) : (k + 2).choose 3 ∈ lengths (pathGraph (k + 2)) k := by
  let n := k + 2
  have hn : 2 ≤ n := by omega
  have hind : ∀ m : ℕ, m ≤ k →
      Plays (pathGraph n)
        (fun i => if i.val = 0 then (k : ℤ) else 0)
        ((m + 2).choose 3)
        (fun i => (if i.val = 0 then ((k - m : ℕ) : ℤ) else 0) +
          if 1 ≤ i.val ∧ i.val ≤ m then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (fun i : Fin n => if i.val = 0 then (k : ℤ) else 0) =
          (fun i => (if i.val = 0 then ((k - 0 : ℕ) : ℤ) else 0) +
            if 1 ≤ i.val ∧ i.val ≤ 0 then 1 else 0) := by
        funext i; split_ifs <;> omega
      rw [heq]; exact Plays.nil _
    | succ m ih =>
      intro hm
      have hp1 := ih (by omega)
      let rem : Fin n → ℤ := fun i => if i.val = 0 then ((k - (m + 1) : ℕ) : ℤ) else 0
      have hrem : ∀ i, 0 ≤ rem i := fun i => by dsimp [rem]; split_ifs <;> omega
      have hmid_eq : (fun i : Fin n => (if i.val = 0 then ((k - m : ℕ) : ℤ) else 0) +
          if 1 ≤ i.val ∧ i.val ≤ m then 1 else 0) =
          fun i => onesRange n 0 m i + rem i := by
        funext i; unfold onesRange; dsimp [rem]
        split_ifs <;> omega
      have hend_eq : (fun i : Fin n => onesRange n 1 (m + 1) i + rem i) =
          (fun i => (if i.val = 0 then ((k - (m + 1) : ℕ) : ℤ) else 0) +
            if 1 ≤ i.val ∧ i.val ≤ m + 1 then 1 else 0) := by
        funext i; unfold onesRange; dsimp [rem]; ring
      have hp2 : Plays (pathGraph n)
          (fun i => onesRange n 0 m i + rem i)
          ((m + 2).choose 2)
          (fun i => onesRange n 1 (m + 1) i + rem i) :=
        plays_add_const (path_shift_push n hn m (by omega)) hrem
      have hcomb := plays_trans (hmid_eq ▸ hp1) (hend_eq ▸ hp2)
      have hch : (m + 2).choose 3 + (m + 2).choose 2 = (m + 3).choose 3 := by
        have : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 := Nat.choose_succ_succ (m + 2) 2
        omega
      rwa [hch] at hcomb
  refine ⟨fun i => if i.val = 0 then (k : ℤ) else 0, _, ?_, ?_, hind k le_rfl⟩
  · intro i; by_cases h0 : i.val = 0 <;> simp [h0]
  · have h0 : ∑ i : Fin n, (if i.val = 0 then (k : ℤ) else 0) =
        ∑ i : Fin n, (if i = ⟨0, by omega⟩ then (k : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : i.val = 0 ↔ i = ⟨0, by omega⟩ := by rw [Fin.ext_iff]
      split_ifs <;> tauto
    rw [h0, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]

/-! ### Section 5: Path graph upper bound l <= (k + 2).choose 3 -/

private inductive ValidPlay {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (V → ℤ) → List V → (V → ℤ) → Prop
  | nil (x) : ValidPlay G x [] x
  | cons {x y : V → ℤ} {vs : List V} (v : V) (hleg : (G.degree v : ℤ) ≤ x v)
      (tail : ValidPlay G (fire G x v) vs y) : ValidPlay G x (v :: vs) y

private lemma plays_to_validPlay {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {l : ℕ}
    (hp : Plays G x l y) : ∃ vs : List V, vs.length = l ∧ ValidPlay G x vs y := by
  induction hp with
  | nil x => exact ⟨[], rfl, ValidPlay.nil x⟩
  | cons v hleg _ ih =>
    rcases ih with ⟨vs, hlen, hvp⟩
    exact ⟨v :: vs, by simp [hlen], ValidPlay.cons v hleg hvp⟩

private lemma validPlay_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {vs : List V}
    (hp : ValidPlay G x vs y) (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ y i := by
  induction hp with
  | nil _ => exact hx
  | cons v hleg _ ih => exact ih (fire_nonneg G hx hleg)

private def lastStep {α : Type*} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0
  | a :: t, v =>
    let r := lastStep t v
    if 0 < r then r + 1 else if a = v then 1 else 0

private lemma lastStep_pos_iff {α : Type*} [DecidableEq α] (vs : List α) (v : α) :
    0 < lastStep vs v ↔ v ∈ vs := by
  induction vs with
  | nil => simp [lastStep]
  | cons a t ih =>
    simp only [lastStep, List.mem_cons]
    split_ifs with hr ha
    · have : v ∈ t := ih.mp hr; simp [this]
    · subst ha; simp
    · have : v ∉ t := fun h => hr (ih.mpr h)
      have hne : v ≠ a := fun h => ha h.symm
      simp [this, hne]

private lemma lastStep_ne_of_ne {α : Type*} [DecidableEq α] (vs : List α) {u v : α}
    (huv : u ≠ v) (hu : u ∈ vs) (hv : v ∈ vs) :
    lastStep vs u ≠ lastStep vs v := by
  induction vs with
  | nil => simp at hu
  | cons a t ih =>
    simp only [lastStep]
    by_cases hut : u ∈ t
    · have hru : 0 < lastStep t u := (lastStep_pos_iff t u).mpr hut
      by_cases hvt : v ∈ t
      · have hrv : 0 < lastStep t v := (lastStep_pos_iff t v).mpr hvt
        simp only [hru, hrv, ↓reduceIte]
        have := ih hut hvt
        omega
      · have hrv : ¬ 0 < lastStep t v := fun h => hvt ((lastStep_pos_iff t v).mp h)
        simp only [hru, hrv, ↓reduceIte]
        split_ifs <;> omega
    · have hru : ¬ 0 < lastStep t u := fun h => hut ((lastStep_pos_iff t u).mp h)
      have hua : a = u := by
        simp only [List.mem_cons] at hu
        rcases hu with rfl | h
        · rfl
        · exact absurd h hut
      by_cases hvt : v ∈ t
      · have hrv : 0 < lastStep t v := (lastStep_pos_iff t v).mpr hvt
        simp only [hru, hrv, hua, ↓reduceIte]
        omega
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | h
        · exact absurd hua.symm huv
        · exact absurd h hvt

private lemma unfired_final_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {vs : List V}
    (hp : ValidPlay G x vs y) (u : V) (hu : u ∉ vs) :
    x u + ((Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ vs)).card : ℤ) ≤ y u := by
  induction hp with
  | nil _ => simp
  | @cons a b ws v _ tail ih =>
    have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
    have huw : u ∉ ws := fun h => hu (List.mem_cons_of_mem v h)
    have hih := ih huw
    have hfu : fire G a v u = a u + (if G.Adj v u then 1 else 0) := by
      unfold fire; simp [huv]
    rw [hfu] at hih
    have hcard : ((Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ v :: ws)).card : ℤ) ≤
        ((Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ ws)).card : ℤ) +
        (if G.Adj v u then 1 else 0) := by
      by_cases hadj : G.Adj v u
      · have hsub : Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ v :: ws) ⊆
            insert v (Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ ws)) := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
            Finset.mem_insert] at hw ⊢
          rcases hw.2 with rfl | hwt
          · exact Or.inl rfl
          · exact Or.inr ⟨hw.1, hwt⟩
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_insert_le v (Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ ws))
        simp only [hadj, ↓reduceIte]
        omega
      · have heq : Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ v :: ws) =
            Finset.univ.filter (fun w => G.Adj u w ∧ w ∈ ws) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
          constructor
          · rintro ⟨hw1, rfl | hwt⟩
            · exact absurd hw1.symm hadj
            · exact ⟨hw1, hwt⟩
          · rintro ⟨hw1, hwt⟩
            exact ⟨hw1, Or.inr hwt⟩
        rw [heq]; simp [hadj]
    linarith

private lemma fired_final_ge_after_lastStep {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V → ℤ} {vs : List V}
    (hp : ValidPlay G x vs y) (hx : ∀ i, 0 ≤ x i) (u : V) (hu : u ∈ vs) :
    ((Finset.univ.filter (fun w => G.Adj u w ∧ lastStep vs u < lastStep vs w)).card : ℤ) ≤ y u := by
  induction hp with
  | nil _ => simp at hu
  | @cons a b ws v hleg tail ih =>
    have hx' := fire_nonneg G hx hleg
    by_cases hut : u ∈ ws
    · have hru : 0 < lastStep ws u := (lastStep_pos_iff ws u).mpr hut
      have hfilt : Finset.univ.filter (fun w => G.Adj u w ∧ lastStep (v :: ws) u < lastStep (v :: ws) w) =
          Finset.univ.filter (fun w => G.Adj u w ∧ lastStep ws u < lastStep ws w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastStep, hru, ↓reduceIte]
        by_cases hrw : 0 < lastStep ws w
        · simp only [hrw, ↓reduceIte]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        · simp only [hrw, ↓reduceIte]
          split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> omega
      rw [hfilt]
      exact ih hx' hut
    · have hvu : v = u := by
        simp only [List.mem_cons] at hu
        rcases hu with rfl | h
        · rfl
        · exact absurd h hut
      subst hvu
      have hru : ¬ 0 < lastStep ws v := fun h => hut ((lastStep_pos_iff ws v).mp h)
      have hfilt : Finset.univ.filter (fun w => G.Adj v w ∧ lastStep (v :: ws) v < lastStep (v :: ws) w) =
          Finset.univ.filter (fun w => G.Adj v w ∧ w ∈ ws) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastStep, hru, ↓reduceIte]
        constructor
        · intro ⟨hw1, hw2⟩
          refine ⟨hw1, ?_⟩
          by_contra hwt
          have hrw : ¬ 0 < lastStep ws w := fun h => hwt ((lastStep_pos_iff ws w).mp h)
          simp only [hrw, ↓reduceIte] at hw2
          split_ifs at hw2 <;> omega
        · intro ⟨hw1, hwt⟩
          have hrw : 0 < lastStep ws w := (lastStep_pos_iff ws w).mpr hwt
          simp only [hrw, ↓reduceIte]
          exact ⟨hw1, by omega⟩
      rw [hfilt]
      have hge := unfired_final_ge tail v hut
      linarith [hx' v]

private lemma path_interval_final_sum_ge {n : ℕ} {x y : Fin n → ℤ} {vs : List (Fin n)}
    (hp : ValidPlay (pathGraph n) x vs y) (hx : ∀ i, 0 ≤ x i)
    (L R : ℕ) (hLR : L ≤ R) (hRn : R < n)
    (hmem : ∀ i : Fin n, L ≤ i.val → i.val ≤ R → i ∈ vs) :
    ((R - L : ℕ) : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), y i := by
  let leftBit (i : Fin n) : ℤ :=
    if h : L < i.val ∧ i.val ≤ R then
      if lastStep vs i < lastStep vs ⟨i.val - 1, by omega⟩ then 1 else 0
    else 0
  let rightBit (i : Fin n) : ℤ :=
    if h : L ≤ i.val ∧ i.val < R then
      if lastStep vs i < lastStep vs ⟨i.val + 1, by omega⟩ then 1 else 0
    else 0
  have hterm : ∀ i : Fin n, L ≤ i.val → i.val ≤ R → leftBit i + rightBit i ≤ y i := by
    intro i hiL hiR
    have hge := fired_final_ge_after_lastStep hp hx i (hmem i hiL hiR)
    set S := Finset.univ.filter (fun w : Fin n => (pathGraph n).Adj i w ∧ lastStep vs i < lastStep vs w)
    have hadj_prev : ∀ h : 0 < i.val, (pathGraph n).Adj i ⟨i.val - 1, by omega⟩ := fun h => by
      rw [pathGraph_adj]; right; change i.val - 1 + 1 = i.val; omega
    have hadj_next : ∀ h : i.val + 1 < n, (pathGraph n).Adj i ⟨i.val + 1, h⟩ := fun h => by
      rw [pathGraph_adj]; left; rfl
    dsimp [leftBit, rightBit]
    by_cases hL : L < i.val
    · by_cases hR : i.val < R
      · have h1c : L < i.val ∧ i.val ≤ R := ⟨hL, hiR⟩
        have h2c : L ≤ i.val ∧ i.val < R := ⟨hiL, hR⟩
        rw [dif_pos h1c, dif_pos h2c]
        split_ifs with hlt1 hlt2 hlt3
        · have hm1 : (⟨i.val - 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_prev (by omega), hlt1⟩
          have hm2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_next (by omega), hlt2⟩
          have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2le : 2 ≤ S.card := by
            have hsub : ({⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin n)) ⊆ S := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at hc
          omega
        · have hm1 : (⟨i.val - 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_prev (by omega), hlt1⟩
          have h1le : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, hm1⟩
          omega
        · have hm2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_next (by omega), hlt3⟩
          have h1le : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, hm2⟩
          omega
        · linarith [validPlay_nonneg hp hx i]
      · have h1c : L < i.val ∧ i.val ≤ R := ⟨hL, hiR⟩
        have h2c : ¬ (L ≤ i.val ∧ i.val < R) := by omega
        rw [dif_pos h1c, dif_neg h2c, add_zero]
        split_ifs with hlt1
        · have hm1 : (⟨i.val - 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_prev (by omega), hlt1⟩
          have h1le : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, hm1⟩
          omega
        · exact validPlay_nonneg hp hx i
    · have h1c : ¬ (L < i.val ∧ i.val ≤ R) := by omega
      rw [dif_neg h1c, zero_add]
      by_cases hR : i.val < R
      · have h2c : L ≤ i.val ∧ i.val < R := ⟨hiL, hR⟩
        rw [dif_pos h2c]
        split_ifs with hlt2
        · have hm2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hadj_next (by omega), hlt2⟩
          have h1le : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, hm2⟩
          omega
        · exact validPlay_nonneg hp hx i
      · have h2c : ¬ (L ≤ i.val ∧ i.val < R) := by omega
        rw [dif_neg h2c]
        exact validPlay_nonneg hp hx i
  set I := Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R)
  have hsum_le : ∑ i ∈ I, (leftBit i + rightBit i) ≤ ∑ i ∈ I, y i := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hterm i hi.1 hi.2
  have hleft_eq : ∑ i ∈ I, leftBit i =
      ∑ j ∈ Finset.Ico L R,
        (if h : j + 1 < n then if lastStep vs ⟨j + 1, h⟩ < lastStep vs ⟨j, by omega⟩ then (1 : ℤ) else 0 else 0) := by
    have hsub : I.filter (fun i : Fin n => L < i.val) ⊆ I := Finset.filter_subset _ _
    have hzero : ∀ i ∈ I, i ∉ I.filter (fun i : Fin n => L < i.val) → leftBit i = 0 := by
      intro i hi hni
      simp only [Finset.mem_filter, hi, true_and] at hni
      dsimp [leftBit]; have : ¬ (L < i.val ∧ i.val ≤ R) := by omega
      simp [this]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_bij (fun i _ => i.val - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      ext; omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨⟨j + 1, by omega⟩, ?_, by simp⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp [leftBit]
      have h1 : L < i.val ∧ i.val ≤ R := ⟨hi.2, hi.1.2⟩
      have h2 : i.val - 1 + 1 < n := by omega
      rw [dif_pos h1, dif_pos h2]
      have hi_eq : i = ⟨i.val - 1 + 1, h2⟩ := by ext; dsimp; omega
      exact if_congr (by rw [← hi_eq]) rfl rfl
  have hright_eq : ∑ i ∈ I, rightBit i =
      ∑ j ∈ Finset.Ico L R,
        (if h : j + 1 < n then if lastStep vs ⟨j, by omega⟩ < lastStep vs ⟨j + 1, h⟩ then (1 : ℤ) else 0 else 0) := by
    have hsub : I.filter (fun i : Fin n => i.val < R) ⊆ I := Finset.filter_subset _ _
    have hzero : ∀ i ∈ I, i ∉ I.filter (fun i : Fin n => i.val < R) → rightBit i = 0 := by
      intro i hi hni
      simp only [Finset.mem_filter, hi, true_and] at hni
      dsimp [rightBit]; have : ¬ (L ≤ i.val ∧ i.val < R) := by omega
      simp [this]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; omega
    · intro i1 _ i2 _ h; ext; exact h
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp [rightBit]
      have h1 : L ≤ i.val ∧ i.val < R := ⟨hi.1.1, hi.2⟩
      have h2 : i.val + 1 < n := by omega
      rw [dif_pos h1, dif_pos h2]
  have heq_edges : ∑ _j ∈ Finset.Ico L R, (1 : ℤ) = ∑ i ∈ I, (leftBit i + rightBit i) := by
    rw [Finset.sum_add_distrib, hleft_eq, hright_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hjn : j + 1 < n := by omega
    simp only [hjn, ↓reduceDIte]
    have hne : lastStep vs ⟨j, by omega⟩ ≠ lastStep vs ⟨j + 1, hjn⟩ :=
      lastStep_ne_of_ne vs (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (hmem ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega))
        (hmem ⟨j + 1, hjn⟩ (by dsimp; omega) (by dsimp; omega))
    split_ifs <;> omega
  have hIco : ∑ _j ∈ Finset.Ico L R, (1 : ℤ) = ((R - L : ℕ) : ℤ) := by
    simp [Nat.card_Ico]
  linarith

private lemma path_exists_unfired {k : ℕ} {x y : Fin (k + 2) → ℤ} {vs : List (Fin (k + 2))}
    (hp : ValidPlay (pathGraph (k + 2)) x vs y) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = (k : ℤ)) :
    ∃ u : Fin (k + 2), u ∉ vs := by
  by_contra hall
  have hall' : ∀ i : Fin (k + 2), i ∈ vs := by
    intro i; by_contra hi; exact hall ⟨i, hi⟩
  have hge := path_interval_final_sum_ge hp hx 0 (k + 1) (by omega) (by omega) (fun i _ _ => hall' i)
  have hfilt : Finset.univ.filter (fun i : Fin (k + 2) => 0 ≤ i.val ∧ i.val ≤ k + 1) = Finset.univ := by
    ext i; simp; omega
  rw [hfilt] at hge
  have hys : ∑ i, y i = (k : ℤ) := by
    have : ∀ {a b : Fin (k + 2) → ℤ} {ws : List (Fin (k + 2))},
        ValidPlay (pathGraph (k + 2)) a ws b → ∑ i, b i = ∑ i, a i := by
      intro a b ws h
      induction h with
      | nil _ => rfl
      | cons v _ _ ih => rw [ih, fire_sum]
    rw [this hp, hsum]
  omega

private lemma path_prefix_balance {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → ℤ} {vs : List (Fin n)}
    (hp : ValidPlay (pathGraph n) x vs y)
    (L j : ℕ) (hLj : L ≤ j) (hjn : j + 1 < n)
    (hL_unfired : L = 0 ∨ (∃ h : 0 < L, (⟨L - 1, by omega⟩ : Fin n) ∉ vs)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ j), y i) +
      (if 0 < L then (vs.count ⟨L, by omega⟩ : ℤ) else 0) +
      (vs.count ⟨j, by omega⟩ : ℤ) =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ j), x i) +
      (vs.count ⟨j + 1, by omega⟩ : ℤ) := by
  induction hp with
  | nil _ => simp
  | @cons a b ws v _ tail ih =>
    have hL_tail : L = 0 ∨ (∃ h : 0 < L, (⟨L - 1, by omega⟩ : Fin n) ∉ ws) := by
      rcases hL_unfired with rfl | ⟨hpos, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, fun hm => h (List.mem_cons_of_mem v hm)⟩
    have hih := ih hL_tail
    set S := Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ j)
    have hfire_S : (∑ i ∈ S, fire (pathGraph n) a v i) =
        (∑ i ∈ S, a i) -
        (if 0 < L ∧ v.val = L then (1 : ℤ) else 0) -
        (if v.val = j then (1 : ℤ) else 0) +
        (if v.val = j + 1 then (1 : ℤ) else 0) := by
      unfold fire
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsub_term : ∑ i ∈ S, (if i = v then ((pathGraph n).degree v : ℤ) else 0) =
          if L ≤ v.val ∧ v.val ≤ j then ((pathGraph n).degree v : ℤ) else 0 := by
        rw [Finset.sum_ite_eq']
        simp [S]
      have hadd_term : ∑ i ∈ S, (if (pathGraph n).Adj v i then (1 : ℤ) else 0) =
          (if 0 < v.val ∧ L ≤ v.val - 1 ∧ v.val - 1 ≤ j then 1 else 0) +
          (if v.val + 1 < n ∧ L ≤ v.val + 1 ∧ v.val + 1 ≤ j then 1 else 0) := by
        have hfilt : S.filter (fun i => (pathGraph n).Adj v i) =
            (if h1 : 0 < v.val ∧ L ≤ v.val - 1 ∧ v.val - 1 ≤ j then {⟨v.val - 1, by omega⟩} else ∅) ∪
            (if h2 : v.val + 1 < n ∧ L ≤ v.val + 1 ∧ v.val + 1 ≤ j then {⟨v.val + 1, by omega⟩} else ∅) := by
          ext i
          simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, pathGraph_adj,
            Finset.mem_union]
          split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega
        rw [Finset.sum_boole, hfilt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs <;> simp [Fin.ext_iff]
      rw [hsub_term, hadd_term]
      have hv_not_Lm1 : L = 0 ∨ v.val ≠ L - 1 := by
        rcases hL_unfired with rfl | ⟨_, h⟩
        · exact Or.inl rfl
        · right; intro heq
          apply h
          have : (⟨L - 1, by omega⟩ : Fin n) = v := by ext; exact heq.symm
          rw [this]; exact List.mem_cons_self
      by_cases hv0 : v.val = 0
      · have hd : (pathGraph n).degree v = 1 := by
          have : v = ⟨0, by omega⟩ := by ext; exact hv0
          rw [this]; exact pathGraph_degree_zero n hn
        rw [hd]; split_ifs <;> omega
      · by_cases hvn : v.val = n - 1
        · have hd : (pathGraph n).degree v = 1 := by
            have : v = ⟨n - 1, by omega⟩ := by ext; exact hvn
            rw [this]; exact pathGraph_degree_last n hn
          rw [hd]; split_ifs <;> omega
        · have hd : (pathGraph n).degree v = 2 :=
            pathGraph_degree_mid n v (by omega) (by omega)
          rw [hd]; split_ifs <;> omega
    rw [hfire_S] at hih
    simp only [List.count_cons, beq_iff_eq, Fin.ext_iff]
    split_ifs at hih ⊢ <;> omega

private lemma choose3_superadd (a b : ℕ) :
    (a + 2).choose 3 + (b + 2).choose 3 ≤ (a + b + 2).choose 3 := by
  have h1 : ∀ m : ℕ, 6 * (m + 2).choose 3 = m * (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hc : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
        Nat.choose_succ_succ (m + 2) 2
      have h2 : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
        rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, Nat.mul_comm]
        have hev : 2 ∣ (m + 2) * (m + 1) := by
          rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self (m + 1)).two_dvd
        have hdiv := Nat.div_mul_cancel hev
        linarith
      nlinarith
  have ha := h1 a
  have hb := h1 b
  have hab := h1 (a + b)
  have hpoly : a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) ≤ (a + b) * (a + b + 1) * (a + b + 2) := by
    have heq : (a + b) * (a + b + 1) * (a + b + 2) =
        a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + 3 * a * b * (a + b + 2) := by ring
    omega
  omega

private lemma sum_interval_counts_le_choose3_right {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → ℤ} {vs : List (Fin n)}
    (hp : ValidPlay (pathGraph n) x vs y) (hx : ∀ i, 0 ≤ x i)
    (L R : ℕ) (hLR : L ≤ R) (hRn : R + 1 < n)
    (hmem : ∀ i : Fin n, L ≤ i.val → i.val ≤ R → i ∈ vs)
    (hL_unfired : L = 0 ∨ (∃ h : 0 < L, (⟨L - 1, by omega⟩ : Fin n) ∉ vs))
    (hR_unfired : (⟨R + 1, hRn⟩ : Fin n) ∉ vs) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), vs.count i ≤
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), x i).toNat + 2).choose 3 := by
  set I := Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R)
  set kI : ℕ := (∑ i ∈ I, x i).toNat
  have hkI_eq : (kI : ℤ) = ∑ i ∈ I, x i :=
    Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => hx i)
  have hdiff : ∀ (j : ℕ) (_ : L ≤ j) (hjR : j ≤ R),
      (vs.count ⟨j, by omega⟩ : ℤ) - (vs.count ⟨j + 1, by omega⟩ : ℤ) ≤ (kI : ℤ) - ((j - L : ℕ) : ℤ) := by
    intro j hjL hjR
    have hbal := path_prefix_balance hn hp L j hjL (by omega) hL_unfired
    have hyge := path_interval_final_sum_ge hp hx L j hjL (by omega) (fun i h1 h2 => hmem i h1 (by omega))
    have hxle : ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ j), x i ≤ (kI : ℤ) := by
      rw [hkI_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hx i)
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hLnn : (0 : ℤ) ≤ if 0 < L then (vs.count ⟨L, by omega⟩ : ℤ) else 0 := by
      split_ifs <;> omega
    linarith
  have hR_zero : vs.count ⟨R + 1, hRn⟩ = 0 := List.count_eq_zero.mpr hR_unfired
  have hRL_lt : R - L < kI := by
    have h1 := hdiff R hLR le_rfl
    have hpos : 0 < vs.count ⟨R, by omega⟩ := List.count_pos_iff.mpr (hmem ⟨R, by omega⟩ hLR le_rfl)
    rw [hR_zero] at h1
    omega
  have hci : ∀ d : ℕ, d ≤ R - L →
      vs.count ⟨R - d, by omega⟩ ≤ (kI + 1 - (R - d - L)).choose 2 := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 := hdiff R hLR le_rfl
      rw [hR_zero] at h1
      have hle : vs.count ⟨R, by omega⟩ ≤ kI - (R - L) := by omega
      have h2 : kI - (R - L) ≤ (kI + 1 - (R - L)).choose 2 := by
        set t := kI - (R - L)
        have ht : 1 ≤ t := by omega
        have heq : kI + 1 - (R - L) = t + 1 := by omega
        rw [heq]
        have hch : 2 * (t + 1).choose 2 = t * (t + 1) := by
          rw [Nat.choose_two_right, show t + 1 - 1 = t by omega, Nat.mul_comm]
          have hev : 2 ∣ (t + 1) * t := by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self t).two_dvd
          have hdiv := Nat.div_mul_cancel hev
          linarith
        nlinarith
      simpa using hle.trans h2
    | succ d ih =>
      intro hd
      have h1 := hdiff (R - (d + 1)) (by omega) (by omega)
      have hprev := ih (by omega)
      have hidx : (⟨R - (d + 1) + 1, by omega⟩ : Fin n) = ⟨R - d, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at h1
      have hstep : vs.count ⟨R - (d + 1), by omega⟩ ≤ vs.count ⟨R - d, by omega⟩ + (kI - (R - (d + 1) - L)) := by
        omega
      have hch : (kI + 1 - (R - d - L)).choose 2 + (kI - (R - (d + 1) - L)) =
          (kI + 1 - (R - (d + 1) - L)).choose 2 := by
        set t := kI - (R - (d + 1) - L)
        have h1' : kI + 1 - (R - d - L) = t := by omega
        have h2' : kI + 1 - (R - (d + 1) - L) = t + 1 := by omega
        have h3' : (t + 1).choose 2 = t.choose 1 + t.choose 2 := Nat.choose_succ_succ t 1
        rw [Nat.choose_one_right] at h3'
        rw [h1', h2']; omega
      omega
  have hsum_eq : ∑ i ∈ I, vs.count i =
      ∑ t ∈ Finset.range (R - L + 1), if h : L + t < n then vs.count ⟨L + t, h⟩ else 0 := by
    refine Finset.sum_bij (fun i _ => i.val - L) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 h
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      ext; omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨⟨L + t, by omega⟩, ?_, by dsimp; omega⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : L + (i.val - L) < n := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  rw [hsum_eq]
  have hle1 : ∑ t ∈ Finset.range (R - L + 1), (if h : L + t < n then vs.count ⟨L + t, h⟩ else 0) ≤
      ∑ t ∈ Finset.range (R - L + 1), (kI + 1 - t).choose 2 := by
    refine Finset.sum_le_sum fun t ht => ?_
    simp only [Finset.mem_range] at ht
    have hlt : L + t < n := by omega
    simp only [hlt, ↓reduceDIte]
    have h := hci (R - (L + t)) (by omega)
    have heq1 : (⟨R - (R - (L + t)), by omega⟩ : Fin n) = ⟨L + t, hlt⟩ := by
      ext; dsimp; omega
    have heq2 : R - (R - (L + t)) - L = t := by omega
    rw [heq1, heq2] at h
    exact h
  have hle2 : ∑ t ∈ Finset.range (R - L + 1), (kI + 1 - t).choose 2 ≤
      ∑ t ∈ Finset.range kI, (kI + 1 - t).choose 2 := by
    have hsub : R - L + 1 ≤ kI := by omega
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hsub)
  have hsum_ch : ∀ m : ℕ, ∑ t ∈ Finset.range m, (m + 1 - t).choose 2 = (m + 2).choose 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have heq_sub : ∑ k ∈ Finset.range m, (m + 1 + 1 - (k + 1)).choose 2 =
          ∑ k ∈ Finset.range m, (m + 1 - k).choose 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1; omega
      rw [heq_sub, ih, Nat.add_comm]
      exact (Nat.choose_succ_succ (m + 2) 2).symm
  exact (hle1.trans hle2).trans (hsum_ch kI).le

private lemma validPlay_rev {n : ℕ} {x y : Fin n → ℤ} {vs : List (Fin n)}
    (hp : ValidPlay (pathGraph n) x vs y) :
    ValidPlay (pathGraph n) (x ∘ Fin.rev) (vs.map Fin.rev) (y ∘ Fin.rev) := by
  have hadj_rev : ∀ a b : Fin n, (pathGraph n).Adj a.rev b.rev ↔ (pathGraph n).Adj a b := by
    intro a b
    simp only [pathGraph_adj, Fin.val_rev]
    omega
  have hdeg_rev : ∀ a : Fin n, (pathGraph n).degree a.rev = (pathGraph n).degree a := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.rev) ?_ ?_ ?_
    · intro w hw; simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
      rwa [← hadj_rev, Fin.rev_rev]
    · intro w1 _ w2 _ h; exact Fin.rev_injective h
    · intro w hw; exact ⟨w.rev, by simp only [SimpleGraph.mem_neighborFinset] at hw ⊢; rwa [hadj_rev], Fin.rev_rev w⟩
  induction hp with
  | nil a => exact ValidPlay.nil (a ∘ Fin.rev)
  | @cons a b ws v hleg tail ih =>
    have hleg' : ((pathGraph n).degree v.rev : ℤ) ≤ (a ∘ Fin.rev) v.rev := by
      rw [hdeg_rev]; simpa using hleg
    have hfeq : fire (pathGraph n) (a ∘ Fin.rev) v.rev = fire (pathGraph n) a v ∘ Fin.rev := by
      funext u
      unfold fire
      simp only [Function.comp_apply, hdeg_rev]
      have hiff : (u = v.rev) ↔ (u.rev = v) := by
        constructor <;> intro h <;> [rw [h, Fin.rev_rev]; rw [← h, Fin.rev_rev]]
      have hadj2 : (pathGraph n).Adj v.rev u ↔ (pathGraph n).Adj v u.rev := by
        rw [← hadj_rev, Fin.rev_rev]
      simp [hiff, hadj2]
    exact ValidPlay.cons v.rev hleg' (hfeq ▸ ih)

private lemma sum_interval_counts_le_choose3 {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → ℤ} {vs : List (Fin n)}
    (hp : ValidPlay (pathGraph n) x vs y) (hx : ∀ i, 0 ≤ x i)
    (L R : ℕ) (hLR : L ≤ R) (hRn : R < n)
    (hmem : ∀ i : Fin n, L ≤ i.val → i.val ≤ R → i ∈ vs)
    (hL_unfired : L = 0 ∨ (∃ h : 0 < L, (⟨L - 1, by omega⟩ : Fin n) ∉ vs))
    (hR_unfired : R + 1 = n ∨ (∃ h : R + 1 < n, (⟨R + 1, h⟩ : Fin n) ∉ vs))
    (hnot_all : ¬ (L = 0 ∧ R + 1 = n)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), vs.count i ≤
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), x i).toNat + 2).choose 3 := by
  by_cases hRlt : R + 1 < n
  · have hRu : (⟨R + 1, hRlt⟩ : Fin n) ∉ vs := by
      rcases hR_unfired with h | ⟨_, h⟩
      · omega
      · exact h
    exact sum_interval_counts_le_choose3_right hn hp hx L R hLR hRlt hmem hL_unfired hRu
  · have hReq : R + 1 = n := by omega
    have hLpos : 0 < L := by omega
    have hLu : (⟨L - 1, by omega⟩ : Fin n) ∉ vs := by
      rcases hL_unfired with h | ⟨_, h⟩
      · omega
      · exact h
    have hrev := validPlay_rev hp
    have hbound := sum_interval_counts_le_choose3_right hn hrev (fun i => hx i.rev)
      0 (n - 1 - L) (by omega) (by omega)
      (fun i _ hi => by
        rw [List.mem_map]
        refine ⟨i.rev, hmem i.rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega), Fin.rev_rev i⟩)
      (Or.inl rfl)
      (by
        rw [List.mem_map]; rintro ⟨w, hw, heq⟩
        have hval : (w.rev).val = n - 1 - L + 1 := congrArg Fin.val heq
        rw [Fin.val_rev] at hval
        have hw' : w = ⟨L - 1, by omega⟩ := by ext; dsimp; omega
        exact hLu (hw' ▸ hw))
    have heq_cnt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), vs.count i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val ≤ n - 1 - L), (vs.map Fin.rev).count i := by
      refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢; omega
      · intro i1 _ i2 _ h; exact Fin.rev_injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.rev, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega, Fin.rev_rev j⟩
      · intro i _
        rw [List.count_map_of_injective vs Fin.rev Fin.rev_injective i]
    have heq_x : ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ R), x i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val ≤ n - 1 - L), (x ∘ Fin.rev) i := by
      refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢; omega
      · intro i1 _ i2 _ h; exact Fin.rev_injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.rev, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega, Fin.rev_rev j⟩
      · intro i _; simp
    rw [heq_cnt, heq_x]
    exact hbound

private lemma path_upper (k : ℕ) :
    ∀ l ∈ lengths (pathGraph (k + 2)) k, l ≤ (k + 2).choose 3 := by
  rintro l ⟨x, y, hx, hsum, hp⟩
  rcases plays_to_validPlay hp with ⟨vs, hlen, hvp⟩
  obtain ⟨u0, hu0⟩ := path_exists_unfired hvp hx hsum
  let n := k + 2
  have hn : 2 ≤ n := by omega
  have hprefix : ∀ m : ℕ, m ≤ n → (∀ h : m < n, (⟨m, h⟩ : Fin n) ∉ vs) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), vs.count i ≤
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), x i).toNat + 2).choose 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmn hmunf
      cases m with
      | zero => simp
      | succ m =>
        by_cases hm_in : (⟨m, by omega⟩ : Fin n) ∈ vs
        · have hclean : ∀ t : ℕ, t ≤ m → (∀ i : Fin n, t ≤ i.val → i.val ≤ m → i ∈ vs) →
              ∃ L : ℕ, L ≤ t ∧ (∀ i : Fin n, L ≤ i.val → i.val ≤ m → i ∈ vs) ∧
                (L = 0 ∨ (∃ h : 0 < L, ∀ hLn : L - 1 < n, (⟨L - 1, hLn⟩ : Fin n) ∉ vs)) := by
            intro t
            induction t with
            | zero => intro _ hall; exact ⟨0, le_rfl, hall, Or.inl rfl⟩
            | succ t iht =>
              intro htm hall
              by_cases hpt : (⟨t, by omega⟩ : Fin n) ∈ vs
              · obtain ⟨L, hLt, h1, h2⟩ := iht (by omega) fun i hi1 hi2 => by
                  by_cases hiteq : i.val = t
                  · have : i = ⟨t, by omega⟩ := by ext; exact hiteq
                    rwa [this]
                  · exact hall i (by omega) hi2
                exact ⟨L, by omega, h1, h2⟩
              · exact ⟨t + 1, le_rfl, hall, Or.inr ⟨by omega, fun _ => by simpa using hpt⟩⟩
          have hex := hclean m le_rfl fun i hi1 hi2 => by
            have : i = ⟨m, by omega⟩ := by ext; dsimp; omega
            rwa [this]
          rcases hex with ⟨L, hLm, hLmem, hLunf0⟩
          have hLunf : L = 0 ∨ (∃ h : 0 < L, (⟨L - 1, by omega⟩ : Fin n) ∉ vs) := by
            rcases hLunf0 with rfl | ⟨hpos, hnot⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hpos, hnot (by omega)⟩
          have hnot_all : ¬ (L = 0 ∧ m + 1 = n) := by
            rintro ⟨rfl, hmeq⟩
            exact hu0 (hLmem u0 (by omega) (by omega))
          have hR_unf : m + 1 = n ∨ (∃ h : m + 1 < n, (⟨m + 1, h⟩ : Fin n) ∉ vs) := by
            by_cases hlt : m + 1 < n
            · exact Or.inr ⟨hlt, hmunf hlt⟩
            · exact Or.inl (by omega)
          have hI_bound := sum_interval_counts_le_choose3 hn hvp hx L m hLm (by omega) hLmem hLunf hR_unf hnot_all
          have hsplit_set : Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
              Finset.univ.filter (fun i : Fin n => i.val < L) ∪
              Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ m) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
          have hdisj : Disjoint
              (Finset.univ.filter (fun i : Fin n => i.val < L))
              (Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ m)) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          rw [hsplit_set, Finset.sum_union hdisj, Finset.sum_union hdisj]
          by_cases hL0 : L = 0
          · subst hL0; simp at hI_bound ⊢; exact hI_bound
          · have hLm1_lt : L - 1 < n := by omega
            have hLm1_unf : (⟨L - 1, hLm1_lt⟩ : Fin n) ∉ vs := by
              rcases hLunf with h | ⟨_, h⟩
              · exact absurd h hL0
              · exact h
            have hpre := ih (L - 1) (by omega) (by omega) (fun _ => hLm1_unf)
            have hcnt_Lm1 : vs.count ⟨L - 1, hLm1_lt⟩ = 0 := List.count_eq_zero.mpr hLm1_unf
            have hpre_L : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L), vs.count i ≤
                ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L), x i).toNat + 2).choose 3 := by
              have hsp : Finset.univ.filter (fun i : Fin n => i.val < L) =
                  insert ⟨L - 1, hLm1_lt⟩ (Finset.univ.filter (fun i : Fin n => i.val < L - 1)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              have hnotm : (⟨L - 1, hLm1_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < L - 1) := by
                simp
              rw [hsp, Finset.sum_insert hnotm, hcnt_Lm1, zero_add]
              refine hpre.trans (Nat.choose_le_choose 3 ?_)
              have hxle : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L - 1), x i ≤
                  ∑ i ∈ insert ⟨L - 1, hLm1_lt⟩ (Finset.univ.filter (fun i : Fin n => i.val < L - 1)), x i := by
                rw [Finset.sum_insert hnotm]; linarith [hx ⟨L - 1, hLm1_lt⟩]
              omega
            set s1 := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L), x i
            set s2 := ∑ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val ∧ i.val ≤ m), x i
            have hs1 : 0 ≤ s1 := Finset.sum_nonneg fun i _ => hx i
            have hs2 : 0 ≤ s2 := Finset.sum_nonneg fun i _ => hx i
            have htoNat : (s1 + s2).toNat = s1.toNat + s2.toNat := by omega
            rw [htoNat]
            exact (Nat.add_le_add hpre_L hI_bound).trans (choose3_superadd s1.toNat s2.toNat)
        · have hpre := ih m (by omega) (by omega) (fun _ => hm_in)
          have hcnt_m : vs.count ⟨m, by omega⟩ = 0 := List.count_eq_zero.mpr hm_in
          have hsp : Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnotm : (⟨m, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < m) := by simp
          rw [hsp, Finset.sum_insert hnotm, hcnt_m, zero_add]
          refine hpre.trans (Nat.choose_le_choose 3 ?_)
          have hxle : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), x i ≤
              ∑ i ∈ insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)), x i := by
            rw [Finset.sum_insert hnotm]; linarith [hx ⟨m, by omega⟩]
          omega
  have hall := hprefix n le_rfl (fun h => absurd h (lt_irrefl n))
  have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hfilt, hsum] at hall
  have hlen_eq : ∑ i : Fin n, vs.count i = vs.length := by
    clear hall hprefix hvp hp hsum hx hu0 hlen
    induction vs with
    | nil => simp
    | cons a t ih =>
      simp only [List.count_cons, List.length_cons, beq_iff_eq]
      rw [Finset.sum_add_distrib, ih]
      have : ∑ i : Fin n, (if a = i then 1 else 0) = 1 := by simp
      omega
  rw [hlen_eq, hlen] at hall
  simpa using hall

theorem main_proof : ∀ k : ℕ,
    let P := SimpleGraph.pathGraph (k + 2)
    let S := SimpleGraph.starGraph (0 : Fin (k + 2))
    criticalOrder P = 1 ∧ criticalOrder S = 1 ∧
      IsGreatest (lengths P k) ((k + 2).choose 3) ∧ IsGreatest (lengths S k) k := by
  intro k
  refine ⟨criticalOrder_eq_one_of_isTree (isTree_pathGraph (k + 1)),
    criticalOrder_eq_one_of_isTree (isTree_starGraph (0 : Fin (k + 2))),
    ⟨path_mem k, path_upper k⟩,
    ⟨star_mem k, star_upper k⟩⟩

end OMA.P178545

theorem OMA.solution : type_of% @OMA.S_mo_178545.main :=
  OMA.P178545.main_proof
