import OMAStatements.S_mo_259536

open OMA.S_mo_259536

namespace MO259536Proof

private lemma sq_eq_zero_of_grade_one {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A)
    (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    {x : A} (hx : x ∈ grade 1) : x * x = 0 := by
  have h1 : x * x = -(x * x) := by
    have := hcomm 1 1 x x hx hx
    simpa using this
  have h2 : (2 : k) • (x * x) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma wordDegree_cons {m : ℕ} (weight : Fin m → Fin 2) (i : Fin m) (tl : List (Fin m)) :
    wordDegree weight (i :: tl) = (weight i : ℕ) + wordDegree weight tl := by
  unfold wordDegree
  have hfin : (weight i : ℕ) = 0 ∨ (weight i : ℕ) = 1 := by omega
  rcases hfin with h0 | h1
  · have hne : (weight i == 1) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have : (weight i : ℕ) = 1 := congrArg Fin.val heq
      omega
    simp [hne, h0]
  · have heq : (weight i == 1) = true := by
      rw [beq_iff_eq]
      exact Fin.ext h1
    simp [heq, h1, add_comm]

private lemma word_prod_mem_grade {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) [GradedAlgebra grade]
    {m : ℕ} (weight : Fin m → Fin 2) (gen : Fin m → A)
    (hgen : ∀ i, gen i ∈ grade (weight i : ℕ)) :
    ∀ w : List (Fin m), (w.map gen).prod ∈ grade (wordDegree weight w)
  | [] => by
    simp only [List.map_nil, List.prod_nil, wordDegree, List.filter_nil, List.length_nil]
    exact SetLike.GradedOne.one_mem
  | i :: tl => by
    rw [List.map_cons, List.prod_cons, wordDegree_cons]
    exact SetLike.GradedMul.mul_mem (hgen i) (word_prod_mem_grade grade weight gen hgen tl)

private lemma mul_word_eq_zero_of_mem {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A)
    (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    {m : ℕ} (weight : Fin m → Fin 2) (gen : Fin m → A)
    (hgen : ∀ i, gen i ∈ grade (weight i : ℕ))
    {i : Fin m} (hwi : (weight i : ℕ) = 1) :
    ∀ w : List (Fin m), i ∈ w → gen i * (w.map gen).prod = 0
  | [], hi => absurd hi (List.not_mem_nil)
  | j :: tl, hi => by
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hitl
    · rw [← mul_assoc]
      have hsq : gen i * gen i = 0 :=
        sq_eq_zero_of_grade_one grade hcomm (hwi ▸ hgen i)
      rw [hsq, zero_mul]
    · have hswap : gen i * gen j = (-1 : k) ^ (1 * (weight j : ℕ)) • (gen j * gen i) :=
        hcomm 1 (weight j : ℕ) (gen i) (gen j) (hwi ▸ hgen i) (hgen j)
      rw [← mul_assoc, hswap, smul_mul_assoc, mul_assoc,
        mul_word_eq_zero_of_mem grade hcomm weight gen hgen hwi tl hitl, mul_zero, smul_zero]

private lemma word_prod_eq_zero_of_not_nodup {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A)
    (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    {m : ℕ} (weight : Fin m → Fin 2) (gen : Fin m → A)
    (hgen : ∀ i, gen i ∈ grade (weight i : ℕ)) :
    ∀ w : List (Fin m), ¬ (w.filter fun i => weight i == 1).Nodup → (w.map gen).prod = 0
  | [], hnd => absurd List.nodup_nil hnd
  | j :: tl, hnd => by
    rw [List.map_cons, List.prod_cons]
    by_cases hwj : (weight j == 1) = true
    · simp only [List.filter_cons, hwj, ↓reduceIte, List.nodup_cons] at hnd
      have hwj1 : (weight j : ℕ) = 1 := congrArg Fin.val (beq_iff_eq.mp hwj)
      by_cases hmem : j ∈ tl.filter (fun i => weight i == 1)
      · exact mul_word_eq_zero_of_mem grade hcomm weight gen hgen hwj1 tl (List.mem_of_mem_filter hmem)
      · have hnd_tl : ¬ (tl.filter fun i => weight i == 1).Nodup := fun h => hnd ⟨hmem, h⟩
        rw [word_prod_eq_zero_of_not_nodup grade hcomm weight gen hgen tl hnd_tl, mul_zero]
    · have hwjf : (weight j == 1) = false := Bool.eq_false_iff.mpr hwj
      rw [List.filter_cons_of_neg (by simp [hwjf])] at hnd
      rw [word_prod_eq_zero_of_not_nodup grade hcomm weight gen hgen tl hnd, mul_zero]

private lemma word_prod_eq_zero_of_gt {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A)
    (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    {m : ℕ} (weight : Fin m → Fin 2) (gen : Fin m → A)
    (hgen : ∀ i, gen i ∈ grade (weight i : ℕ))
    (w : List (Fin m)) (hgt : m < wordDegree weight w) :
    (w.map gen).prod = 0 := by
  apply word_prod_eq_zero_of_not_nodup grade hcomm weight gen hgen w
  intro hnd
  have hle : (w.filter fun i => weight i == 1).length ≤ Fintype.card (Fin m) :=
    hnd.length_le_card
  rw [Fintype.card_fin] at hle
  unfold wordDegree at hgt
  omega

private lemma freeAlgebra_mem_span_words (k : Type*) [Field k] (m : ℕ)
    (x : FreeAlgebra k (Fin m)) :
    x ∈ Submodule.span k {p : FreeAlgebra k (Fin m) |
      ∃ w : List (Fin m), (w.map (FreeAlgebra.ι k)).prod = p} := by
  let W : Submodule k (FreeAlgebra k (Fin m)) :=
    Submodule.span k {p : FreeAlgebra k (Fin m) |
      ∃ w : List (Fin m), (w.map (FreeAlgebra.ι k)).prod = p}
  have hone : (1 : FreeAlgebra k (Fin m)) ∈ W :=
    Submodule.subset_span ⟨[], by simp⟩
  have hmul : ∀ a b : FreeAlgebra k (Fin m), a ∈ W → b ∈ W → a * b ∈ W := by
    intro a b ha hb
    refine Submodule.span_induction (p := fun y _ => a * y ∈ W) ?_ ?_ ?_ ?_ hb
    · rintro y ⟨w2, rfl⟩
      refine Submodule.span_induction (p := fun z _ => z * (w2.map (FreeAlgebra.ι k)).prod ∈ W)
        ?_ ?_ ?_ ?_ ha
      · rintro z ⟨w1, rfl⟩
        exact Submodule.subset_span ⟨w1 ++ w2, by simp⟩
      · simp
      · intro z1 z2 _ _ h1 h2; rw [add_mul]; exact W.add_mem h1 h2
      · intro r z _ h1; rw [smul_mul_assoc]; exact W.smul_mem r h1
    · simp
    · intro y1 y2 _ _ h1 h2; rw [mul_add]; exact W.add_mem h1 h2
    · intro r y _ h1; rw [mul_smul_comm]; exact W.smul_mem r h1
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact W.smul_mem r hone
  | grade1 i =>
    exact Submodule.subset_span ⟨[i], by simp⟩
  | mul a b ha hb =>
    exact hmul a b ha hb
  | add a b ha hb =>
    exact W.add_mem ha hb

private lemma grade_eq_zero_of_gt {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (grade : ℕ → Submodule k A) [GradedAlgebra grade]
    (pres : Presentation k grade)
    (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
      x * y = (-1 : k) ^ (i * j) • (y * x))
    {n : ℕ} (hn : pres.size < n) {a : A} (ha : a ∈ grade n) : a = 0 := by
  let M : Submodule k A := ⨆ i ∈ Finset.range (pres.size + 1), grade i
  have haM : a ∈ M := by
    rcases pres.surjective a with ⟨x, rfl⟩
    have hx := freeAlgebra_mem_span_words k pres.size x
    refine Submodule.span_induction
      (p := fun y _ => FreeAlgebra.lift k pres.generator y ∈ M) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨w, rfl⟩
      have hmap : FreeAlgebra.lift k pres.generator (w.map (FreeAlgebra.ι k)).prod =
          (w.map pres.generator).prod := by
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp
      rw [hmap]
      by_cases hle : wordDegree pres.weight w ≤ pres.size
      · have hmem := word_prod_mem_grade grade pres.weight pres.generator pres.homogeneous w
        have hsub : grade (wordDegree pres.weight w) ≤ M :=
          le_biSup (f := grade) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        exact hsub hmem
      · push Not at hle
        rw [word_prod_eq_zero_of_gt grade hcomm pres.weight pres.generator pres.homogeneous w hle]
        exact M.zero_mem
    · simp
    · intro y1 y2 _ _ h1 h2; rw [map_add]; exact M.add_mem h1 h2
    · intro r y _ h1; rw [map_smul]; exact M.smul_mem r h1
  have hdec0 : ∀ y ∈ M, (DirectSum.decompose grade y n : A) = 0 := by
    intro y hy
    have hle : M ≤ LinearMap.ker ((DirectSum.component k ℕ (fun i => grade i) n).comp
        (DirectSum.decomposeLinearEquiv grade).toLinearMap) := by
      refine iSup₂_le fun i hi => ?_
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have hne : i ≠ n := by
        have := Finset.mem_range.mp hi
        omega
      change DirectSum.decompose grade z n = 0
      exact Subtype.ext (DirectSum.decompose_of_mem_ne grade hz hne)
    have := hle hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at this
    exact congrArg Subtype.val this
  have h1 := hdec0 a haM
  have h2 : (DirectSum.decompose grade a n : A) = a := by
    rw [DirectSum.decompose_of_mem_same grade ha]
  rw [h2] at h1
  exact h1

end MO259536Proof

theorem OMA.solution : type_of% @OMA.S_mo_259536.main := by
  intro k A _ _ _ _ grade _ _ pres hcomm d _ _ _ _
  let p : Polynomial ℚ :=
    ∑ n ∈ Finset.range (pres.size + 1),
      Polynomial.C (Module.finrank k (homology grade d n) : ℚ) * Polynomial.X ^ n
  refine ⟨p, 1, by simp, ?_⟩
  rw [Polynomial.coe_one, mul_one]
  ext n
  rw [hilbertSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  by_cases hn : n ≤ pres.size
  · dsimp only [p]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (pres.size + 1)) n]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hn)]
  · push Not at hn
    have hsub : Subsingleton (homology grade d n) := by
      refine ⟨fun x y => ?_⟩
      refine Quotient.inductionOn₂ x y fun a b => ?_
      have ha0 : a.1 = 0 := MO259536Proof.grade_eq_zero_of_gt grade pres hcomm hn a.2.1
      have hb0 : b.1 = 0 := MO259536Proof.grade_eq_zero_of_gt grade pres hcomm hn b.2.1
      have hab : a = b := Subtype.ext (ha0.trans hb0.symm)
      rw [hab]
    have hfr : Module.finrank k (homology grade d n) = 0 := Module.finrank_zero_of_subsingleton
    rw [hfr, Nat.cast_zero]
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (pres.size + 1)) n]
    have hnot : n ∉ Finset.range (pres.size + 1) := by
      rw [Finset.mem_range]; omega
    simp [hnot]
