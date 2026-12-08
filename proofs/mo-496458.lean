import OMAStatements.S_mo_496458

namespace Mo496458Proof

abbrev P2 := EuclideanSpace ℝ (Fin 2)

noncomputable def pt (x y : ℝ) : P2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

lemma p2_ext {p q : P2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma continuous_pt {α : Type*} [TopologicalSpace α] {fx fy : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun a => pt (fx a) (fy a)) := by
  unfold pt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi ?_
  intro i
  fin_cases i
  · simpa using hx
  · simpa using hy

abbrev K2 : SimpleGraph (Fin 2) := ⊤

lemma K2_isTree : K2.IsTree := by
  constructor
  · refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h
      exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
  · intro v c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    have hle : c.support.tail.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    omega

abbrev R2 :=
  {x : Fin 2 → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, 0 < x i → 0 < x j → i ≠ j → K2.Adj i j}

lemma R2_sum (u : R2) : u.val 0 + u.val 1 = 1 := by
  simpa [Fin.sum_univ_two] using u.property.2.1

lemma R2_zero_le_one (u : R2) : 0 ≤ u.val 1 := u.property.1 1

lemma R2_one_le_one (u : R2) : u.val 1 ≤ 1 := by
  have h0 : 0 ≤ u.val 0 := u.property.1 0
  have hs : u.val 0 + u.val 1 = 1 := R2_sum u
  linarith

noncomputable def arcDraw (a b : ℝ) (f : ℝ → ℝ) (u : R2) : P2 :=
  pt (a + (b - a) * u.val 1) (f (a + (b - a) * u.val 1))

noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left 0 _

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 t)

lemma clamp01_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right h1, max_eq_right h0]

def vec2 (x y : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else y

noncomputable def arcInv (a b : ℝ) (p : P2) : R2 :=
  let t := clamp01 ((p 0 - a) / (b - a))
  ⟨vec2 (1 - t) t, by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ 1 - clamp01 ((p 0 - a) / (b - a))
        linarith [clamp01_le_one ((p 0 - a) / (b - a))]
      · exact clamp01_nonneg _
    · simp [Fin.sum_univ_two, vec2]
    · intro i j _ _ hij
      exact hij⟩

lemma continuous_arcDraw (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (arcDraw a b f) := by
  have h1 : Continuous (fun u : R2 => u.val 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hx : Continuous (fun u : R2 => a + (b - a) * u.val 1) :=
    continuous_const.add (continuous_const.mul h1)
  exact continuous_pt hx (hf.comp hx)

lemma continuous_arcInv (a b : ℝ) : Continuous (arcInv a b) := by
  unfold arcInv
  refine Continuous.subtype_mk ?_ _
  have hp0 : Continuous (fun p : P2 => p 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have ht : Continuous (fun p : P2 => clamp01 ((p 0 - a) / (b - a))) := by
    unfold clamp01
    exact continuous_const.max (continuous_const.min ((hp0.sub continuous_const).div_const (b - a)))
  refine continuous_pi ?_
  intro i
  fin_cases i
  · change Continuous (fun p : P2 => 1 - clamp01 ((p 0 - a) / (b - a)))
    exact continuous_const.sub ht
  · exact ht

lemma arcInv_leftInverse {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    Function.LeftInverse (arcInv a b) (arcDraw a b f) := by
  intro u
  apply Subtype.ext
  have hba : b - a ≠ 0 := by linarith
  have hdiv : (arcDraw a b f u 0 - a) / (b - a) = u.val 1 := by
    simp only [arcDraw, pt_apply_zero]
    field_simp [hba]
    ring
  have hcl : clamp01 ((arcDraw a b f u 0 - a) / (b - a)) = u.val 1 := by
    rw [hdiv]
    exact clamp01_eq_self (R2_zero_le_one u) (R2_one_le_one u)
  ext i
  fin_cases i
  · change 1 - clamp01 ((arcDraw a b f u 0 - a) / (b - a)) = u.val 0
    rw [hcl]
    linarith [R2_sum u]
  · change clamp01 ((arcDraw a b f u 0 - a) / (b - a)) = u.val 1
    exact hcl

lemma isEmbedding_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hfg : Function.LeftInverse g f) : Topology.IsEmbedding f := by
  refine ⟨⟨?_⟩, hfg.injective⟩
  apply le_antisymm
  · exact hf.le_induced
  · calc TopologicalSpace.induced f ‹TopologicalSpace Y›
        ≤ TopologicalSpace.induced f (TopologicalSpace.induced g ‹TopologicalSpace X›) :=
          induced_mono hg.le_induced
      _ = TopologicalSpace.induced (g ∘ f) ‹TopologicalSpace X› := by
          rw [induced_compose]
      _ = ‹TopologicalSpace X› := by
          have : g ∘ f = id := funext hfg
          rw [this, induced_id]

lemma arcDraw_isEmbedding (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : Continuous f) :
    Topology.IsEmbedding (arcDraw a b f) :=
  isEmbedding_of_leftInverse (continuous_arcDraw a b f hf) (continuous_arcInv a b)
    (arcInv_leftInverse hab f)

lemma mem_range_arcDraw {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (p : P2) :
    p ∈ Set.range (arcDraw a b f) ↔ a ≤ p 0 ∧ p 0 ≤ b ∧ p 1 = f (p 0) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [arcDraw, pt_apply_zero]
      nlinarith [R2_zero_le_one u]
    · simp only [arcDraw, pt_apply_zero]
      nlinarith [R2_one_le_one u]
    · simp only [arcDraw, pt_apply_zero, pt_apply_one]
  · rintro ⟨ha, hb, hy⟩
    have hba : 0 < b - a := by linarith
    set t := (p 0 - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith)
    refine ⟨⟨vec2 (1 - t) t, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ 1 - t; linarith
      · exact ht0
    · simp [Fin.sum_univ_two, vec2]
    · intro i j _ _ hij; exact hij
    · have hx : a + (b - a) * t = p 0 := by
        have hba' : b - a ≠ 0 := hba.ne'
        dsimp only [t]
        field_simp [hba']
        ring
      apply p2_ext
      · change a + (b - a) * t = p 0
        exact hx
      · change f (a + (b - a) * t) = p 1
        rw [hx, hy]

lemma arcDraw_leaf {a b : ℝ} (f : ℝ → ℝ) {P : Finset P2}
    (ha : pt a (f a) ∈ P) (hb : pt b (f b) ∈ P)
    (i : Fin 2) (u : R2) (hu : u.val i = 1) :
    arcDraw a b f u ∈ P := by
  fin_cases i
  · change u.val 0 = 1 at hu
    have h1 : u.val 1 = 0 := by linarith [R2_sum u]
    simpa [arcDraw, h1] using ha
  · change u.val 1 = 1 at hu
    have hx : a + (b - a) * 1 = b := by ring
    simpa [arcDraw, hu, hx] using hb

noncomputable def pA : P2 := pt 0 0
noncomputable def pC : P2 := pt 2 4
noncomputable def pB : P2 := pt 4 4
noncomputable def pD : P2 := pt 6 0

noncomputable def Pset : Finset P2 := {pA, pC, pB, pD}

lemma Pset_card_le : Pset.card ≤ 4 := by
  unfold Pset
  calc ({pA, pC, pB, pD} : Finset P2).card
      ≤ ({pC, pB, pD} : Finset P2).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({pB, pD} : Finset P2).card + 1 + 1 := by linarith [Finset.card_insert_le pC {pB, pD}]
    _ ≤ ({pD} : Finset P2).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le pB {pD}]
    _ = 4 := by simp

def f0 (_ : ℝ) : ℝ := 0
def f1 (x : ℝ) : ℝ := 2 * x
def f2 (x : ℝ) : ℝ := 4 * (x - 3) ^ 2
def f3 (x : ℝ) : ℝ := 9 * x - 2 * x ^ 2
def f4 (x : ℝ) : ℝ := -2 * x ^ 2 + 15 * x - 18

lemma continuous_f0 : Continuous f0 := continuous_const
lemma continuous_f1 : Continuous f1 := by unfold f1; fun_prop
lemma continuous_f2 : Continuous f2 := by unfold f2; fun_prop
lemma continuous_f3 : Continuous f3 := by unfold f3; fun_prop
lemma continuous_f4 : Continuous f4 := by unfold f4; fun_prop

lemma inter_eq_singleton {a₁ b₁ a₂ b₂ x₀ y₀ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (g₁ g₂ : ℝ → ℝ)
    (hx₁ : a₁ ≤ x₀ ∧ x₀ ≤ b₁) (hx₂ : a₂ ≤ x₀ ∧ x₀ ≤ b₂)
    (hy₁ : g₁ x₀ = y₀) (hy₂ : g₂ x₀ = y₀)
    (huniq : ∀ x : ℝ, a₁ ≤ x → x ≤ b₁ → a₂ ≤ x → x ≤ b₂ → g₁ x = g₂ x → x = x₀) :
    Set.range (arcDraw a₁ b₁ g₁) ∩ Set.range (arcDraw a₂ b₂ g₂) = {pt x₀ y₀} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
    mem_range_arcDraw h1, mem_range_arcDraw h2]
  constructor
  · rintro ⟨⟨ha1, hb1, hp1⟩, ⟨ha2, hb2, hp2⟩⟩
    have hx : p 0 = x₀ := huniq (p 0) ha1 hb1 ha2 hb2 (hp1.symm.trans hp2)
    apply p2_ext
    · rw [hx, pt_apply_zero]
    · rw [hp1, hx, hy₁, pt_apply_one]
  · rintro rfl
    simp [pt_apply_zero, pt_apply_one, hx₁, hx₂, hy₁, hy₂]

end Mo496458Proof

open Mo496458Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496458.main) := by
  intro h
  have hle : 5 ≤ Pset.card := by
    refine h Pset 5 (fun i => match i with
      | ⟨0, _⟩ => by constructor; exact K2_isTree; exact le_rfl; exact arcDraw_isEmbedding 0 6 (by norm_num) f0 continuous_f0
      | ⟨1, _⟩ => by constructor; exact K2_isTree; exact le_rfl; exact arcDraw_isEmbedding 0 2 (by norm_num) f1 continuous_f1
      | ⟨2, _⟩ => by constructor; exact K2_isTree; exact le_rfl; exact arcDraw_isEmbedding 2 4 (by norm_num) f2 continuous_f2
      | ⟨3, _⟩ => by constructor; exact K2_isTree; exact le_rfl; exact arcDraw_isEmbedding 0 4 (by norm_num) f3 continuous_f3
      | ⟨4, _⟩ => by constructor; exact K2_isTree; exact le_rfl; exact arcDraw_isEmbedding 2 6 (by norm_num) f4 continuous_f4)
      ?hleaves ?hinter
    case hleaves =>
      intro i
      fin_cases i
      · intro v _ u hu
        exact arcDraw_leaf f0
          (by simp [Pset, pA, f0]) (by simp [Pset, pD, f0]) v u hu
      · intro v _ u hu
        exact arcDraw_leaf f1
          (by simp [Pset, pA, f1]) (by simp [Pset, pC, f1]; norm_num) v u hu
      · intro v _ u hu
        exact arcDraw_leaf f2
          (by simp [Pset, pC, f2]; norm_num) (by simp [Pset, pB, f2]; norm_num) v u hu
      · intro v _ u hu
        exact arcDraw_leaf f3
          (by simp [Pset, pA, f3]) (by simp [Pset, pB, f3]; norm_num) v u hu
      · intro v _ u hu
        exact arcDraw_leaf f4
          (by simp [Pset, pC, f4]; norm_num) (by simp [Pset, pD, f4]; norm_num) v u hu
    case hinter =>
      intro i j hij
      wlog hlt : i < j generalizing i j
      · rcases lt_or_gt_of_ne hij with h1 | h2
        · exact absurd h1 hlt
        · obtain ⟨p, hp⟩ := this j i hij.symm h2
          exact ⟨p, by rwa [Set.inter_comm]⟩
      fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
      · exact ⟨pt 0 0, inter_eq_singleton (by norm_num) (by norm_num) f0 f1
          (by norm_num) (by norm_num) (by norm_num [f0]) (by norm_num [f1])
          (fun x _ _ _ _ h => by simp only [f0, f1] at h; linarith)⟩
      · exact ⟨pt 3 0, inter_eq_singleton (by norm_num) (by norm_num) f0 f2
          (by norm_num) (by norm_num) (by norm_num [f0]) (by norm_num [f2])
          (fun x _ _ _ _ h => by simp only [f0, f2] at h; nlinarith)⟩
      · exact ⟨pt 0 0, inter_eq_singleton (by norm_num) (by norm_num) f0 f3
          (by norm_num) (by norm_num) (by norm_num [f0]) (by norm_num [f3])
          (fun x ha1 hb1 ha2 hb2 h => by simp only [f0, f3] at h; nlinarith)⟩
      · exact ⟨pt 6 0, inter_eq_singleton (by norm_num) (by norm_num) f0 f4
          (by norm_num) (by norm_num) (by norm_num [f0]) (by norm_num [f4])
          (fun x ha1 hb1 ha2 hb2 h => by simp only [f0, f4] at h; nlinarith)⟩
      · exact ⟨pt 2 4, inter_eq_singleton (by norm_num) (by norm_num) f1 f2
          (by norm_num) (by norm_num) (by norm_num [f1]) (by norm_num [f2])
          (fun x _ hb1 ha2 _ _ => by linarith)⟩
      · exact ⟨pt 0 0, inter_eq_singleton (by norm_num) (by norm_num) f1 f3
          (by norm_num) (by norm_num) (by norm_num [f1]) (by norm_num [f3])
          (fun x ha1 hb1 ha2 hb2 h => by simp only [f1, f3] at h; nlinarith)⟩
      · exact ⟨pt 2 4, inter_eq_singleton (by norm_num) (by norm_num) f1 f4
          (by norm_num) (by norm_num) (by norm_num [f1]) (by norm_num [f4])
          (fun x _ hb1 ha2 _ _ => by linarith)⟩
      · exact ⟨pt 4 4, inter_eq_singleton (by norm_num) (by norm_num) f2 f3
          (by norm_num) (by norm_num) (by norm_num [f2]) (by norm_num [f3])
          (fun x ha1 hb1 ha2 hb2 h => by simp only [f2, f3] at h; nlinarith)⟩
      · exact ⟨pt 2 4, inter_eq_singleton (by norm_num) (by norm_num) f2 f4
          (by norm_num) (by norm_num) (by norm_num [f2]) (by norm_num [f4])
          (fun x ha1 hb1 ha2 hb2 h => by simp only [f2, f4] at h; nlinarith)⟩
      · exact ⟨pt 3 9, inter_eq_singleton (by norm_num) (by norm_num) f3 f4
          (by norm_num) (by norm_num) (by norm_num [f3]) (by norm_num [f4])
          (fun x _ _ _ _ h => by simp only [f3, f4] at h; linarith)⟩
  have h4 := Pset_card_le
  omega
