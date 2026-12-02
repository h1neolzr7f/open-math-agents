import OMAStatements.S_mo_123556

open MeasureTheory ProbabilityTheory OMA.S_mo_123556
open scoped Matrix

namespace MO123556Proof

private lemma mem_hull_succ {d N : ℕ} (X : Sample d N) (j : Fin N) : X j.succ ∈ hull X := by
  refine ⟨Pi.single j (1 : ℝ), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
  · simp [barycenter, Pi.single_apply]

private lemma hull_nonempty {d N : ℕ} (hN : 0 < N) (X : Sample d N) : (hull X).Nonempty :=
  ⟨X (Fin.succ ⟨0, hN⟩), mem_hull_succ X ⟨0, hN⟩⟩

private lemma hull_convex {d N : ℕ} (X : Sample d N) : Convex ℝ (hull X) :=
  (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)

private lemma barycenter_apply {d N : ℕ} (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i : Fin N, w i • X i.succ := by
  simp [barycenter]

private lemma barycenter_sub_norm_le {d N : ℕ} (X Y : Sample d N) {w : Fin N → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin N)) :
    ‖barycenter X w - barycenter Y w‖ ≤ ‖X - Y‖ := by
  have hsub : barycenter X w - barycenter Y w = ∑ i : Fin N, w i • (X i.succ - Y i.succ) := by
    rw [barycenter_apply, barycenter_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub]
  rw [hsub]
  calc
    ‖∑ i : Fin N, w i • (X i.succ - Y i.succ)‖
        ≤ ∑ i : Fin N, ‖w i • (X i.succ - Y i.succ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, w i * ‖X i.succ - Y i.succ‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
    _ ≤ ∑ i : Fin N, w i * ‖X - Y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
        simpa [Pi.sub_apply] using norm_le_pi_norm (X - Y) i.succ
    _ = (∑ i : Fin N, w i) * ‖X - Y‖ := by rw [Finset.sum_mul]
    _ = ‖X - Y‖ := by rw [hw.2, one_mul]

private lemma hullDist_le_add_two_dist {d N : ℕ} (hN : 0 < N) (shift : Vec d)
    (A B : Sample d N) :
    hullDist A shift ≤ hullDist B shift + 2 * dist A B := by
  have hne : (hull B).Nonempty := hull_nonempty hN B
  have hgoal : hullDist A shift - 2 * dist A B ≤ hullDist B shift := by
    unfold hullDist
    refine Metric.le_infDist hne |>.2 fun y hy => ?_
    rcases hy with ⟨w, hw, rfl⟩
    have h1 : Metric.infDist (A 0 + shift) (hull A) ≤ dist (A 0 + shift) (barycenter A w) :=
      Metric.infDist_le_dist_of_mem ⟨w, hw, rfl⟩
    have h2 : dist (A 0 + shift) (barycenter A w) ≤
        dist (B 0 + shift) (barycenter B w) + 2 * dist A B := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hdecomp :
          (A 0 + shift) - barycenter A w =
            ((B 0 + shift) - barycenter B w) + (A 0 - B 0) - (barycenter A w - barycenter B w) := by
        abel
      rw [hdecomp]
      have htri1 := norm_sub_le (((B 0 + shift) - barycenter B w) + (A 0 - B 0))
        (barycenter A w - barycenter B w)
      have htri2 := norm_add_le ((B 0 + shift) - barycenter B w) (A 0 - B 0)
      have h0 : ‖A 0 - B 0‖ ≤ ‖A - B‖ := by
        simpa [Pi.sub_apply] using norm_le_pi_norm (A - B) 0
      have hb : ‖barycenter A w - barycenter B w‖ ≤ ‖A - B‖ :=
        barycenter_sub_norm_le A B hw
      linarith
    linarith
  linarith

private lemma hullDist_lipschitz {d N : ℕ} (hN : 0 < N) (shift : Vec d) :
    LipschitzWith 2 (fun X : Sample d N => hullDist X shift) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := hullDist_le_add_two_dist hN shift X Y
  have h2 := hullDist_le_add_two_dist hN shift Y X
  rw [dist_comm Y X] at h2
  norm_cast
  constructor <;> linarith

private lemma hullDist_integrable {d N : ℕ} (hN : 0 < N)
    (cov : Matrix (Fin d) (Fin d) ℝ) (shift : Vec d) :
    Integrable (fun X => hullDist X shift) (joint N cov) := by
  let j0 : Fin N := ⟨0, hN⟩
  have hnorm_int : Integrable (fun x : Vec d => ‖x‖) (multivariateGaussian (0 : Vec d) cov) :=
    (IsGaussian.integrable_id (μ := multivariateGaussian (0 : Vec d) cov)).norm
  have hcoord : ∀ k : Fin (N + 1), Integrable (fun X : Sample d N => ‖X k‖) (joint N cov) := by
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov) k
    have hmap : Integrable (fun x : Vec d => ‖x‖) ((joint N cov).map (Function.eval k)) := by
      unfold joint
      rwa [hmp.map_eq]
    exact (integrable_map_measure hmap.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp hmap
  have h0 : Integrable (fun X : Sample d N => ‖X 0‖) (joint N cov) := hcoord 0
  have hj : Integrable (fun X : Sample d N => ‖X j0.succ‖) (joint N cov) := hcoord j0.succ
  have : IsProbabilityMeasure (joint N cov) := by
    unfold joint
    infer_instance
  have hc : Integrable (fun _ : Sample d N => ‖shift‖) (joint N cov) := integrable_const _
  have hdom : Integrable (fun X : Sample d N => ‖X 0‖ + ‖shift‖ + ‖X j0.succ‖) (joint N cov) :=
    (h0.add hc).add hj
  refine hdom.mono' (hullDist_lipschitz hN shift).continuous.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun X => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ hullDist X shift from Metric.infDist_nonneg)]
  have hle : hullDist X shift ≤ dist (X 0 + shift) (X j0.succ) :=
    Metric.infDist_le_dist_of_mem (mem_hull_succ X j0)
  rw [dist_eq_norm] at hle
  have htri1 := norm_sub_le (X 0 + shift) (X j0.succ)
  have htri2 := norm_add_le (X 0) shift
  linarith

private lemma hullDist_midpoint {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    2 * hullDist X 0 ≤ hullDist X shift + hullDist X (-shift) := by
  have hne : (hull X).Nonempty := hull_nonempty hN X
  have hpair : ∀ c1 ∈ hull X, ∀ c2 ∈ hull X,
      2 * hullDist X 0 ≤ dist (X 0 + shift) c1 + dist (X 0 + (-shift)) c2 := by
    intro c1 hc1 c2 hc2
    have hmid : (1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • c2 ∈ hull X :=
      hull_convex X hc1 hc2 (by norm_num) (by norm_num) (by norm_num)
    have hle : hullDist X 0 ≤ dist (X 0 + 0) ((1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • c2) :=
      Metric.infDist_le_dist_of_mem hmid
    rw [dist_eq_norm] at hle
    rw [dist_eq_norm, dist_eq_norm]
    have heq :
        (X 0 + 0) - ((1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • c2) =
          (1 / 2 : ℝ) • ((X 0 + shift) - c1) + (1 / 2 : ℝ) • ((X 0 + (-shift)) - c2) := by
      module
    rw [heq] at hle
    have htri := norm_add_le ((1 / 2 : ℝ) • ((X 0 + shift) - c1))
      ((1 / 2 : ℝ) • ((X 0 + (-shift)) - c2))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
    linarith
  have hstep1 : ∀ c1 ∈ hull X, 2 * hullDist X 0 - dist (X 0 + shift) c1 ≤ hullDist X (-shift) := by
    intro c1 hc1
    change 2 * hullDist X 0 - dist (X 0 + shift) c1 ≤ Metric.infDist (X 0 + (-shift)) (hull X)
    refine (Metric.le_infDist hne).2 fun c2 hc2 => ?_
    have := hpair c1 hc1 c2 hc2
    linarith
  have hstep2 : 2 * hullDist X 0 - hullDist X (-shift) ≤ hullDist X shift := by
    change 2 * hullDist X 0 - hullDist X (-shift) ≤ Metric.infDist (X 0 + shift) (hull X)
    refine (Metric.le_infDist hne).2 fun c1 hc1 => ?_
    have := hstep1 c1 hc1
    linarith
  linarith

private lemma hullDist_neg_le {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    hullDist (-X) shift ≤ hullDist X (-shift) := by
  have hne : (hull X).Nonempty := hull_nonempty hN X
  unfold hullDist
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  rcases hy with ⟨w, hw, rfl⟩
  have hmem : barycenter (-X) w ∈ hull (-X) := ⟨w, hw, rfl⟩
  have h1 : Metric.infDist ((-X) 0 + shift) (hull (-X)) ≤ dist ((-X) 0 + shift) (barycenter (-X) w) :=
    Metric.infDist_le_dist_of_mem hmem
  have hbneg : barycenter (-X) w = -(barycenter X w) := by
    rw [barycenter_apply, barycenter_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.neg_apply, smul_neg]
  have hdist : dist ((-X) 0 + shift) (barycenter (-X) w) = dist (X 0 + (-shift)) (barycenter X w) := by
    rw [hbneg, Pi.neg_apply, dist_eq_norm, dist_eq_norm]
    have : -X 0 + shift - -barycenter X w = -(X 0 + -shift - barycenter X w) := by abel
    rw [this, norm_neg]
  linarith

private lemma hullDist_neg {d N : ℕ} (hN : 0 < N) (X : Sample d N) (shift : Vec d) :
    hullDist (-X) shift = hullDist X (-shift) := by
  apply le_antisymm
  · exact hullDist_neg_le hN X shift
  · have h := hullDist_neg_le hN (-X) (-shift)
    simpa only [neg_neg] using h

private lemma map_neg_multivariateGaussian {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : cov.PosDef) :
    (multivariateGaussian (0 : Vec d) cov).map (fun x => -x) =
      multivariateGaussian (0 : Vec d) cov := by
  have hfn : (fun x : Vec d => -x) = ((-1 : ℝ) • ·) := by
    ext x i
    simp
  rw [hfn]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul, charFun_multivariateGaussian hcov.posSemidef,
    charFun_multivariateGaussian hcov.posSemidef]
  congr 1
  simp only [neg_one_smul, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hquad : (-t).ofLp ⬝ᵥ (cov *ᵥ (-t).ofLp) = t.ofLp ⬝ᵥ (cov *ᵥ t.ofLp) := by
    simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [hquad]

private lemma measurePreserving_neg_joint {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : cov.PosDef) :
    MeasurePreserving (fun X : Sample d N => -X) (joint N cov) (joint N cov) := by
  refine ⟨continuous_neg.measurable, ?_⟩
  unfold joint
  have hneg : (fun X : Sample d N => -X) = (fun X i => -(X i)) := rfl
  rw [hneg]
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin (N + 1) => multivariateGaussian (0 : Vec d) cov)
    (f := fun _ : Fin (N + 1) => fun x : Vec d => -x)
    (fun _ => continuous_neg.measurable.aemeasurable)
  rw [hmap]
  congr 1
  funext i
  exact map_neg_multivariateGaussian cov hcov

end MO123556Proof

theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N _hd hN cov hcov shift
  have hint0 : Integrable (fun X => hullDist X 0) (joint N cov) :=
    MO123556Proof.hullDist_integrable hN cov 0
  have hintS : Integrable (fun X => hullDist X shift) (joint N cov) :=
    MO123556Proof.hullDist_integrable hN cov shift
  have hintNS : Integrable (fun X => hullDist X (-shift)) (joint N cov) :=
    MO123556Proof.hullDist_integrable hN cov (-shift)
  refine ⟨hint0, hintS, ?_⟩
  have hsym : (∫ X, hullDist X (-shift) ∂(joint N cov)) =
      (∫ X, hullDist X shift ∂(joint N cov)) := by
    have hmp := MO123556Proof.measurePreserving_neg_joint (N := N) cov hcov
    have hcomp : (∫ X, hullDist (-X) shift ∂(joint N cov)) =
        (∫ X, hullDist X shift ∂(joint N cov)) := by
      have h1 := integral_map (μ := joint N cov) (φ := fun X : Sample d N => -X)
        (f := fun X => hullDist X shift)
        continuous_neg.measurable.aemeasurable
        (MO123556Proof.hullDist_lipschitz hN shift).continuous.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      exact h1.symm
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    exact (MO123556Proof.hullDist_neg hN X shift).symm
  have hineq : (∫ X, 2 * hullDist X 0 ∂(joint N cov)) ≤
      (∫ X, (hullDist X shift + hullDist X (-shift)) ∂(joint N cov)) := by
    refine integral_mono (hint0.const_mul 2) (hintS.add hintNS) fun X => ?_
    exact MO123556Proof.hullDist_midpoint hN X shift
  rw [integral_const_mul, integral_add hintS hintNS, hsym] at hineq
  linarith
