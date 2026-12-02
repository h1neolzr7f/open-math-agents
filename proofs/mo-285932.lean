import OMAStatements.S_mo_285932
import Mathlib

-- Problem: Expected value of a cyclic sum of products of independent Bernoulli variables
-- Upstream: formal-conjectures statements/mo-285932.lean (declaration OMA.S_mo_285932.main)
-- Credit: @h1neolzr7f

/-!
Linearity of expectation and pairwise independence for Bernoulli(1/k) random variables:
each indicator has expectation 1/k, each independent product X_i * Y_{i+j} has expectation 1/k^2,
and summing over n values of i in ZMod n and k values of j in Finset.range k gives n * k / k^2 = n / k.
-/

namespace OMA.P285932

open MeasureTheory ProbabilityTheory

private lemma bernoulli_integrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hm : Measurable f)
    (h01 : ∀ ω, f ω = 0 ∨ f ω = 1) : Integrable f P := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rcases h01 ω with h | h <;> simp [h]

private lemma bernoulli_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hm : Measurable f)
    (h01 : ∀ ω, f ω = 0 ∨ f ω = 1) (p : ℝ) (hp : 0 ≤ p)
    (hP : P (f ⁻¹' {1}) = ENNReal.ofReal p) :
    ∫ ω, f ω ∂P = p := by
  have heq : f = Set.indicator (f ⁻¹' {1}) (fun _ => (1 : ℝ)) := by
    funext ω
    rcases h01 ω with h | h <;> simp [Set.indicator, h]
  rw [heq, integral_indicator_const (1 : ℝ) (hm (measurableSet_singleton 1))]
  simp [Measure.real, hP, ENNReal.toReal_ofReal hp]

private lemma prod_bernoulli_integrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f g : Ω → ℝ) (hmf : Measurable f) (hmg : Measurable g)
    (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) (hg01 : ∀ ω, g ω = 0 ∨ g ω = 1) :
    Integrable (fun ω => f ω * g ω) P := by
  refine Integrable.of_bound (hmf.mul hmg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rcases hf01 ω with hf | hf <;> rcases hg01 ω with hg | hg <;> simp [hf, hg]

end OMA.P285932

open MeasureTheory ProbabilityTheory OMA.P285932 in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk _ X Y hXm hYm hX01 hY01 hXP hYP hindep
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have h1k_nonneg : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hXint : ∀ i, ∫ ω, X i ω ∂P = 1 / (k : ℝ) := fun i =>
    bernoulli_integral P (X i) (hXm i) (hX01 i) (1 / k) h1k_nonneg (hXP i)
  have hYint : ∀ i, ∫ ω, Y i ω ∂P = 1 / (k : ℝ) := fun i =>
    bernoulli_integral P (Y i) (hYm i) (hY01 i) (1 / k) h1k_nonneg (hYP i)
  have hXYint : ∀ i l : ZMod n, ∫ ω, X i ω * Y l ω ∂P = (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
    intro i l
    have hind : IndepFun (X i) (Y l) P :=
      hindep.indepFun (show (Sum.inl i : ZMod n ⊕ ZMod n) ≠ Sum.inr l by simp)
    rw [hind.integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable (hYm l).aestronglyMeasurable,
      hXint i, hYint l]
  have hrew : (fun ω => ∑ i : ZMod n, X i ω * ∑ j ∈ Finset.range k, Y (i + (j : ZMod n)) ω) =
      (fun ω => ∑ i : ZMod n, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω) := by
    funext ω
    congr 1; ext i
    rw [Finset.mul_sum]
  rw [hrew, integral_finset_sum]
  · calc ∑ i : ZMod n, ∫ ω, (∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω) ∂P
        = ∑ i : ZMod n, ∑ j ∈ Finset.range k, ∫ ω, X i ω * Y (i + (j : ZMod n)) ω ∂P := by
            congr 1; ext i
            exact integral_finset_sum _ fun j _ =>
              prod_bernoulli_integrable P (X i) (Y (i + (j : ZMod n)))
                (hXm i) (hYm _) (hX01 i) (hY01 _)
      _ = ∑ _i : ZMod n, ∑ _j ∈ Finset.range k, (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
            congr 1; ext i; congr 1; ext j; exact hXYint i (i + (j : ZMod n))
      _ = (n : ℝ) / k := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            field_simp [hk_ne]
  · intro i _
    exact integrable_finset_sum _ fun j _ =>
      prod_bernoulli_integrable P (X i) (Y (i + (j : ZMod n))) (hXm i) (hYm _) (hX01 i) (hY01 _)
