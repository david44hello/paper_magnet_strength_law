-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.SpectralBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Lemma 1: Lipschitz Extension and Linear-Growth Cutoff

Proves Lemma 1 of the paper (Eq. 2.6) and its body-force generalization directly from
Mathlib (Rademacher's theorem, smooth mollification, smooth radial cutoffs, and dominated
convergence), with zero external hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MagnetStrength

/-- Standard basis vectors in `E3` have norm `1`. -/
lemma norm_e3_single (j : Fin 3) : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by
  simpa [EuclideanSpace.single] using
    (PiLp.norm_single (p := 2) (f := fun _ : Fin 3 => ℝ) j (1 : ℝ))

/-- `‖B x‖²` is integrable whenever `B ∈ L²(ℝ³)`. -/
lemma integrable_norm_sq_of_memLp {B : E3 → E3} (hB : MemLp B 2 volume) :
    Integrable (fun x => ‖B x‖ ^ 2) volume := by
  have h1 := hB.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  simpa using h1

private def mollify {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : E3)) (g : E3 → W) (x : E3) : W :=
  ∫ t, η.normed volume t • g (x - t)

private lemma mollify_eq_convolution {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : E3)) (g : E3 → W) (x : E3) :
    mollify η g x =
      convolution (η.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x :=
  rfl

private lemma norm_mollify_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : E3)) {g : E3 → W} {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (x : E3) :
    ‖mollify η g x‖ ≤ C := by
  have hηi : Integrable (η.normed volume) volume := η.integrable_normed
  have hbound : ∀ t, ‖η.normed volume t • g (x - t)‖ ≤ C * η.normed volume t := by
    intro t
    have h0 : 0 ≤ η.normed volume t := η.nonneg_normed t
    calc ‖η.normed volume t • g (x - t)‖ = η.normed volume t * ‖g (x - t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg h0]
      _ ≤ η.normed volume t * C := mul_le_mul_of_nonneg_left (hC _) h0
      _ = C * η.normed volume t := mul_comm _ _
  have h1 : ‖∫ t, η.normed volume t • g (x - t)‖ ≤ ∫ t, C * η.normed volume t :=
    norm_integral_le_of_norm_le (hηi.const_mul C) (ae_of_all _ hbound)
  have h2 : ∫ t, C * η.normed volume t = C := by
    rw [integral_const_mul, η.integral_normed (μ := volume), mul_one]
  exact h1.trans_eq h2

private lemma mollify_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : E3)) (hη : η.rOut ≤ 1)
    {g : E3 → W} {R : ℝ} (hg : ∀ y, R < ‖y‖ → g y = 0)
    {x : E3} (hx : R + 1 < ‖x‖) :
    mollify η g x = 0 := by
  have hzero : ∀ t, η.normed volume t • g (x - t) = 0 := by
    intro t
    by_cases ht : ‖t‖ < η.rOut
    · have h1 : ‖x‖ - ‖t‖ ≤ ‖x - t‖ := norm_sub_norm_le x t
      have h2 : R < ‖x - t‖ := by linarith
      rw [hg _ h2, smul_zero]
    · have h0 : η.normed volume t = 0 := by
        by_contra hne
        have hm : t ∈ Function.support (η.normed volume) := Function.mem_support.2 hne
        rw [η.support_normed_eq, mem_ball_zero_iff] at hm
        exact ht hm
      rw [h0, zero_smul]
  unfold mollify
  simp only [hzero, integral_zero]

private lemma contDiff_mollify (η : ContDiffBump (0 : E3))
    {φ : E3 → E3} (hφ : Continuous φ) :
    ContDiff ℝ ∞ (mollify η φ) := by
  have he : mollify η φ =
      convolution (η.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    funext fun x => mollify_eq_convolution η φ x
  rw [he]
  exact (η.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
    (η.contDiff_normed (n := ⊤)) hφ.locallyIntegrable

private lemma hasFDerivAt_mollify (η : ContDiffBump (0 : E3))
    {φ : E3 → E3} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : HasCompactSupport φ) (x : E3) :
    HasFDerivAt (mollify η φ) (mollify η (fderiv ℝ φ) x) x := by
  have hηc : Continuous (η.normed volume) := η.continuous_normed
  have hηi : Integrable (η.normed volume) volume := η.integrable_normed
  have hη0 : ∀ t, 0 ≤ η.normed volume t := fun t => η.nonneg_normed t
  have hφc : Continuous φ := hφ.continuous
  have hq := (MeasureTheory.Measure.measurePreserving_sub_left
    (volume : Measure E3) x).quasiMeasurePreserving
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hs
  have hcont : ∀ z : E3, Continuous fun t => η.normed volume t • φ (z - t) := fun z =>
    hηc.smul (hφc.comp (continuous_const.sub continuous_id))
  have hint : Integrable (fun t => η.normed volume t • φ (x - t)) volume := by
    refine Integrable.mono' (hηi.const_mul C) (hcont x).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    calc ‖η.normed volume t • φ (x - t)‖ = η.normed volume t * ‖φ (x - t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη0 t)]
      _ ≤ η.normed volume t * C := mul_le_mul_of_nonneg_left (hC _) (hη0 t)
      _ = C * η.normed volume t := mul_comm _ _
  have hmeas' : AEStronglyMeasurable
      (fun t => η.normed volume t • fderiv ℝ φ (x - t)) volume := by
    have hsubm : Measurable (fun t : E3 => x - t) :=
      (continuous_const.sub continuous_id).measurable
    have h1 : AEStronglyMeasurable (fun t => fderiv ℝ φ (x - t)) volume :=
      ((measurable_fderiv ℝ φ).comp hsubm).aestronglyMeasurable
    exact hηc.aestronglyMeasurable.smul h1
  have hlip : ∀ t, LipschitzOnWith (Real.nnabs ((K : ℝ) * η.normed volume t))
      (fun z => η.normed volume t • φ (z - t)) univ := by
    intro t
    refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    have h1 : dist (φ (a - t)) (φ (b - t)) ≤ K * dist a b := by
      have h2 := hφ.dist_le_mul (a - t) (b - t)
      rwa [dist_sub_right] at h2
    have h3 : ((Real.nnabs ((K : ℝ) * η.normed volume t) : ℝ≥0) : ℝ) =
        (K : ℝ) * η.normed volume t := by
      rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg K.coe_nonneg (hη0 t))]
    calc dist (η.normed volume t • φ (a - t)) (η.normed volume t • φ (b - t))
        = η.normed volume t * dist (φ (a - t)) (φ (b - t)) := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hη0 t)]
      _ ≤ η.normed volume t * (K * dist a b) := mul_le_mul_of_nonneg_left h1 (hη0 t)
      _ = ((Real.nnabs ((K : ℝ) * η.normed volume t) : ℝ≥0) : ℝ) * dist a b := by
          rw [h3]; ring
  have hdiff : ∀ᵐ t ∂(volume : Measure E3),
      HasFDerivAt (fun z => η.normed volume t • φ (z - t))
        (η.normed volume t • fderiv ℝ φ (x - t)) x := by
    have hae : ∀ᵐ y ∂(volume : Measure E3), DifferentiableAt ℝ φ y := hφ.ae_differentiableAt
    filter_upwards [hq.ae hae] with t ht
    have h0 : HasFDerivAt (fun z : E3 => z - t) (ContinuousLinearMap.id ℝ E3) x :=
      hasFDerivAt_sub_const t
    have h1 : HasFDerivAt φ (fderiv ℝ φ (x - t)) ((fun z : E3 => z - t) x) := ht.hasFDerivAt
    have h2 := HasFDerivAt.comp x h1 h0
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (η.normed volume t)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume)
    (F := fun z t => η.normed volume t • φ (z - t))
    (F' := fun t => η.normed volume t • fderiv ℝ φ (x - t))
    (bound := fun t => (K : ℝ) * η.normed volume t) (s := univ) (x₀ := x)
    univ_mem (Eventually.of_forall fun z => (hcont z).aestronglyMeasurable) hint hmeas'
    (ae_of_all _ hlip) (hηi.const_mul (K : ℝ)) hdiff).2

private lemma exists_bumps :
    ∃ η : ℕ → ContDiffBump (0 : E3),
      Tendsto (fun k => (η k).rOut) atTop (𝓝 0) ∧
      (∀ k, (η k).rOut ≤ 2 * (η k).rIn) ∧ ∀ k, (η k).rOut ≤ 1 := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), half_pos (hpos k),
    half_lt_self (hpos k)⟩, hlim, fun k => ?_, fun k => ?_⟩
  · change 1 / ((k : ℝ) + 1) ≤ 2 * (1 / ((k : ℝ) + 1) / 2)
    exact le_of_eq (by ring)
  · change 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith

private lemma ae_tendsto_mollify {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {η : ℕ → ContDiffBump (0 : E3)}
    (h1 : Tendsto (fun k => (η k).rOut) atTop (𝓝 0))
    (h2 : ∀ k, (η k).rOut ≤ 2 * (η k).rIn)
    {g : E3 → W} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, Tendsto (fun k => mollify (η k) g x) atTop (𝓝 (g x)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    h1 (Eventually.of_forall h2) hg] with x hx
  exact hx.congr fun k => (mollify_eq_convolution (η k) g x).symm

/-- Each entry of `maxwellTensor μ₀ (B x)` is integrable whenever `B ∈ L²(ℝ³)` and `μ₀ > 0`. -/
lemma integrable_maxwellTensor_entry {μ₀ : ℝ} (hμ : 0 < μ₀) {B : E3 → E3} (hB : MemLp B 2 volume)
    (i j : Fin 3) :
    Integrable (fun x => maxwellTensor μ₀ (B x) i j) volume := by
  have hsq : Integrable (fun x => ‖B x‖ ^ 2) volume := integrable_norm_sq_of_memLp hB
  have hBm : AEStronglyMeasurable B volume := hB.aestronglyMeasurable
  have hBi : AEStronglyMeasurable (fun x => B x i) volume :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hBm
  have hBj : AEStronglyMeasurable (fun x => B x j) volume :=
    (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hBm
  have hBn : AEStronglyMeasurable (fun x => ‖B x‖ ^ 2) volume :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hBm
  have hmeas : AEStronglyMeasurable (fun x => maxwellTensor μ₀ (B x) i j) volume := by
    have hfun : (fun x => maxwellTensor μ₀ (B x) i j) =
        fun x => (1 / μ₀) * (B x i * B x j - (1 / 2 : ℝ) * ‖B x‖ ^ 2 * (if i = j then 1 else 0)) := rfl
    rw [hfun]
    exact aestronglyMeasurable_const.mul ((hBi.mul hBj).sub
      ((aestronglyMeasurable_const.mul hBn).mul aestronglyMeasurable_const))
  refine (hsq.const_mul (3 / (2 * μ₀))).mono' hmeas (ae_of_all _ fun x => ?_)
  simp only [maxwellTensor, Matrix.of_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr hμ)]
  have hBi' : |B x i| ≤ ‖B x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) i
  have hBj' : |B x j| ≤ ‖B x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) j
  have hdelta : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have h1 : |B x i * B x j - (1 / 2 : ℝ) * ‖B x‖ ^ 2 * (if i = j then 1 else 0)| ≤
      (3 / 2 : ℝ) * ‖B x‖ ^ 2 := by
    calc |B x i * B x j - (1 / 2 : ℝ) * ‖B x‖ ^ 2 * (if i = j then 1 else 0)|
        ≤ |B x i * B x j| + |(1 / 2 : ℝ) * ‖B x‖ ^ 2 * (if i = j then 1 else 0)| := abs_sub _ _
      _ = |B x i| * |B x j| + ((1 / 2 : ℝ) * ‖B x‖ ^ 2) * |(if i = j then (1 : ℝ) else 0)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖B x‖ ^ 2)]
      _ ≤ ‖B x‖ * ‖B x‖ + ((1 / 2 : ℝ) * ‖B x‖ ^ 2) * 1 := by
          gcongr
      _ = (3 / 2 : ℝ) * ‖B x‖ ^ 2 := by ring
  calc (1 / μ₀) * |B x i * B x j - (1 / 2 : ℝ) * ‖B x‖ ^ 2 * (if i = j then 1 else 0)|
      ≤ (1 / μ₀) * ((3 / 2 : ℝ) * ‖B x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 / (2 * μ₀) * ‖B x‖ ^ 2 := by ring

/-- Entrywise L¹ matrix norm `∑_{i,j} |A_{ij}|` (no scoped matrix norm instance needed). -/
def matEntryNorm (A : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, |A i j|

lemma matEntryNorm_nonneg (A : Mat3) : 0 ≤ matEntryNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma integrable_matEntryNorm {A : E3 → Mat3}
    (hA : ∀ i j : Fin 3, Integrable (fun x => A x i j) volume) :
    Integrable (fun x => matEntryNorm (A x)) volume := by
  have hfun : (fun x => matEntryNorm (A x)) = fun x =>
      (|A x 0 0| + |A x 0 1| + |A x 0 2|) +
      (|A x 1 0| + |A x 1 1| + |A x 1 2|) +
      (|A x 2 0| + |A x 2 1| + |A x 2 2|) := by
    ext x; simp [matEntryNorm, Fin.sum_univ_three]
  rw [hfun]
  exact (((hA 0 0).abs.add (hA 0 1).abs).add (hA 0 2).abs).add
    (((hA 1 0).abs.add (hA 1 1).abs).add (hA 1 2).abs) |>.add
    (((hA 2 0).abs.add (hA 2 1).abs).add (hA 2 2).abs)

private lemma aestronglyMeasurable_frobInner_symGrad {A : E3 → Mat3}
    (hA : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) volume)
    {φ : E3 → E3} :
    AEStronglyMeasurable (fun x => frobInner (A x) (symGrad φ x)) volume := by
  have hD : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    (measurable_fderiv ℝ φ).aestronglyMeasurable
  have hterm : ∀ i j : Fin 3,
      AEStronglyMeasurable (fun x => A x i j * ((1 / 2 : ℝ) *
        (fderiv ℝ φ x (EuclideanSpace.single j 1) i +
          fderiv ℝ φ x (EuclideanSpace.single i 1) j))) volume := by
    intro i j
    have h2 : AEStronglyMeasurable (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) i) volume :=
      ((EuclideanSpace.proj i).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD
    have h3 : AEStronglyMeasurable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) j) volume :=
      ((EuclideanSpace.proj j).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD
    exact (hA i j).mul (aestronglyMeasurable_const.mul (h2.add h3))
  have hfun : (fun x => frobInner (A x) (symGrad φ x)) = fun x =>
      let f := fun i j => A x i j * ((1 / 2 : ℝ) *
        (fderiv ℝ φ x (EuclideanSpace.single j 1) i +
          fderiv ℝ φ x (EuclideanSpace.single i 1) j))
      (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
    ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
  rw [hfun]
  exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
    (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
    (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))

/-- Pointwise bound `|A : D(φ)| ≤ matEntryNorm A * ‖fderiv ℝ φ x‖`. -/
lemma abs_frobInner_symGrad_le (A : Mat3) (L : E3 →L[ℝ] E3) :
    |frobInner A (Matrix.of fun i j =>
      (1 / 2 : ℝ) * (L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j))| ≤
      matEntryNorm A * ‖L‖ := by
  have hterm : ∀ i j : Fin 3,
      |A i j * ((1 / 2 : ℝ) * (L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j))| ≤
        |A i j| * ‖L‖ := by
    intro i j
    have hLj : |L (EuclideanSpace.single j 1) i| ≤ ‖L‖ := by
      calc |L (EuclideanSpace.single j 1) i| = ‖L (EuclideanSpace.single j 1) i‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖L (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖L‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ := L.le_opNorm _
        _ = ‖L‖ := by rw [norm_e3_single j, mul_one]
    have hLi : |L (EuclideanSpace.single i 1) j| ≤ ‖L‖ := by
      calc |L (EuclideanSpace.single i 1) j| = ‖L (EuclideanSpace.single i 1) j‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖L (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖L‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ := L.le_opNorm _
        _ = ‖L‖ := by rw [norm_e3_single i, mul_one]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j| ≤ 2 * ‖L‖ := by
      calc |L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j|
          ≤ |L (EuclideanSpace.single j 1) i| + |L (EuclideanSpace.single i 1) j| := abs_add_le _ _
        _ ≤ ‖L‖ + ‖L‖ := add_le_add hLj hLi
        _ = 2 * ‖L‖ := by ring
    have hhalf : (1 / 2 : ℝ) * |L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j| ≤ ‖L‖ := by
      linarith
    exact mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
  unfold frobInner matEntryNorm
  simp only [Matrix.of_apply, Finset.sum_mul]
  calc |∑ i : Fin 3, ∑ j : Fin 3,
        A i j * ((1 / 2 : ℝ) * (L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j))|
      ≤ ∑ i : Fin 3, |∑ j : Fin 3,
        A i j * ((1 / 2 : ℝ) * (L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        |A i j * ((1 / 2 : ℝ) * (L (EuclideanSpace.single j 1) i + L (EuclideanSpace.single i 1) j))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (|A i j| * ‖L‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

/-- Step 1 of Lemma 1: weak force balance extends from `C_c^∞` to compactly supported
globally Lipschitz vector fields `φ`. -/
theorem WeakForceBalance.lipschitz_test {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3}
    {B : E3 → E3} {p : E3 → ℝ} {f_body : E3 → E3}
    (h : WeakForceBalance μ₀ Ωs σ B p f_body)
    {φ : E3 → E3} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ) :
    ∫ x, frobInner (σ x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)) (symGrad φ x) =
      -∫ x, inner ℝ (f_body x) (φ x) := by
  let S : E3 → Mat3 := fun x => σ x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)
  have hS_entry : ∀ i j : Fin 3, Integrable (fun x => S x i j) volume := fun i j => by
    have hpij : Integrable (fun x => (p x • (1 : Mat3)) i j) volume := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa using h.hp_int
      · simp [hij]
    have h1 := ((h.hσ_int i j).sub hpij).add (integrable_maxwellTensor_entry h.hμ₀ h.hB_L2 i j)
    have hfun : (fun x => S x i j) =
        fun x => σ x i j - (p x • (1 : Mat3)) i j + maxwellTensor μ₀ (B x) i j := by
      ext x; simp [S]
    rwa [hfun]
  have hS_norm_int : Integrable (fun x => matEntryNorm (S x)) volume :=
    integrable_matEntryNorm hS_entry
  obtain ⟨η, hη1, hη2, hη3⟩ := exists_bumps
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport φ ⊆ Metric.closedBall 0 R :=
    (IsCompact.isBounded hs).subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ tsupport φ := fun y hy hm => by
    have h1 := hR hm; rw [mem_closedBall_zero_iff] at h1; linarith
  have hφ0 : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hout y hy)
  obtain ⟨Sc, hSc, hSout⟩ : ∃ Sc : Set E3, IsCompact Sc ∧ ∀ x, x ∉ Sc → R + 1 < ‖x‖ :=
    ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, fun x hx => by
      rw [mem_closedBall_zero_iff] at hx; exact not_le.1 hx⟩
  have hDb : ∀ y, ‖fderiv ℝ φ y‖ ≤ (K : ℝ) := fun y => norm_fderiv_le_of_lipschitz ℝ hφ
  have hDm : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    (measurable_fderiv ℝ φ).aestronglyMeasurable
  have hDloc : LocallyIntegrable (fderiv ℝ φ) volume :=
    (memLp_top_of_bound hDm (K : ℝ) (ae_of_all _ hDb)).locallyIntegrable le_top
  have hφloc : LocallyIntegrable φ volume := hφc.locallyIntegrable
  have hsm : ∀ k, ContDiff ℝ ∞ (mollify (η k) φ) := fun k => contDiff_mollify (η k) hφc
  have hfd : ∀ k x, fderiv ℝ (mollify (η k) φ) x = mollify (η k) (fderiv ℝ φ) x := fun k x =>
    (hasFDerivAt_mollify (η k) hφ hs x).fderiv
  have hsupp : ∀ k, HasCompactSupport (mollify (η k) φ) := fun k =>
    HasCompactSupport.intro hSc fun x hx => mollify_eq_zero (η k) (hη3 k) hφ0 (hSout x hx)
  have heq : ∀ k, ∫ x, frobInner (S x) (symGrad (mollify (η k) φ) x) =
      -∫ x, inner ℝ (f_body x) (mollify (η k) φ x) := fun k => h.hweak _ (hsm k) (hsupp k)
  -- Limit on the left
  have hL : Tendsto (fun k => ∫ x, frobInner (S x) (symGrad (mollify (η k) φ) x)) atTop
      (𝓝 (∫ x, frobInner (S x) (symGrad φ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => matEntryNorm (S x) * (K : ℝ))
      (fun k => aestronglyMeasurable_frobInner_symGrad fun i j => (hS_entry i j).aestronglyMeasurable)
      (hS_norm_int.mul_const (K : ℝ)) (fun k => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      have h1 := abs_frobInner_symGrad_le (S x) (fderiv ℝ (mollify (η k) φ) x)
      have h2 : ‖fderiv ℝ (mollify (η k) φ) x‖ ≤ (K : ℝ) := by
        rw [hfd k x]; exact norm_mollify_le (η k) hDb x
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (matEntryNorm_nonneg _))
    · filter_upwards [ae_tendsto_mollify hη1 hη2 hDloc] with x hx
      have hx' : Tendsto (fun k => fderiv ℝ (mollify (η k) φ) x) atTop (𝓝 (fderiv ℝ φ x)) :=
        hx.congr fun k => (hfd k x).symm
      have ht : ∀ i j : Fin 3,
          Tendsto (fun k => S x i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (mollify (η k) φ) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (mollify (η k) φ) x (EuclideanSpace.single i 1) j)))
            atTop (𝓝 (S x i j * ((1 / 2 : ℝ) *
            (fderiv ℝ φ x (EuclideanSpace.single j 1) i +
              fderiv ℝ φ x (EuclideanSpace.single i 1) j)))) := by
        intro i j
        have h2 := (((EuclideanSpace.proj i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).tendsto _).comp hx'
        have h3 := (((EuclideanSpace.proj j).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).tendsto _).comp hx'
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (h2.add h3))
      have hfun : ∀ (ψ : E3 → E3), frobInner (S x) (symGrad ψ x) =
          let f := fun i j => S x i j * ((1 / 2 : ℝ) *
            (fderiv ℝ ψ x (EuclideanSpace.single j 1) i +
              fderiv ℝ ψ x (EuclideanSpace.single i 1) j))
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        intro ψ; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
      simp only [hfun]
      exact (((ht 0 0).add (ht 0 1)).add (ht 0 2)).add
        (((ht 1 0).add (ht 1 1)).add (ht 1 2)) |>.add
        (((ht 2 0).add (ht 2 1)).add (ht 2 2))
  -- Limit on the right
  have hR_lim : Tendsto (fun k => -∫ x, inner ℝ (f_body x) (mollify (η k) φ x)) atTop
      (𝓝 (-∫ x, inner ℝ (f_body x) (φ x))) := by
    apply Tendsto.neg
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f_body x‖ * C)
      (fun k => continuous_inner.comp_aestronglyMeasurable
        (h.hf_int.aestronglyMeasurable.prodMk (hsm k).continuous.aestronglyMeasurable))
      (h.hf_int.norm.mul_const C) (fun k => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mollify_le (η k) hC x) (norm_nonneg _))
    · filter_upwards [ae_tendsto_mollify hη1 hη2 hφloc] with x hx
      exact (continuous_inner.tendsto (f_body x, φ x)).comp (tendsto_const_nhds.prodMk_nhds hx)
  exact tendsto_nhds_unique (hL.congr heq) hR_lim

/-- Smooth radial cutoff `χ_R : E3 → ℝ` equal to `1` on `‖x‖ ≤ R`, `0` on `‖x‖ ≥ 2R`,
with `0 ≤ χ_R ≤ 1` and `‖fderiv ℝ χ_R x‖ ≤ C_χ / R`. -/
private lemma exists_radial_cutoff :
    ∃ (χ : ℝ → E3 → ℝ) (Cχ : ℝ), 0 < Cχ ∧
      ∀ R : ℝ, 0 < R →
        ContDiff ℝ ∞ (χ R) ∧
        HasCompactSupport (χ R) ∧
        (∀ x, 0 ≤ χ R x ∧ χ R x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ R → χ R x = 1) ∧
        (∀ x, 2 * R ≤ ‖x‖ → χ R x = 0) ∧
        (∀ x, ‖fderiv ℝ (χ R) x‖ ≤ Cχ / R) := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbc : Continuous (fderiv ℝ (b : E3 → ℝ)) :=
    (b.contDiff (n := ⊤)).continuous_fderiv (by simp)
  have hbs : HasCompactSupport (fderiv ℝ (b : E3 → ℝ)) :=
    b.hasCompactSupport.fderiv ℝ
  obtain ⟨M, hM⟩ := hbc.bounded_above_of_compact_support hbs
  let Cχ := max M 1
  refine ⟨fun R x => b ((1 / R) • x), Cχ, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  intro R hR
  have hscale : ContDiff ℝ ∞ (fun x : E3 => (1 / R) • x) :=
    ((1 / R) • ContinuousLinearMap.id ℝ E3).contDiff
  refine ⟨(b.contDiff (n := ⊤)).comp hscale, ?_, ?_, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (2 * R)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : 2 < (1 / R) * ‖x‖ := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hR]; linarith
    exact this.le
  · intro x; exact ⟨b.nonneg, b.le_one⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_eq_div, div_le_one hR]
    exact hx
  · intro x hx
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_eq_div, le_div_iff₀ hR]
    linarith
  · intro x
    have h1 : HasFDerivAt (fun y : E3 => (1 / R) • y)
        ((1 / R) • ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).const_smul (1 / R)
    have h2 : HasFDerivAt (b : E3 → ℝ) (fderiv ℝ (b : E3 → ℝ) ((1 / R) • x)) ((1 / R) • x) :=
      ((b.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt
    have h3 := h2.comp x h1
    have hcomp : (fun y : E3 => (b : E3 → ℝ) ((1 / R) • y)) =
        (b : E3 → ℝ) ∘ fun y : E3 => (1 / R) • y := rfl
    change ‖fderiv ℝ (fun y : E3 => (b : E3 → ℝ) ((1 / R) • y)) x‖ ≤ Cχ / R
    rw [hcomp, h3.fderiv]
    calc ‖(fderiv ℝ (b : E3 → ℝ) ((1 / R) • x)).comp ((1 / R) • ContinuousLinearMap.id ℝ E3)‖
        ≤ ‖fderiv ℝ (b : E3 → ℝ) ((1 / R) • x)‖ * ‖(1 / R) • ContinuousLinearMap.id ℝ E3‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (1 / R) := by
          have hid : ‖(1 / R) • ContinuousLinearMap.id ℝ E3‖ ≤ 1 / R := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
          exact mul_le_mul (hM ((1 / R) • x)) hid (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
      _ ≤ Cχ / R := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (le_max_left M 1) hR.le

/-- Helper: multiplying a locally Lipschitz `v` by a compactly supported smooth scalar `c`
supported in `closedBall 0 R` gives a globally Lipschitz function. -/
private lemma lipschitzWith_smul_cutoff {c : E3 → ℝ} {v : E3 → E3} {R Mc : ℝ} {Kv : ℝ≥0}
    (hR : 0 < R) (hMc : 0 ≤ Mc)
    (hc_diff : Differentiable ℝ c)
    (hc_01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1)
    (hc_supp : ∀ x, R ≤ ‖x‖ → c x = 0)
    (hc_grad : ∀ x, ‖fderiv ℝ c x‖ ≤ Mc)
    (hv : LipschitzOnWith Kv v (Metric.closedBall 0 R)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => c x • v x) := by
  obtain ⟨Mv, hMv⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hv.continuousOn
  have hMv_nn : 0 ≤ Mv := (norm_nonneg (v 0)).trans (hMv 0 (by simp [hR.le]))
  have hc_lip : LipschitzWith ⟨Mc, hMc⟩ c :=
    lipschitzWith_of_nnnorm_fderiv_le hc_diff fun x => by
      exact NNReal.coe_le_coe.mp (show ((‖fderiv ℝ c x‖₊ : ℝ≥0) : ℝ) ≤ (⟨Mc, hMc⟩ : ℝ≥0) from
        by simpa using hc_grad x)
  have hKv_dist : ∀ x y, x ∈ Metric.closedBall (0 : E3) R → y ∈ Metric.closedBall (0 : E3) R →
      dist (v x) (v y) ≤ (Kv : ℝ) * dist x y := fun x y hx hy =>
    lipschitzOnWith_iff_dist_le_mul.mp hv x hx y hy
  refine ⟨⟨Mc, hMc⟩ * ⟨Mv, hMv_nn⟩ + Kv, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hcoef : ((⟨Mc, hMc⟩ * ⟨Mv, hMv_nn⟩ + Kv : ℝ≥0) : ℝ) = Mc * Mv + (Kv : ℝ) := rfl
  rw [hcoef]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · have hx' : x ∈ Metric.closedBall (0 : E3) R := by simpa [mem_closedBall_zero_iff] using hx
    have hy' : y ∈ Metric.closedBall (0 : E3) R := by simpa [mem_closedBall_zero_iff] using hy
    have h1 : c x • v x - c y • v y = (c x - c y) • v x + c y • (v x - v y) := by
      simp only [sub_smul, smul_sub]; abel
    rw [dist_eq_norm, h1]
    have h2 : ‖(c x - c y) • v x‖ ≤ Mc * Mv * dist x y := by
      rw [norm_smul, Real.norm_eq_abs]
      have hbd := hc_lip.dist_le_mul x y
      rw [Real.dist_eq] at hbd
      calc |c x - c y| * ‖v x‖ ≤ (Mc * dist x y) * Mv :=
            mul_le_mul hbd (hMv x hx') (norm_nonneg _) (by positivity)
        _ = Mc * Mv * dist x y := by ring
    have h3 : ‖c y • (v x - v y)‖ ≤ (Kv : ℝ) * dist x y := by
      rw [norm_smul, Real.norm_of_nonneg (hc_01 y).1]
      have hvd := hKv_dist x y hx' hy'
      rw [dist_eq_norm] at hvd
      calc c y * ‖v x - v y‖ ≤ 1 * ((Kv : ℝ) * dist x y) :=
            mul_le_mul (hc_01 y).2 hvd (norm_nonneg _) zero_le_one
        _ = (Kv : ℝ) * dist x y := one_mul _
    have htri := norm_add_le ((c x - c y) • v x) (c y • (v x - v y))
    linarith
  · have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    have hx' : x ∈ Metric.closedBall (0 : E3) R := by simpa [mem_closedBall_zero_iff] using hx
    have hcy : c y = 0 := hc_supp y hy_gt.le
    simp only [hcy, zero_smul, dist_zero_right, norm_smul, Real.norm_of_nonneg (hc_01 x).1]
    have hbd := hc_lip.dist_le_mul x y
    rw [hcy, Real.dist_eq, sub_zero, abs_of_nonneg (hc_01 x).1] at hbd
    have hle : c x * ‖v x‖ ≤ Mc * Mv * dist x y := by
      calc c x * ‖v x‖ ≤ (Mc * dist x y) * Mv :=
            mul_le_mul hbd (hMv x hx') (norm_nonneg _) (by positivity)
        _ = Mc * Mv * dist x y := by ring
    nlinarith [dist_nonneg (x := x) (y := y), Kv.coe_nonneg]
  · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
    have hy' : y ∈ Metric.closedBall (0 : E3) R := by simpa [mem_closedBall_zero_iff] using hy
    have hcx : c x = 0 := hc_supp x hx_gt.le
    simp only [hcx, zero_smul, dist_zero_left, norm_smul, Real.norm_of_nonneg (hc_01 y).1]
    have hbd := hc_lip.dist_le_mul x y
    rw [hcx, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hc_01 y).1] at hbd
    have hle : c y * ‖v y‖ ≤ Mc * Mv * dist x y := by
      calc c y * ‖v y‖ ≤ (Mc * dist x y) * Mv :=
            mul_le_mul hbd (hMv y hy') (norm_nonneg _) (by positivity)
        _ = Mc * Mv * dist x y := by ring
    nlinarith [dist_nonneg (x := x) (y := y), Kv.coe_nonneg]
  · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
    have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    simp only [hc_supp x hx_gt.le, hc_supp y hy_gt.le, zero_smul, dist_self]
    positivity

/-- Helper: a locally Lipschitz function on `E3` is differentiable almost everywhere (Rademacher). -/
private lemma ae_differentiableAt_of_locLip {v : E3 → E3}
    (hv : ∀ R : ℝ, 0 < R → ∃ K : NNReal, LipschitzOnWith K v (Metric.closedBall 0 R)) :
    ∀ᵐ x ∂(volume : Measure E3), DifferentiableAt ℝ v x := by
  obtain ⟨χ, Cχ, hCχ, hχ⟩ := exists_radial_cutoff
  have hcov : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E3),
      x ∈ Metric.ball (0 : E3) ((n : ℝ) + 1) → DifferentiableAt ℝ v x := by
    intro n
    have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hχn := hχ ((n : ℝ) + 1) hRn
    obtain ⟨Kv, hKv⟩ := hv (2 * ((n : ℝ) + 1)) (by positivity)
    obtain ⟨Kw, hKw⟩ := lipschitzWith_smul_cutoff (by positivity) (by positivity)
      (hχn.1.differentiable (by simp)) hχn.2.2.1 hχn.2.2.2.2.1 hχn.2.2.2.2.2 hKv
    filter_upwards [hKw.ae_differentiableAt] with x hxw hxin
    have heq : (fun y => χ ((n : ℝ) + 1) y • v y) =ᶠ[𝓝 x] v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxin] with y hy
      have hy' : ‖y‖ ≤ (n : ℝ) + 1 :=
        mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hy)
      simp [hχn.2.2.2.1 y hy']
    exact hxw.congr_of_eventuallyEq heq.symm
  filter_upwards [ae_all_iff.mpr hcov] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_ball_zero_iff]; linarith)

/-- Helper: Lipschitz on a closed ball implies uniform operator norm bound on `fderiv` on the
open ball. -/
lemma norm_fderiv_le_of_lipschitzOn {v : E3 → E3} {K : ℝ≥0} {R : ℝ}
    (hv : LipschitzOnWith K v (Metric.closedBall 0 R)) {x : E3} (hx : ‖x‖ < R) :
    ‖fderiv ℝ v x‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ v x
  · rw [ContinuousLinearMap.opNorm_le_iff K.coe_nonneg]
    intro w
    have hball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • w ∈ Metric.closedBall (0 : E3) R := by
      have hc : Continuous (fun t : ℝ => x + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : x + (0 : ℝ) • w ∈ Metric.ball (0 : E3) R := by
        rw [zero_smul, add_zero, mem_ball_zero_iff]; exact hx
      have hpre : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • w ∈ Metric.ball (0 : E3) R :=
        hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)
      exact hpre.mono fun _ ht => Metric.ball_subset_closedBall ht
    have hKv_dist := lipschitzOnWith_iff_dist_le_mul.mp hv
    have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * ‖v (x + t • w) - v x‖ ≤ (K : ℝ) * ‖w‖ := by
      filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
      have hdist := hKv_dist (x + t • w) ht x (by rw [mem_closedBall_zero_iff]; exact hx.le)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos.le] at hdist
      calc t⁻¹ * ‖v (x + t • w) - v x‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr htpos.le)
        _ = (K : ℝ) * ‖w‖ := by field_simp [htpos.ne']
    have hline : HasDerivAt (fun t : ℝ => v (x + t • w)) (fderiv ℝ v x w) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
        have h' := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
        convert h' using 1
        simp
      have h1 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • w) := by
        simpa using hd.hasFDerivAt
      exact h1.comp_hasDerivAt 0 h0
    have htend : Tendsto (fun t : ℝ => t⁻¹ * ‖v (x + t • w) - v x‖) (𝓝[>] 0)
        (𝓝 ‖fderiv ℝ v x w‖) := by
      have hd' := hline.tendsto_slope_zero_right
      refine hd'.norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact le_of_tendsto htend hle
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

/-- Dual gradient vector of a linear functional `L : E3 →L[ℝ] ℝ`. -/
private def gradVec (L : E3 →L[ℝ] ℝ) : E3 :=
  WithLp.toLp 2 (fun j : Fin 3 => L (EuclideanSpace.single j 1))

private lemma norm_gradVec_le (L : E3 →L[ℝ] ℝ) : ‖gradVec L‖ ≤ Real.sqrt 3 * ‖L‖ := by
  have hsq : ‖gradVec L‖ ^ 2 ≤ 3 * ‖L‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [gradVec, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hb : ∀ j : Fin 3, (L (EuclideanSpace.single j 1)) ^ 2 ≤ ‖L‖ ^ 2 := fun j => by
      have h1 : |L (EuclideanSpace.single j 1)| ≤ ‖L‖ := by
        calc |L (EuclideanSpace.single j 1)| = ‖L (EuclideanSpace.single j 1)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ := L.le_opNorm _
          _ = ‖L‖ := by rw [norm_e3_single j, mul_one]
      nlinarith [sq_abs (L (EuclideanSpace.single j 1)), norm_nonneg L,
        abs_nonneg (L (EuclideanSpace.single j 1))]
    linarith [hb 0, hb 1, hb 2]
  have h1 : ‖gradVec L‖ ≤ Real.sqrt (3 * ‖L‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (norm_nonneg L)] at h1
  exact h1

/-- Product rule contraction for symmetric `A`:
`A : D(c • v) = c * (A : D(v)) + vᵀ A (∇c)`. -/
private lemma frobInner_symGrad_smul {A : Mat3} (hA : A.IsHermitian) {c : E3 → ℝ} {v : E3 → E3}
    {x : E3} (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) :
    frobInner A (symGrad (fun y => c y • v y) x) =
      c x * frobInner A (symGrad v x) + quadForm A (v x) (gradVec (fderiv ℝ c x)) := by
  have hfd : fderiv ℝ (fun y => c y • v y) x =
      c x • fderiv ℝ v x + (fderiv ℝ c x).smulRight (v x) :=
    (hc.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  have hsym : ∀ i j : Fin 3, A i j = A j i := fun i j => by
    have h := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using h
  unfold frobInner symGrad quadForm gradVec
  simp [Matrix.of_apply, hfd, Fin.sum_univ_three]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  ring

/-- **Lemma 1 (Body-Force Form):** Weak force balance extends to any locally Lipschitz
vector field `v` with linear growth and bounded derivative outside a ball. -/
theorem WeakForceBalance.linearGrowthLip_test {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3}
    {B : E3 → E3} {p : E3 → ℝ} {f_body : E3 → E3}
    (h : WeakForceBalance μ₀ Ωs σ B p f_body)
    {v : E3 → E3} (hv : IsLinearGrowthLip v) :
    -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad v x)) + (∫ x, p x * divV v x) =
      (∫ x in Ωs, frobInner (σ x) (symGrad v x)) + (∫ x, inner ℝ (f_body x) (v x)) := by
  have hμ := h.hμ₀
  obtain ⟨hv_lip, C, R₁, hC, hR₁, hv_grow⟩ := hv
  obtain ⟨R₀, hR₀_sub⟩ := h.hΩ_bdd.subset_closedBall (0 : E3)
  obtain ⟨Ωf, hΩf_bdd, hf_supp⟩ := h.hf_bdd
  obtain ⟨Rf, hRf_sub⟩ := hΩf_bdd.subset_closedBall (0 : E3)
  let Rbase := max 1 (max R₁ (max (max R₀ Rf) 0 + 1))
  have hRbase_pos : 0 < Rbase := by positivity
  obtain ⟨χ, Cχ, hCχ, hχ⟩ := exists_radial_cutoff
  let S : E3 → Mat3 := fun x => σ x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)
  have hS_entry : ∀ i j : Fin 3, Integrable (fun x => S x i j) volume := fun i j => by
    have hpij : Integrable (fun x => (p x • (1 : Mat3)) i j) volume := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa using h.hp_int
      · simp [hij]
    have h1 := ((h.hσ_int i j).sub hpij).add (integrable_maxwellTensor_entry h.hμ₀ h.hB_L2 i j)
    have hfun : (fun x => S x i j) =
        fun x => σ x i j - (p x • (1 : Mat3)) i j + maxwellTensor μ₀ (B x) i j := by
      ext x; simp [S]
    rwa [hfun]
  have hS_norm_int : Integrable (fun x => matEntryNorm (S x)) volume :=
    integrable_matEntryNorm hS_entry
  have hS_sym : ∀ᵐ x ∂volume, (S x).IsHermitian := by
    filter_upwards [h.hσ_sym] with x hσx
    have hp1 : (p x • (1 : Mat3)).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    exact (hσx.sub hp1).add (maxwellTensor_isHermitian μ₀ (B x))
  have hv_ae_diff : ∀ᵐ x ∂volume, DifferentiableAt ℝ v x := ae_differentiableAt_of_locLip hv_lip
  obtain ⟨K₁, hK₁⟩ := hv_lip (R₁ + 1) (by positivity)
  let M_D := max (K₁ : ℝ) C
  have hMD_nn : 0 ≤ M_D := le_trans hC.le (le_max_right _ _)
  have hv_fderiv_bound : ∀ᵐ x ∂volume, ‖fderiv ℝ v x‖ ≤ M_D := by
    filter_upwards [hv_grow] with x hx
    by_cases hxR : R₁ ≤ ‖x‖
    · exact (hx hxR).2.trans (le_max_right _ _)
    · have hxlt : ‖x‖ < R₁ := lt_of_not_ge hxR
      exact (norm_fderiv_le_of_lipschitzOn hK₁ (by linarith)).trans (le_max_left _ _)
  let Rn : ℕ → ℝ := fun n => Rbase + (n : ℝ)
  have hRn_pos : ∀ n, 0 < Rn n := fun n => by positivity
  have hRn_ge_base : ∀ n, Rbase ≤ Rn n := fun n => le_add_of_nonneg_right (Nat.cast_nonneg n)
  let φ : ℕ → E3 → E3 := fun n x => χ (Rn n) x • v x
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := fun n =>
    (hχ (Rn n) (hRn_pos n)).2.1.smul_right
  have hφ_lip : ∀ n, ∃ Kn : ℝ≥0, LipschitzWith Kn (φ n) := by
    intro n
    have hχn := hχ (Rn n) (hRn_pos n)
    obtain ⟨Kv, hKv⟩ := hv_lip (2 * Rn n) (by positivity)
    exact lipschitzWith_smul_cutoff (by positivity) (by positivity)
      (hχn.1.differentiable (by simp)) hχn.2.2.1 hχn.2.2.2.2.1 hχn.2.2.2.2.2 hKv
  have heq_n : ∀ n, ∫ x, frobInner (S x) (symGrad (φ n) x) =
      -∫ x, inner ℝ (f_body x) (v x) := by
    intro n
    obtain ⟨Kn, hKn⟩ := hφ_lip n
    have hstep := h.lipschitz_test hKn (hφ_supp n)
    have hR_eq : ∫ x, inner ℝ (f_body x) (φ n x) = ∫ x, inner ℝ (f_body x) (v x) := by
      refine integral_congr_ae ?_
      filter_upwards [hf_supp] with x hfx
      by_cases hx : x ∈ Ωf
      · have hxR : ‖x‖ ≤ Rn n := by
          have h1 : ‖x‖ ≤ Rf := by simpa [mem_closedBall_zero_iff] using hRf_sub hx
          have h2 : Rf ≤ Rbase := by
            calc Rf ≤ max R₀ Rf := le_max_right _ _
              _ ≤ max (max R₀ Rf) 0 + 1 := by linarith [le_max_left (max R₀ Rf) 0]
              _ ≤ max R₁ (max (max R₀ Rf) 0 + 1) := le_max_right _ _
              _ ≤ Rbase := le_max_right _ _
          linarith [hRn_ge_base n]
        simp [φ, (hχ (Rn n) (hRn_pos n)).2.2.2.1 x hxR]
      · simp [hfx hx]
    rw [hR_eq] at hstep
    exact hstep
  let dom : E3 → ℝ := fun x =>
    matEntryNorm (S x) * M_D + (3 * Real.sqrt 3 * C * Cχ) * (|p x| + ‖B x‖ ^ 2 / (2 * μ₀))
  have hdom_int : Integrable dom volume := by
    have h1 : Integrable (fun x => matEntryNorm (S x) * M_D) volume := hS_norm_int.mul_const M_D
    have h2 : Integrable (fun x => |p x|) volume := h.hp_int.abs
    have h3 : Integrable (fun x => ‖B x‖ ^ 2 / (2 * μ₀)) volume :=
      (integrable_norm_sq_of_memLp h.hB_L2).div_const (2 * μ₀)
    exact h1.add ((h2.add h3).const_mul _)
  have hlim : Tendsto (fun n => ∫ x, frobInner (S x) (symGrad (φ n) x)) atTop
      (𝓝 (∫ x, frobInner (S x) (symGrad v x))) := by
    refine tendsto_integral_of_dominated_convergence dom
      (fun n => aestronglyMeasurable_frobInner_symGrad fun i j => (hS_entry i j).aestronglyMeasurable)
      hdom_int (fun n => ?_) ?_
    · have hχn := hχ (Rn n) (hRn_pos n)
      filter_upwards [hS_sym, hv_ae_diff, hv_fderiv_bound, hv_grow, h.hσ_supp] with
        x hSx hvdiff hDv hvg hσs
      have hχdiff : DifferentiableAt ℝ (χ (Rn n)) x := hχn.1.differentiable (by simp) x
      rw [Real.norm_eq_abs, frobInner_symGrad_smul hSx hχdiff hvdiff]
      have hterm1 : |χ (Rn n) x * frobInner (S x) (symGrad v x)| ≤ matEntryNorm (S x) * M_D := by
        rw [abs_mul, abs_of_nonneg (hχn.2.2.1 x).1]
        have h1 := abs_frobInner_symGrad_le (S x) (fderiv ℝ v x)
        have h2 : |frobInner (S x) (symGrad v x)| ≤ matEntryNorm (S x) * M_D :=
          h1.trans (mul_le_mul_of_nonneg_left hDv (matEntryNorm_nonneg _))
        calc χ (Rn n) x * |frobInner (S x) (symGrad v x)|
            ≤ 1 * (matEntryNorm (S x) * M_D) := mul_le_mul (hχn.2.2.1 x).2 h2 (abs_nonneg _) zero_le_one
          _ = matEntryNorm (S x) * M_D := one_mul _
      have hterm2 : |quadForm (S x) (v x) (gradVec (fderiv ℝ (χ (Rn n)) x))| ≤
          (3 * Real.sqrt 3 * C * Cχ) * (|p x| + ‖B x‖ ^ 2 / (2 * μ₀)) := by
        by_cases hx_lo : ‖x‖ < Rn n
        · have hconst : χ (Rn n) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])] with y hy
            exact hχn.2.2.2.1 y (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hy))
          have hfd0 : fderiv ℝ (χ (Rn n)) x = 0 := by
            rw [hconst.fderiv_eq, fderiv_const_apply]
          have hgv0 : gradVec (fderiv ℝ (χ (Rn n)) x) = 0 := by
            ext i; simp [gradVec, hfd0]
          rw [hgv0]; simp only [quadForm, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
          positivity
        · by_cases hx_hi : 2 * Rn n < ‖x‖
          · have hconst : χ (Rn n) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              have hopen : IsOpen {y : E3 | 2 * Rn n < ‖y‖} := isOpen_lt continuous_const continuous_norm
              filter_upwards [hopen.mem_nhds hx_hi] with y hy
              exact hχn.2.2.2.2.1 y (le_of_lt hy)
            have hfd0 : fderiv ℝ (χ (Rn n)) x = 0 := by
              rw [hconst.fderiv_eq, fderiv_const_apply]
            have hgv0 : gradVec (fderiv ℝ (χ (Rn n)) x) = 0 := by
              ext i; simp [gradVec, hfd0]
            rw [hgv0]; simp only [quadForm, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
            positivity
          · have hx_ge : Rn n ≤ ‖x‖ := le_of_not_gt hx_lo
            have hx_le : ‖x‖ ≤ 2 * Rn n := le_of_not_gt hx_hi
            have hx_not_Ω : x ∉ Ωs := by
              intro hm
              have h1 : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀_sub hm
              have h2 : R₀ + 1 ≤ Rbase := by
                calc R₀ + 1 ≤ max R₀ Rf + 1 := by linarith [le_max_left R₀ Rf]
                  _ ≤ max (max R₀ Rf) 0 + 1 := by linarith [le_max_left (max R₀ Rf) 0]
                  _ ≤ max R₁ (max (max R₀ Rf) 0 + 1) := le_max_right _ _
                  _ ≤ Rbase := le_max_right _ _
              linarith [hRn_ge_base n]
            have hx_R1 : R₁ ≤ ‖x‖ := by
              have h1 : R₁ ≤ Rbase := le_trans (le_max_left _ _) (le_max_right _ _)
              linarith [hRn_ge_base n]
            have hRn_ge_1 : 1 ≤ Rn n := le_trans (le_max_left _ _) (hRn_ge_base n)
            have hσ0 : σ x = 0 := hσs hx_not_Ω
            have hSx_eq : S x = (-p x) • (1 : Mat3) + maxwellTensor μ₀ (B x) := by
              simp [S, hσ0]
            let g := gradVec (fderiv ℝ (χ (Rn n)) x)
            have hquad_split : quadForm (S x) (v x) g =
                (-p x) * inner ℝ (v x) g + quadForm (maxwellTensor μ₀ (B x)) (v x) g := by
              rw [hSx_eq]
              simp only [quadForm, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
              norm_num
              ring
            rw [hquad_split]
            have hvp : |(-p x) * inner ℝ (v x) g| ≤ |p x| * ‖v x‖ * ‖g‖ := by
              rw [abs_mul, abs_neg, mul_assoc]
              exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v x) g) (abs_nonneg _)
            have hvB := abs_quadForm_maxwellTensor_le h.hμ₀ (B x) (v x) g
            have hvg_prod : ‖v x‖ * ‖g‖ ≤ 3 * Real.sqrt 3 * C * Cχ := by
              have hv_bd : ‖v x‖ ≤ C * (1 + 2 * Rn n) :=
                (hvg hx_R1).1.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
              have hg_bd : ‖g‖ ≤ Real.sqrt 3 * (Cχ / Rn n) :=
                (norm_gradVec_le _).trans
                  (mul_le_mul_of_nonneg_left (hχn.2.2.2.2.2 x) (Real.sqrt_nonneg _))
              calc ‖v x‖ * ‖g‖ ≤ (C * (1 + 2 * Rn n)) * (Real.sqrt 3 * (Cχ / Rn n)) :=
                    mul_le_mul hv_bd hg_bd (norm_nonneg _) (by positivity)
                _ = ((1 + 2 * Rn n) / Rn n) * (Real.sqrt 3 * C * Cχ) := by ring
                _ ≤ 3 * (Real.sqrt 3 * C * Cχ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    rw [div_le_iff₀ (hRn_pos n)]; linarith
                _ = 3 * Real.sqrt 3 * C * Cχ := by ring
            have hsum_le : |(-p x) * inner ℝ (v x) g + quadForm (maxwellTensor μ₀ (B x)) (v x) g| ≤
                (|p x| + ‖B x‖ ^ 2 / (2 * μ₀)) * (‖v x‖ * ‖g‖) := by
              calc |(-p x) * inner ℝ (v x) g + quadForm (maxwellTensor μ₀ (B x)) (v x) g|
                  ≤ |(-p x) * inner ℝ (v x) g| + |quadForm (maxwellTensor μ₀ (B x)) (v x) g| :=
                    abs_add_le _ _
                _ ≤ |p x| * ‖v x‖ * ‖g‖ + (‖B x‖ ^ 2 / (2 * μ₀)) * ‖v x‖ * ‖g‖ := add_le_add hvp hvB
                _ = (|p x| + ‖B x‖ ^ 2 / (2 * μ₀)) * (‖v x‖ * ‖g‖) := by ring
            calc |(-p x) * inner ℝ (v x) g + quadForm (maxwellTensor μ₀ (B x)) (v x) g|
                ≤ (|p x| + ‖B x‖ ^ 2 / (2 * μ₀)) * (3 * Real.sqrt 3 * C * Cχ) :=
                  hsum_le.trans (mul_le_mul_of_nonneg_left hvg_prod (by positivity))
              _ = (3 * Real.sqrt 3 * C * Cχ) * (|p x| + ‖B x‖ ^ 2 / (2 * μ₀)) := mul_comm _ _
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · filter_upwards [hv_ae_diff] with x _
      have hev : ∀ᶠ n : ℕ in atTop, frobInner (S x) (symGrad (φ n) x) = frobInner (S x) (symGrad v x) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hxlt : ‖x‖ < Rn n := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          dsimp only [Rn]; linarith
        have hloc : φ n =ᶠ[𝓝 x] v := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])] with y hy
          have hy' : ‖y‖ ≤ Rn n := mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hy)
          simp [φ, (hχ (Rn n) (hRn_pos n)).2.2.2.1 y hy']
        have hfd_eq : fderiv ℝ (φ n) x = fderiv ℝ v x := hloc.fderiv_eq
        simp [symGrad, hfd_eq]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hfinal : ∫ x, frobInner (S x) (symGrad v x) = -∫ x, inner ℝ (f_body x) (v x) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (heq_n n).symm)
  -- Split `S = σ - p • 1 + T_M` using integrability of each term
  have hint_term : ∀ (A : E3 → Mat3), (∀ i j : Fin 3, Integrable (fun x => A x i j) volume) →
      Integrable (fun x => frobInner (A x) (symGrad v x)) volume := by
    intro A hA
    have hAn := integrable_matEntryNorm hA
    have hm := aestronglyMeasurable_frobInner_symGrad (φ := v) fun i j => (hA i j).aestronglyMeasurable
    refine (hAn.mul_const M_D).mono' hm ?_
    filter_upwards [hv_fderiv_bound] with x hDv
    rw [Real.norm_eq_abs]
    exact (abs_frobInner_symGrad_le (A x) (fderiv ℝ v x)).trans
      (mul_le_mul_of_nonneg_left hDv (matEntryNorm_nonneg _))
  have hIσ := hint_term σ h.hσ_int
  have hIp := hint_term (fun x => p x • (1 : Mat3)) (fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa using h.hp_int
    · simp [hij])
  have hITM := hint_term (fun x => maxwellTensor μ₀ (B x)) (integrable_maxwellTensor_entry h.hμ₀ h.hB_L2)
  have hsplit : ∫ x, frobInner (S x) (symGrad v x) =
      (∫ x, frobInner (σ x) (symGrad v x)) - (∫ x, p x * divV v x) +
        (∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad v x)) := by
    have hfun : (fun x => frobInner (S x) (symGrad v x)) =
        fun x => (frobInner (σ x) (symGrad v x) - frobInner (p x • (1 : Mat3)) (symGrad v x)) +
          frobInner (maxwellTensor μ₀ (B x)) (symGrad v x) := by
      ext x; simp [S, frobInner_add_left, frobInner_sub_left]
    have hIσ_sub : Integrable (fun x => frobInner (σ x) (symGrad v x) -
        frobInner (p x • (1 : Mat3)) (symGrad v x)) volume := hIσ.sub hIp
    have h1 : ∫ x, frobInner (S x) (symGrad v x) =
        ((∫ x, frobInner (σ x) (symGrad v x)) - ∫ x, frobInner (p x • (1 : Mat3)) (symGrad v x)) +
          ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad v x) := by
      rw [hfun, integral_add hIσ_sub hITM, integral_sub hIσ hIp]
    have hp_eq : (fun x => frobInner (p x • (1 : Mat3)) (symGrad v x)) =
        fun x => p x * divV v x := by
      ext x; rw [frobInner_smul_left, frobInner_one_left]; rfl
    rwa [hp_eq] at h1
  have hσ_restrict : ∫ x, frobInner (σ x) (symGrad v x) =
      ∫ x in Ωs, frobInner (σ x) (symGrad v x) := by
    rw [← integral_indicator h.hΩ_meas]
    refine integral_congr_ae ?_
    filter_upwards [h.hσ_supp] with x hσs
    by_cases hx : x ∈ Ωs
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hσs hx]; simp [frobInner]
  rw [hsplit, hσ_restrict] at hfinal
  linarith

/-- **Lemma 1 (Static Form, Eq. 2.6):** For static equilibrium (H1)–(H3) and any locally
Lipschitz field `v` with linear growth and bounded derivative outside a ball,
`-(∫ T_M : D(v) dV) + (∫ p (∇ · v) dV) = ∫_{Ωs} σ : D(v) dV`. -/
theorem lemma1_cutoff {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p) {v : E3 → E3} (hv : IsLinearGrowthLip v) :
    -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad v x)) + (∫ x, p x * divV v x) =
      ∫ x in Ωs, frobInner (σ x) (symGrad v x) := by
  have h1 := h.linearGrowthLip_test hv
  simp only [inner_zero_left, integral_zero, add_zero] at h1
  exact h1

end MagnetStrength
