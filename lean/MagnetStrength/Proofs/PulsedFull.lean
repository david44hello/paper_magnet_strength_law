-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Pulsed
public import MagnetStrength.Proofs.SphericalFull
public import MagnetStrength.Proofs.Cylindrical
public import MagnetStrength.Proofs.Corollaries
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Full 3D Dynamic & Pulsed-Magnet Laws: Theorem 6(a) (Eq. 3.22) and Theorem 6(b) (Eq. 3.23)

Assembles the full 3D time-integrated pulsed-magnet ceilings directly from Lemma 1
(`WeakForceBalance.linearGrowthLip_test`), `centrifugal_inequality`, and
`double_time_integral_eq`, with zero external hypotheses:
1. Theorem 6(a), Eq. (3.22): exact finite-strain spherical pulsed law (zero small-strain
   approximation).
2. Theorem 6(b), Eq. (3.23): small-strain cylindrical Tresca pulsed law (both uniform density
   and general heterogeneous mass `M_s`), plus exact crossover time `τ_inertia`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

namespace MagnetStrength

/-! ## Instantaneous Body-Force Spherical & Cylindrical Virial Identities (Theorem 6, Step 1) -/

/-- Instantaneous finite-strain spherical virial balance with compactly supported body force
`f_body` (Theorem 6(a), Step 1):
`(∫_{B_R} (‖B‖² / (2 μ₀)) dV) + (∫_{r > R} (R/r)(B_r² / μ₀) dV)
  = (∫_{Ωs} (R/r)(tr σ - σ_{rr}) dV) + (R * ∫_{Ωs} ⟪f_body, e_r⟫ dV)`. -/
theorem spherical_dynamic_balance {μ₀ R : ℝ} (hR : 0 < R)
    {Ωs : Set E3} {σ : E3 → Mat3} {B f_body : E3 → E3}
    (h : WeakForceBalance μ₀ Ωs σ B (fun _ => 0) f_body)
    (hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖})
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Ωs → f_body x = 0) :
    (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
      (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B x) x ^ 2 / μ₀)) =
      (∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x)) +
      R * (∫ x in Ωs, inner ℝ (f_body x) (eR x)) := by
  have hcut := h.linearGrowthLip_test (isLinearGrowthLip_vSph hR)
  simp only [zero_mul, integral_zero, add_zero] at hcut
  have hμ := h.hμ₀
  have hzero : volume {x : E3 | ‖x‖ = R} = 0 := by
    have hsp : {x : E3 | ‖x‖ = R} = Metric.sphere (0 : E3) R := by
      ext x; simp [Metric.mem_sphere, dist_zero_right]
    rw [hsp]; exact Measure.addHaar_sphere volume 0 R
  have hball_meas : MeasurableSet (sphBall R) := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hext_meas : MeasurableSet {x : E3 | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hdisj : Disjoint (sphBall R) {x : E3 | R < ‖x‖} :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (show ‖_‖ < R from h1) (show R < ‖_‖ from h2)
  have hpart_ae : (sphBall R ∪ {x : E3 | R < ‖x‖} : Set E3) =ᵐ[volume] (Set.univ : Set E3) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) measure_empty, ?_⟩
    have hsub : (Set.univ : Set E3) \ (sphBall R ∪ {x : E3 | R < ‖x‖}) ⊆ {x : E3 | ‖x‖ = R} := by
      intro x hx; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inl hlt)
      · exact hx.2 (Or.inr hgt)
    exact measure_mono_null hsub hzero
  have hLip := lipschitzWith_vSph hR
  have hD_bd : ∀ x : E3, ‖fderiv ℝ (vSph R) x‖ ≤ 1 / R := fun x =>
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hTM_int : Integrable (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSph R) x)) volume := by
    have hM_norm : Integrable (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) volume := by
      have hfun : (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) = fun x =>
          (|maxwellTensor μ₀ (B x) 0 0| + |maxwellTensor μ₀ (B x) 0 1| + |maxwellTensor μ₀ (B x) 0 2|) +
          (|maxwellTensor μ₀ (B x) 1 0| + |maxwellTensor μ₀ (B x) 1 1| + |maxwellTensor μ₀ (B x) 1 2|) +
          (|maxwellTensor μ₀ (B x) 2 0| + |maxwellTensor μ₀ (B x) 2 1| + |maxwellTensor μ₀ (B x) 2 2|) := by
        ext x; simp [matEntryNorm, Fin.sum_univ_three]
      rw [hfun]
      have he := fun i j => (integrable_maxwellTensor_entry hμ h.hB_L2 i j).abs
      exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
        (((he 2 0).add (he 2 1)).add (he 2 2))
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (vSph R)) volume :=
      (measurable_fderiv ℝ (vSph R)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSph R) x)) volume := by
      apply AEStronglyMeasurable.neg
      have hterm : ∀ i j : Fin 3,
          AEStronglyMeasurable (fun x => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vSph R) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vSph R) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_meas
        have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
        exact (integrable_maxwellTensor_entry hμ h.hB_L2 i j).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul (h2.add h3))
      have hfun : (fun x => frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSph R) x)) = fun x =>
          let f := fun i j => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vSph R) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vSph R) x (EuclideanSpace.single i 1) j))
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
      rw [hfun]
      exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
        (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
        (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
    refine (hM_norm.mul_const (1 / R)).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_frobInner_symGrad_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD_bd x) (matEntryNorm_nonneg _))
  have hTM_split : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSph R) x)) =
      (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀ * R)) +
      (∫ x in {x : E3 | R < ‖x‖}, vecR (B x) x ^ 2 / (μ₀ * ‖x‖)) := by
    rw [← integral_neg, ← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hTM_int.integrableOn hTM_int.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hball_meas fun x hx => neg_frobInner_maxwell_vSph_ball hμ hR hx (B x)
    · exact setIntegral_congr_fun hext_meas fun x hx => neg_frobInner_maxwell_vSph_ext hμ hR hx (B x)
  have hσ_rhs : ∫ x in Ωs, frobInner (σ x) (symGrad (vSph R) x) =
      ∫ x in Ωs, (Matrix.trace (σ x) - compRR (σ x) x) / ‖x‖ := by
    refine setIntegral_congr_ae h.hΩ_meas ?_
    have hnot_eq : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by rw [ae_iff]; simpa using hzero
    filter_upwards [hnot_eq] with x hne hxΩ
    exact frobInner_stress_vSph_ext hR (lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)) (σ x)
  have hf_rhs : ∫ x, inner ℝ (f_body x) (vSph R x) =
      ∫ x in Ωs, inner ℝ (f_body x) (eR x) := by
    rw [← integral_indicator h.hΩ_meas]
    refine integral_congr_ae ?_
    have hnot_eq : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by rw [ae_iff]; simpa using hzero
    filter_upwards [hnot_eq, hf_supp] with x hne hfs
    by_cases hxΩ : x ∈ Ωs
    · rw [Set.indicator_of_mem hxΩ]
      have hgt : R < ‖x‖ := lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)
      simp [vSph, eR, not_le.mpr hgt]
    · rw [Set.indicator_of_notMem hxΩ, hfs hxΩ, inner_zero_left]
  rw [hTM_split, hσ_rhs, hf_rhs] at hcut
  have h1 : R * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀ * R)) =
      ∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hball_meas fun x _ => ?_
    field_simp [hμ.ne', hR.ne']
  have h2 : R * (∫ x in {x : E3 | R < ‖x‖}, vecR (B x) x ^ 2 / (μ₀ * ‖x‖)) =
      ∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B x) x ^ 2 / μ₀) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hx_pos : 0 < ‖x‖ := lt_trans hR hx
    field_simp [hμ.ne', hx_pos.ne']
  have h3 : R * (∫ x in Ωs, (Matrix.trace (σ x) - compRR (σ x) x) / ‖x‖) =
      ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (hbore hx)
    field_simp [hx_pos.ne']
  have hmul := congrArg (fun t => R * t) hcut
  linarith [hmul, h1, h2, h3]

/-- Instantaneous cylindrical dynamic virial balance with compactly supported body force
`f_body` (Theorem 6(b), Step 4):
`∫_{ρ < R_in} (B_z² / (2 μ₀)) / (π R_in²) dV + ∫_{ρ > R_in} (B_ρ² - B_φ²) / (2π μ₀ ρ²) dV
  = ∫_{Ωs} (σ_{φφ} - σ_{ρρ}) / (2π ρ²) dV + (1/(2π)) ∫_{Ωs} ⟪f_body, e_ρ⟫ / ρ dV`. -/
theorem cylindrical_dynamic_balance {μ₀ R_in : ℝ} (hR : 0 < R_in)
    {Ωs : Set E3} {σ : E3 → Mat3} {B f_body : E3 → E3}
    (h : WeakForceBalance μ₀ Ωs σ B (fun _ => 0) f_body)
    (hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x})
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Ωs → f_body x = 0) :
    (∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) +
      (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2)) =
      (∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)) +
      (1 / (2 * Real.pi)) * (∫ x in Ωs, inner ℝ (f_body x) (eRho x) / cylRho x) := by
  have hcut := h.linearGrowthLip_test (isLinearGrowthLip_vCyl hR)
  simp only [zero_mul, integral_zero, add_zero] at hcut
  have hzero := measure_cylSphere_zero hR
  have hμ := h.hμ₀
  have hpi := Real.pi_pos
  have hLip := lipschitzWith_vCyl hR
  have hcont_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have hbore_meas : MeasurableSet (cylBore R_in) := (isOpen_lt hcont_rho continuous_const).measurableSet
  have hext_meas : MeasurableSet (cylExt R_in) := (isOpen_lt continuous_const hcont_rho).measurableSet
  have hdisj : Disjoint (cylBore R_in) (cylExt R_in) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (show cylRho _ < R_in from h1) (show R_in < cylRho _ from h2)
  have hpart_ae : (cylBore R_in ∪ cylExt R_in : Set E3) =ᵐ[volume] (Set.univ : Set E3) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) measure_empty, ?_⟩
    have hsub : (Set.univ : Set E3) \ (cylBore R_in ∪ cylExt R_in) ⊆ {x : E3 | cylRho x = R_in} := by
      intro x hx; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inl hlt)
      · exact hx.2 (Or.inr hgt)
    exact measure_mono_null hsub hzero
  have hD_bd : ∀ x : E3, ‖fderiv ℝ (vCyl R_in) x‖ ≤ 1 / R_in ^ 2 := fun x =>
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hTM_int : Integrable (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vCyl R_in) x)) volume := by
    have hM_norm : Integrable (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) volume := by
      have hfun : (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) = fun x =>
          (|maxwellTensor μ₀ (B x) 0 0| + |maxwellTensor μ₀ (B x) 0 1| + |maxwellTensor μ₀ (B x) 0 2|) +
          (|maxwellTensor μ₀ (B x) 1 0| + |maxwellTensor μ₀ (B x) 1 1| + |maxwellTensor μ₀ (B x) 1 2|) +
          (|maxwellTensor μ₀ (B x) 2 0| + |maxwellTensor μ₀ (B x) 2 1| + |maxwellTensor μ₀ (B x) 2 2|) := by
        ext x; simp [matEntryNorm, Fin.sum_univ_three]
      rw [hfun]
      have he := fun i j => (integrable_maxwellTensor_entry hμ h.hB_L2 i j).abs
      exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
        (((he 2 0).add (he 2 1)).add (he 2 2))
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (vCyl R_in)) volume :=
      (measurable_fderiv ℝ (vCyl R_in)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vCyl R_in) x)) volume := by
      apply AEStronglyMeasurable.neg
      have hterm : ∀ i j : Fin 3,
          AEStronglyMeasurable (fun x => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vCyl R_in) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vCyl R_in) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_meas
        have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
        exact (integrable_maxwellTensor_entry hμ h.hB_L2 i j).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul (h2.add h3))
      have hfun : (fun x => frobInner (maxwellTensor μ₀ (B x)) (symGrad (vCyl R_in) x)) = fun x =>
          let f := fun i j => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vCyl R_in) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vCyl R_in) x (EuclideanSpace.single i 1) j))
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
      rw [hfun]
      exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
        (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
        (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
    refine (hM_norm.mul_const (1 / R_in ^ 2)).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_frobInner_symGrad_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD_bd x) (matEntryNorm_nonneg _))
  have hTM_split : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vCyl R_in) x)) =
      (∫ x in cylBore R_in, B x 2 ^ 2 / (μ₀ * R_in ^ 2)) +
      (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)) := by
    rw [← integral_neg, ← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hTM_int.integrableOn hTM_int.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hbore_meas fun x hx => neg_frobInner_maxwell_vCyl_bore hμ hR hx (B x)
    · exact setIntegral_congr_fun hext_meas fun x hx => neg_frobInner_maxwell_vCyl_ext hμ hR hx (B x)
  have hσ_rhs : ∫ x in Ωs, frobInner (σ x) (symGrad (vCyl R_in) x) =
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2 := by
    refine setIntegral_congr_ae h.hΩ_meas ?_
    have hnot_eq : ∀ᵐ x ∂volume, cylRho x ≠ R_in := by rw [ae_iff]; simpa using hzero
    filter_upwards [h.hσ_sym, hnot_eq] with x hσsym hne hxΩ
    exact frobInner_stress_vCyl_ext hR (lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)) hσsym
  have hf_rhs : ∫ x, inner ℝ (f_body x) (vCyl R_in x) =
      ∫ x in Ωs, inner ℝ (f_body x) (eRho x) / cylRho x := by
    rw [← integral_indicator h.hΩ_meas]
    refine integral_congr_ae ?_
    have hnot_eq : ∀ᵐ x ∂(volume : Measure E3), cylRho x ≠ R_in := by rw [ae_iff]; simpa using hzero
    filter_upwards [hnot_eq, hf_supp] with x hne hfs
    by_cases hxΩ : x ∈ Ωs
    · rw [Set.indicator_of_mem hxΩ]
      have hgt : R_in < cylRho x := lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)
      have hρ_pos : 0 < cylRho x := lt_trans hR hgt
      have hnotle : ¬ (x 0 ^ 2 + x 1 ^ 2 ≤ R_in ^ 2) := by
        have : R_in ^ 2 < cylRho x ^ 2 := by nlinarith [hR]
        linarith [cylRho_sq x]
      have hv_eq : vCyl R_in x = (1 / cylRho x) • eRho x := by
        ext i
        simp only [vCyl, eRho, hnotle, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
        have hρ2 := cylRho_sq x
        fin_cases i <;> simp [← hρ2] <;> field_simp [hρ_pos.ne']
      rw [hv_eq, inner_smul_right]; ring
    · rw [Set.indicator_of_notMem hxΩ, hfs hxΩ, inner_zero_left]
  rw [hTM_split, hσ_rhs, hf_rhs] at hcut
  have h1 : 2 * Real.pi * (∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) =
      ∫ x in cylBore R_in, B x 2 ^ 2 / (μ₀ * R_in ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hbore_meas fun x _ => ?_
    field_simp [hμ.ne', hpi.ne', hR.ne']
  have h2 : 2 * Real.pi * (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2)) =
      ∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hρ : 0 < cylRho x := lt_trans hR hx
    field_simp [hμ.ne', hpi.ne', hρ.ne']
  have h3 : 2 * Real.pi * (∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)) =
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
    have hρ : 0 < cylRho x := lt_of_lt_of_le hR (hbore hx)
    field_simp [hpi.ne', hρ.ne']
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  apply mul_left_cancel₀ h2pi_ne
  have h4 : 2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ x in Ωs, inner ℝ (f_body x) (eRho x) / cylRho x) =
      ∫ x in Ωs, inner ℝ (f_body x) (eRho x) / cylRho x := by field_simp [hpi.ne']
  linarith [hcut, h1, h2, h3, h4]

/-- Exact 3D cylindrical annular volume:
`volume.real (cylAnnulus R_in R_out L) = π L (R_out² - R_in²)`. -/
theorem volume_real_cylAnnulus {R_in R_out L : ℝ} (hRin : 0 < R_in)
    (hRout : R_in ≤ R_out) (hL : 0 ≤ L) :
    volume.real (cylAnnulus R_in R_out L) = Real.pi * L * (R_out ^ 2 - R_in ^ 2) := by
  have h1 := integral_cylAnnulus_radial hRin hRout hL (f := fun _ => (1 : ℝ)) continuousOn_const
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  have hfn : (fun r : ℝ => (1 : ℝ) * r) = fun r => r := by ext r; ring
  rw [hfn, integral_id]
  ring

/-- **Theorem 6(a) (Exact Finite-Strain Spherical Pulsed Law, Eq. 3.22):**
Given instantaneous dynamic spherical balance on `[0, τ]` (`τ > 0`) with `Ωs(t) ⊆ {r ≥ R}`,
and a `C²` total radial momentum function `R_mom(t) = ∫_{Ω₀} ρ_{m,0}(X) r(X, t) dV₀` starting
from rest (`R_mom'(0) = 0`) whose second derivative satisfies the centrifugal inequality
`∫_{Ωs(t)} ⟪f_body t x, e_r(x)⟫ dV ≤ R_mom''(t)` (guaranteed pointwise by `centrifugal_inequality`
and mass conservation `ρ_m dV = ρ_{m,0} dV₀`):
`(2/τ²) ∫₀^τ (τ - t) [⟨‖B‖²/(2 μ₀)⟩_{B_R} + (1/V_bore) ∫_{r > R} (R/r)(B_r²/μ₀) dV] dt
  ≤ (2/τ²) ∫₀^τ (τ - t) ((R/V_bore) ∫_{Ωs(t)} (tr σ - σ_{rr})/r dV) dt
    + (2 R / (τ² V_bore)) (R_mom(τ) - R_mom(0))`. -/
theorem thm_6a_finite_strain_pulsed {μ₀ R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    {Ωs : ℝ → Set E3} {σ : ℝ → E3 → Mat3} {B f_body : ℝ → E3 → E3}
    {R_mom R_mom' R_mom'' : ℝ → ℝ}
    (hbal : ∀ t ∈ Set.Icc 0 τ, WeakForceBalance μ₀ (Ωs t) (σ t) (B t) (fun _ => 0) (f_body t))
    (hbore : ∀ t ∈ Set.Icc 0 τ, Ωs t ⊆ {x : E3 | R ≤ ‖x‖})
    (hf_supp : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂volume, x ∉ Ωs t → f_body t x = 0)
    (hR' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt R_mom (R_mom' t) t)
    (hR'' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt R_mom' (R_mom'' t) t)
    (hR''_cont : ContinuousOn R_mom'' (Set.Icc 0 τ))
    (hrest : R_mom' 0 = 0)
    (hcentrif : ∀ t ∈ Set.Icc 0 τ, ∫ x in Ωs t, inner ℝ (f_body t x) (eR x) ≤ R_mom'' t)
    (hLHS_int : IntervalIntegrable (fun t => (τ - t) *
      ((∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) volume 0 τ)
    (hRHS_int : IntervalIntegrable (fun t => (τ - t) *
      (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x))) volume 0 τ) :
    let Vbore := volume.real (sphBall R)
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (1 / Vbore) * (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) ≤
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)))) +
    (2 * R / (τ ^ 2 * Vbore)) * (R_mom τ - R_mom 0) := by
  dsimp only
  have hVb_pos : 0 < volume.real (sphBall R) := by rw [volume_real_sphBall hR.le]; positivity
  have hR''_wt : IntervalIntegrable (fun t => (τ - t) * (R * R_mom'' t)) volume 0 τ := by
    have h1 : IntervalIntegrable (fun t => (τ - t) * R_mom'' t) volume 0 τ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hτ.le]
      exact (continuousOn_const.sub continuousOn_id).mul hR''_cont
    have hfn : (fun t => (τ - t) * (R * R_mom'' t)) = fun t => R * ((τ - t) * R_mom'' t) := by
      ext t; ring
    rw [hfn]; exact h1.const_mul R
  have hmono : ∫ t in (0 : ℝ)..τ, (τ - t) *
      ((∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀))) ≤
      ∫ t in (0 : ℝ)..τ, ((τ - t) *
        (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)) +
        (τ - t) * (R * R_mom'' t)) := by
    refine intervalIntegral.integral_mono_on hτ.le hLHS_int (hRHS_int.add hR''_wt) fun t ht => ?_
    have hinst := spherical_dynamic_balance hR (hbal t ht) (hbore t ht) (hf_supp t ht)
    have hct := hcentrif t ht
    have hwt : 0 ≤ τ - t := by linarith [ht.2]
    rw [hinst]
    have hle : (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)) +
        R * (∫ x in Ωs t, inner ℝ (f_body t x) (eR x)) ≤
        (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)) +
        R * R_mom'' t := by
      linarith [mul_le_mul_of_nonneg_left hct hR.le]
    have hmul := mul_le_mul_of_nonneg_left hle hwt
    linarith
  rw [intervalIntegral.integral_add hRHS_int hR''_wt] at hmono
  have hdbl : ∫ t in (0 : ℝ)..τ, (τ - t) * (R * R_mom'' t) = R * (R_mom τ - R_mom 0) := by
    have hfn : (fun t => (τ - t) * (R * R_mom'' t)) = fun t => R * ((τ - t) * R_mom'' t) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      double_time_integral_eq hτ.le hR' hR'' hR''_cont hrest]
  rw [hdbl] at hmono
  have hscale := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / (τ ^ 2 * volume.real (sphBall R)))
  -- Factor `1 / Vbore` out of both integrals
  have hL_eq : (2 / (τ ^ 2 * volume.real (sphBall R))) * ∫ t in (0 : ℝ)..τ, (τ - t) *
      ((∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀))) =
      (2 / τ ^ 2) * ∫ t in (0 : ℝ)..τ, (τ - t) *
        ((1 / volume.real (sphBall R)) * (∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
          (1 / volume.real (sphBall R)) * (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀))) := by
    have hfn : (fun t => (τ - t) *
        ((1 / volume.real (sphBall R)) * (∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
          (1 / volume.real (sphBall R)) * (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) =
        fun t => (1 / volume.real (sphBall R)) * ((τ - t) *
          ((∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
            (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    field_simp [hτ.ne', hVb_pos.ne']
  have hR_eq : (2 / (τ ^ 2 * volume.real (sphBall R))) *
      ((∫ t in (0 : ℝ)..τ, (τ - t) *
        (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x))) +
        R * (R_mom τ - R_mom 0)) =
      (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
        ((1 / volume.real (sphBall R)) *
          (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)))) +
      (2 * R / (τ ^ 2 * volume.real (sphBall R))) * (R_mom τ - R_mom 0) := by
    have hfn : (fun t => (τ - t) *
        ((1 / volume.real (sphBall R)) *
          (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)))) =
        fun t => (1 / volume.real (sphBall R)) * ((τ - t) *
          (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x))) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    field_simp [hτ.ne', hVb_pos.ne']
  linarith [hscale, hL_eq, hR_eq]

/-- **Theorem 6(b) (Small-Strain Cylindrical Tresca Pulsed Law, Eq. 3.23):**
Under linearized elastodynamics on a fixed domain `Ωs ⊆ cylAnnulus R_in R_out L`
(`0 < R_in ≤ R_out`, `L > 0`, `τ > 0`), with `B_φ = 0` on `{ρ > R_in}`, uniform Tresca yield
`σY ≥ 0`, and hoop-strain momentum `U(t) = ∫_{Ωs} ρ_m (u_ρ(x, t) / ρ) dV` starting from rest
(`U(0) = U'(0) = 0`) with `U(τ) ≤ ρ_m ε_max * volume.real (cylAnnulus R_in R_out L)`:
`(2/τ²) ∫₀^τ (τ - t) ((1/L) ∫_{ρ < R_in} (B_z² / (2 μ₀)) / (π R_in²) dV) dt
  ≤ σY ln(R_out / R_in) + ρ_m ε_max (R_out² - R_in²) / τ²`. -/
theorem thm_6b_cylindrical_pulsed {μ₀ R_in R_out L σY ρ_m ε_max τ : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L)
    (hσY : 0 ≤ σY) (hρm : 0 ≤ ρ_m) (hε : 0 ≤ ε_max) (hτ : 0 < τ)
    {Ωs : Set E3} {σ : ℝ → E3 → Mat3} {B f_body : ℝ → E3 → E3}
    {U U' U'' : ℝ → ℝ}
    (hbal : ∀ t ∈ Set.Icc 0 τ, WeakForceBalance μ₀ Ωs (σ t) (B t) (fun _ => 0) (f_body t))
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hf_supp : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂volume, x ∉ Ωs → f_body t x = 0)
    (hpoloidal : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B t x) x = 0)
    (hTresca : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ t x) σY)
    (hU' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt U (U' t) t)
    (hU'' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt U' (U'' t) t)
    (hU''_cont : ContinuousOn U'' (Set.Icc 0 τ))
    (hU0 : U 0 = 0) (hU'0 : U' 0 = 0)
    (hU_eq : ∀ t ∈ Set.Icc 0 τ, ∫ x in Ωs, inner ℝ (f_body t x) (eRho x) / cylRho x = U'' t)
    (hstrain : U τ ≤ ρ_m * ε_max * volume.real (cylAnnulus R_in R_out L))
    (hLHS_int : IntervalIntegrable (fun t => (τ - t) *
      ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))) volume 0 τ) :
    (2 / τ ^ 2) * ∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
    σY * Real.log (R_out / R_in) + ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / τ ^ 2 := by
  have hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x} := fun x hx => (hΩ_sub hx).1
  have hpi := Real.pi_pos
  -- Step 1: At each `t ∈ [0, τ]`, `(1/L) ∫_{bore} ≤ σY ln(R_out/R_in) + U''(t) / (2π L)`
  have hinst_le : ∀ t ∈ Set.Icc 0 τ,
      (1 / L) * (∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
        σY * Real.log (R_out / R_in) + (1 / (2 * Real.pi * L)) * U'' t := by
    intro t ht
    have hbt := hbal t ht
    have hμ := hbt.hμ₀
    have hid := cylindrical_dynamic_balance hRin hbt hbore (hf_supp t ht)
    rw [hU_eq t ht] at hid
    have hfringe : 0 ≤ ∫ x in cylExt R_in,
        (vecRho (B t x) x ^ 2 - vecPhi (B t x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpoloidal t ht] with x hφ0
      rw [hφ0, zero_pow (by norm_num : 2 ≠ 0), sub_zero]; positivity
    have hbore_le : ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) ≤
        (∫ x in Ωs, (compPhiPhi (σ t x) x - compRhoRho (σ t x) x) / (2 * Real.pi * cylRho x ^ 2)) +
        (1 / (2 * Real.pi)) * U'' t := by linarith
    -- Bound the stress term by `σY * L * ln(R_out / R_in)`
    have hann_meas : MeasurableSet (cylAnnulus R_in R_out L) := by
      have hc : Continuous cylRho :=
        Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
      have hz : Continuous (fun x : E3 => |x 2|) :=
        continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have heq : cylAnnulus R_in R_out L =
          ({x : E3 | R_in ≤ cylRho x} ∩ {x : E3 | cylRho x ≤ R_out}) ∩ {x : E3 | |x 2| ≤ L / 2} := by
        ext x; simp [cylAnnulus, and_assoc]
      rw [heq]
      exact ((isClosed_le continuous_const hc).measurableSet.inter
        (isClosed_le hc continuous_const).measurableSet).inter
        (isClosed_le hz continuous_const).measurableSet
    have hann_fin : volume (cylAnnulus R_in R_out L) < ⊤ := by
      have hsub : cylAnnulus R_in R_out L ⊆ Metric.closedBall (0 : E3) (R_out + L / 2) := by
        intro x ⟨_, hρ, hz⟩
        rw [mem_closedBall_zero_iff]
        have hsq : ‖x‖ ^ 2 ≤ (R_out + L / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ R_out ^ 2 := by rw [← cylRho_sq]; nlinarith [cylRho_nonneg x]
          have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
          nlinarith [le_trans hRin.le hRout]
        exact le_of_sq_le_sq hsq (by linarith [le_trans hRin.le hRout])
      exact lt_of_le_of_lt (measure_mono hsub) (measure_closedBall_lt_top (x := (0 : E3)))
    have hinv_ann : IntegrableOn (fun x : E3 => 1 / (2 * Real.pi * cylRho x ^ 2))
        (cylAnnulus R_in R_out L) volume := by
      have hc : Continuous cylRho :=
        Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
      refine (integrableOn_const (C := 1 / (2 * Real.pi * R_in ^ 2)) (hs := hann_fin.ne)).mono'
        (measurable_const.div (measurable_const.mul (hc.measurable.pow_const 2))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hann_meas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [cylRho_nonneg x]) hx.1) (by positivity))
    have hσ_le : ∫ x in Ωs, (compPhiPhi (σ t x) x - compRhoRho (σ t x) x) / (2 * Real.pi * cylRho x ^ 2) ≤
        σY * (L * Real.log (R_out / R_in)) := by
      have hnorm : |∫ x in Ωs, (compPhiPhi (σ t x) x - compRhoRho (σ t x) x) / (2 * Real.pi * cylRho x ^ 2)| ≤
          ∫ x in Ωs, σY * (1 / (2 * Real.pi * cylRho x ^ 2)) := by
        have h1 := norm_integral_le_of_norm_le
          (f := fun x => (compPhiPhi (σ t x) x - compRhoRho (σ t x) x) / (2 * Real.pi * cylRho x ^ 2))
          ((hinv_ann.mono_set hΩ_sub).const_mul σY) (by
          filter_upwards [ae_restrict_mem hbt.hΩ_meas, hTresca t ht] with x hxΩ hTx
          have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin (hbore hxΩ)
          have hba : compRhoRho (σ t x) x - compPhiPhi (σ t x) x ≤ σY :=
            quadForm_sub_le_of_tresca hTx (norm_eRho hρ_pos) (norm_ePhi hρ_pos)
          have hab : compPhiPhi (σ t x) x - compRhoRho (σ t x) x ≤ σY :=
            quadForm_sub_le_of_tresca hTx (norm_ePhi hρ_pos) (norm_eRho hρ_pos)
          have habs : |compPhiPhi (σ t x) x - compRhoRho (σ t x) x| ≤ σY :=
            abs_le.mpr ⟨by linarith, hab⟩
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * cylRho x ^ 2)]
          calc |compPhiPhi (σ t x) x - compRhoRho (σ t x) x| / (2 * Real.pi * cylRho x ^ 2)
              ≤ σY / (2 * Real.pi * cylRho x ^ 2) := div_le_div_of_nonneg_right habs (by positivity)
            _ = σY * (1 / (2 * Real.pi * cylRho x ^ 2)) := by ring)
        simpa [Real.norm_eq_abs] using h1
      have hmono := setIntegral_mono_set (hinv_ann.const_mul σY)
        (ae_of_all _ fun x => mul_nonneg hσY (one_div_nonneg.mpr
          (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _))))
        (Eventually.of_forall hΩ_sub)
      rw [integral_const_mul (μ := volume.restrict (cylAnnulus R_in R_out L)),
        integral_cylAnnulus_inv_rho_sq hRin hRout hL.le] at hmono
      exact (le_abs_self _).trans (hnorm.trans hmono)
    have hmul := mul_le_mul_of_nonneg_left (show ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) ≤
        σY * (L * Real.log (R_out / R_in)) + (1 / (2 * Real.pi)) * U'' t by linarith [hbore_le, hσ_le])
      (by positivity : (0 : ℝ) ≤ 1 / L)
    calc (1 / L) * (∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))
        ≤ (1 / L) * (σY * (L * Real.log (R_out / R_in)) + (1 / (2 * Real.pi)) * U'' t) := hmul
      _ = σY * Real.log (R_out / R_in) + (1 / (2 * Real.pi * L)) * U'' t := by
          field_simp [hL.ne', hpi.ne']
  -- Step 2: Integrate against `(2 / τ²) (τ - t)` over `[0, τ]`
  have hconst_int : IntervalIntegrable (fun t => (τ - t) * (σY * Real.log (R_out / R_in))) volume 0 τ :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  have hU_int : IntervalIntegrable (fun t => (τ - t) * ((1 / (2 * Real.pi * L)) * U'' t)) volume 0 τ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hτ.le]
    exact (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.mul hU''_cont)
  have hmono : ∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
      ∫ t in (0 : ℝ)..τ, ((τ - t) * (σY * Real.log (R_out / R_in)) +
        (τ - t) * ((1 / (2 * Real.pi * L)) * U'' t)) := by
    refine intervalIntegral.integral_mono_on hτ.le hLHS_int (hconst_int.add hU_int) fun t ht => ?_
    have hwt : 0 ≤ τ - t := by linarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left (hinst_le t ht) hwt
    linarith
  rw [intervalIntegral.integral_add hconst_int hU_int] at hmono
  have hI_const : ∫ t in (0 : ℝ)..τ, (τ - t) * (σY * Real.log (R_out / R_in)) =
      (τ ^ 2 / 2) * (σY * Real.log (R_out / R_in)) := by
    have hfn : (fun t => (τ - t) * (σY * Real.log (R_out / R_in))) =
        fun t => (σY * Real.log (R_out / R_in)) * (τ - t) := by ext t; ring
    have hsub_int : ∫ t in (0 : ℝ)..τ, (τ - t) = τ ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ => τ) (g := fun t => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp; ring
    rw [hfn, intervalIntegral.integral_const_mul, hsub_int]; ring
  have hI_U : ∫ t in (0 : ℝ)..τ, (τ - t) * ((1 / (2 * Real.pi * L)) * U'' t) =
      (1 / (2 * Real.pi * L)) * U τ := by
    have hfn : (fun t => (τ - t) * ((1 / (2 * Real.pi * L)) * U'' t)) =
        fun t => (1 / (2 * Real.pi * L)) * ((τ - t) * U'' t) := by ext t; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      double_time_integral_eq hτ.le hU' hU'' hU''_cont hU'0, hU0, sub_zero]
  rw [hI_const, hI_U] at hmono
  rw [volume_real_cylAnnulus hRin hRout hL.le] at hstrain
  have hU_bd : (1 / (2 * Real.pi * L)) * U τ ≤ (1 / 2 : ℝ) * ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hstrain (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi * L))
    have h2 : (1 / (2 * Real.pi * L)) * (ρ_m * ε_max * (Real.pi * L * (R_out ^ 2 - R_in ^ 2))) =
        (1 / 2 : ℝ) * ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) := by
      field_simp [hpi.ne', hL.ne']
    linarith
  have hscale := mul_le_mul_of_nonneg_left
    (show ∫ t in (0 : ℝ)..τ, (τ - t) *
        ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
        (τ ^ 2 / 2) * (σY * Real.log (R_out / R_in)) + (1 / 2 : ℝ) * ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) by
      linarith [hmono, hU_bd])
    (by positivity : (0 : ℝ) ≤ 2 / τ ^ 2)
  have hR_simp : (2 / τ ^ 2) * ((τ ^ 2 / 2) * (σY * Real.log (R_out / R_in)) +
      (1 / 2 : ℝ) * ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2)) =
      σY * Real.log (R_out / R_in) + ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / τ ^ 2 := by
    field_simp [hτ.ne']
  linarith

/-! ## Unconditional Lagrangian & Elastodynamic Upgrades (Zero Abstract Moment Hypotheses) -/

/-- **Theorem 6(a) — Unconditional Finite-Strain Lagrangian Spherical Pulsed Law (Eq. 3.22):**
Given an explicit `C²` Lagrangian motion `χ(X, t)` with velocity `v_lag(X, t)` and acceleration
`a_lag(X, t)` of a reference body `Ω₀` with mass density `ρ₀ ≥ 0`, starting from rest
(`v_lag(X, 0) = 0`), staying outside the bore (`R ≤ ‖χ(X, t)‖`), and obeying mass conservation
`∫_{Ωs(t)} ⟪f_body t x, e_r(x)⟫ dV = ∫_{Ω₀} ρ₀(X) ⟪a_lag(X, t), e_r(χ(X, t))⟫ dV₀`,
defines the exact radial mass-moment `R_mom(t) = ∫_{Ω₀} ρ₀(X) ‖χ(X, t)‖ dV₀`, derives
`R_mom'(0) = 0`, `R_mom''(t) ≥ ∫_{Ωs(t)} ⟪f_body t x, e_r(x)⟫ dV` via `centrifugal_inequality`
and differentiation under the integral sign, and proves Eq. (3.22) with zero abstract moment
hypotheses. -/
theorem thm_6a_lagrangian_finite_strain_pulsed {μ₀ R τ δ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hδ : 0 < δ)
    {Ω₀ : Set E3} {ρ₀ : E3 → ℝ} {χ v_lag a_lag : E3 → ℝ → E3}
    {Ωs : ℝ → Set E3} {σ : ℝ → E3 → Mat3} {B f_body : ℝ → E3 → E3}
    {M_v M_a : E3 → ℝ}
    (hbal : ∀ t ∈ Set.Icc 0 τ, WeakForceBalance μ₀ (Ωs t) (σ t) (B t) (fun _ => 0) (f_body t))
    (hbore : ∀ t ∈ Set.Icc 0 τ, Ωs t ⊆ {x : E3 | R ≤ ‖x‖})
    (hf_supp : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂volume, x ∉ Ωs t → f_body t x = 0)
    (hρ₀_nn : ∀ᵐ X ∂(volume.restrict Ω₀), 0 ≤ ρ₀ X)
    (hχ_out : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Set.Ioo (-δ) (τ + δ), R ≤ ‖χ X t‖)
    (hχ_v : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Set.Ioo (-δ) (τ + δ), HasDerivAt (χ X) (v_lag X t) t)
    (hv_a : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Set.Ioo (-δ) (τ + δ), HasDerivAt (v_lag X) (a_lag X t) t)
    (ha_cont : ∀ᵐ X ∂(volume.restrict Ω₀), ContinuousOn (a_lag X) (Set.Icc 0 τ))
    (hrest : ∀ᵐ X ∂(volume.restrict Ω₀), v_lag X 0 = 0)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ (volume.restrict Ω₀))
    (hχ_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun X => χ X t) (volume.restrict Ω₀))
    (hv_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun X => v_lag X t) (volume.restrict Ω₀))
    (ha_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun X => a_lag X t) (volume.restrict Ω₀))
    (hχ_int : ∀ t ∈ Set.Ioo (-δ) (τ + δ), IntegrableOn (fun X => ρ₀ X * ‖χ X t‖) Ω₀ volume)
    (hv_bd : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Set.Ioo (-δ) (τ + δ), ‖v_lag X t‖ ≤ M_v X)
    (ha_bd : ∀ᵐ X ∂(volume.restrict Ω₀), ∀ t ∈ Set.Ioo (-δ) (τ + δ), ‖a_lag X t‖ ≤ M_a X)
    (hMv_int : IntegrableOn (fun X => ρ₀ X * M_v X) Ω₀ volume)
    (hMa_int : IntegrableOn (fun X => ρ₀ X * (M_a X + M_v X ^ 2 / R)) Ω₀ volume)
    (hmass : ∀ t ∈ Set.Icc 0 τ,
      ∫ x in Ωs t, inner ℝ (f_body t x) (eR x) =
        ∫ X in Ω₀, ρ₀ X * inner ℝ (a_lag X t) (eR (χ X t)))
    (hLHS_int : IntervalIntegrable (fun t => (τ - t) *
      ((∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) volume 0 τ)
    (hRHS_int : IntervalIntegrable (fun t => (τ - t) *
      (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x))) volume 0 τ) :
    let Vbore := volume.real (sphBall R)
    let R_mom : ℝ → ℝ := fun t => ∫ X in Ω₀, ρ₀ X * ‖χ X t‖
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (1 / Vbore) * (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) ≤
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)))) +
    (2 * R / (τ ^ 2 * Vbore)) * (R_mom τ - R_mom 0) := by
  dsimp only
  let I := Set.Ioo (-δ) (τ + δ)
  have hI_open : IsOpen I := isOpen_Ioo
  have hsubI : Set.Icc 0 τ ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heR_meas : ∀ t ∈ I, AEStronglyMeasurable (fun X => eR (χ X t)) (volume.restrict Ω₀) := fun t ht => by
    have heq : (fun X => eR (χ X t)) = fun X => (1 * ‖χ X t‖⁻¹) • χ X t := by
      ext X; simp [eR, div_eq_mul_inv]
    rw [heq]
    exact (aestronglyMeasurable_const.mul (hχ_meas t ht).norm.aemeasurable.inv.aestronglyMeasurable).smul
      (hχ_meas t ht)
  have hv_in_meas : ∀ t ∈ I,
      AEStronglyMeasurable (fun X => ρ₀ X * inner ℝ (v_lag X t) (eR (χ X t))) (volume.restrict Ω₀) :=
    fun t ht => hρ₀_meas.mul ((hv_meas t ht).inner (heR_meas t ht))
  have ha_in_meas : ∀ t ∈ I,
      AEStronglyMeasurable (fun X => ρ₀ X * inner ℝ (a_lag X t) (eR (χ X t))) (volume.restrict Ω₀) :=
    fun t ht => hρ₀_meas.mul ((ha_meas t ht).inner (heR_meas t ht))
  have hR''_meas : ∀ t ∈ I,
      AEStronglyMeasurable (fun X => ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
        (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)) (volume.restrict Ω₀) := fun t ht => by
    have heq : (fun X => ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
        (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)) =
        fun X => ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
          (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) * ‖χ X t‖⁻¹) := by
      ext X; simp [div_eq_mul_inv]
    rw [heq]
    exact hρ₀_meas.mul (((ha_meas t ht).inner (heR_meas t ht)).add
      ((((hv_meas t ht).norm.pow 2).sub (((hv_meas t ht).inner (heR_meas t ht)).pow 2)).mul
        (hχ_meas t ht).norm.aemeasurable.inv.aestronglyMeasurable))
  let R_mom : ℝ → ℝ := fun t => ∫ X in Ω₀, ρ₀ X * ‖χ X t‖
  let R_mom' : ℝ → ℝ := fun t => ∫ X in Ω₀, ρ₀ X * inner ℝ (v_lag X t) (eR (χ X t))
  let R_mom'' : ℝ → ℝ := fun t => ∫ X in Ω₀, ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
    (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)
  -- Pointwise centrifugal derivatives and bounds for a.e. `X ∈ Ω₀`
  have hpt : ∀ᵐ X ∂(volume.restrict Ω₀),
      (∀ t ∈ I,
        HasDerivAt (fun s => ρ₀ X * ‖χ X s‖) (ρ₀ X * inner ℝ (v_lag X t) (eR (χ X t))) t ∧
        HasDerivAt (fun s => ρ₀ X * inner ℝ (v_lag X s) (eR (χ X s)))
          (ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
            (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)) t ∧
        ‖ρ₀ X * inner ℝ (v_lag X t) (eR (χ X t))‖ ≤ ρ₀ X * M_v X ∧
        ‖ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
          (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)‖ ≤
          ρ₀ X * (M_a X + M_v X ^ 2 / R) ∧
        ‖ρ₀ X * inner ℝ (a_lag X t) (eR (χ X t))‖ ≤ ρ₀ X * (M_a X + M_v X ^ 2 / R) ∧
        ρ₀ X * inner ℝ (a_lag X t) (eR (χ X t)) ≤
          ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
            (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)) := by
    filter_upwards [hρ₀_nn, hχ_out, hχ_v, hv_a, hv_bd, ha_bd] with X hρnn hXout hXv hva hvb hab
    intro t ht
    have hχ_pos : 0 < ‖χ X t‖ := lt_of_lt_of_le hR (hXout t ht)
    have hχ_ne : χ X t ≠ 0 := norm_pos_iff.mp hχ_pos
    have hloc : ∀ᶠ s in 𝓝 t, HasDerivAt (χ X) (v_lag X s) s :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs => hXv s hs
    have hc := centrifugal_inequality hχ_ne (hXv t ht) (hva t ht) hloc
    have heR1 : ‖eR (χ X t)‖ = 1 := by
      unfold eR; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hχ_pos.ne']
    have hv_in : |inner ℝ (v_lag X t) (eR (χ X t))| ≤ ‖v_lag X t‖ := by
      simpa [heR1] using abs_real_inner_le_norm (v_lag X t) (eR (χ X t))
    have ha_in : |inner ℝ (a_lag X t) (eR (χ X t))| ≤ ‖a_lag X t‖ := by
      simpa [heR1] using abs_real_inner_le_norm (a_lag X t) (eR (χ X t))
    have hcent_nn : 0 ≤ (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖ := by
      have hsq : (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2 ≤ ‖v_lag X t‖ ^ 2 := by
        nlinarith [sq_abs (inner ℝ (v_lag X t) (eR (χ X t))), abs_nonneg (inner ℝ (v_lag X t) (eR (χ X t))),
          norm_nonneg (v_lag X t)]
      exact div_nonneg (by linarith) hχ_pos.le
    have hcent_le : (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖ ≤ M_v X ^ 2 / R := by
      have hnum : ‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2 ≤ M_v X ^ 2 := by
        have h1 : ‖v_lag X t‖ ^ 2 ≤ M_v X ^ 2 := by nlinarith [hvb t ht, norm_nonneg (v_lag X t)]
        linarith [sq_nonneg (inner ℝ (v_lag X t) (eR (χ X t)))]
      calc (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖
          ≤ M_v X ^ 2 / ‖χ X t‖ := div_le_div_of_nonneg_right hnum hχ_pos.le
        _ ≤ M_v X ^ 2 / R := div_le_div_of_nonneg_left (sq_nonneg _) hR (hXout t ht)
    refine ⟨hc.1.const_mul (ρ₀ X), hc.2.1.const_mul (ρ₀ X), ?_, ?_, ?_,
      mul_le_mul_of_nonneg_left hc.2.2 hρnn⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρnn]
      exact mul_le_mul_of_nonneg_left (hv_in.trans (hvb t ht)) hρnn
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρnn]
      refine mul_le_mul_of_nonneg_left ?_ hρnn
      calc |inner ℝ (a_lag X t) (eR (χ X t)) +
              (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖|
          ≤ |inner ℝ (a_lag X t) (eR (χ X t))| +
              |(‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖| := abs_add_le _ _
        _ ≤ M_a X + M_v X ^ 2 / R := by
            rw [abs_of_nonneg hcent_nn]; linarith [ha_in.trans (hab t ht), hcent_le]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρnn]
      refine mul_le_mul_of_nonneg_left ?_ hρnn
      have hmv_nn : 0 ≤ M_v X ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
      linarith [ha_in.trans (hab t ht)]
  -- Differentiate `R_mom` and `R_mom'` under the integral sign
  have hR' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt R_mom (R_mom' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ.le] at ht
    have htI : t ∈ I := hsubI ht
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI_open.mem_nhds htI)
      (Filter.eventually_of_mem (hI_open.mem_nhds htI) fun s hs => (hχ_int s hs).aestronglyMeasurable)
      (hχ_int t htI) (hv_in_meas t htI)
      (hpt.mono fun X hX s hs => (hX s hs).2.2.1) hMv_int
      (hpt.mono fun X hX s hs => (hX s hs).1)).2
  have hv_int : ∀ t ∈ I, IntegrableOn (fun X => ρ₀ X * inner ℝ (v_lag X t) (eR (χ X t))) Ω₀ volume :=
    fun t ht => hMv_int.mono' (hv_in_meas t ht) (hpt.mono fun X hX => (hX t ht).2.2.1)
  have hR'' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt R_mom' (R_mom'' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ.le] at ht
    have htI : t ∈ I := hsubI ht
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI_open.mem_nhds htI)
      (Filter.eventually_of_mem (hI_open.mem_nhds htI) fun s hs => hv_in_meas s hs)
      (hv_int t htI) (hR''_meas t htI)
      (hpt.mono fun X hX s hs => (hX s hs).2.2.2.1) hMa_int
      (hpt.mono fun X hX s hs => (hX s hs).2.1)).2
  have hR''_cont : ContinuousOn R_mom'' (Set.Icc 0 τ) := by
    refine continuousOn_of_dominated (fun t ht => hR''_meas t (hsubI ht))
      (fun t ht => hpt.mono fun X hX => (hX t (hsubI ht)).2.2.2.1) hMa_int ?_
    filter_upwards [hχ_out, hχ_v, hv_a, ha_cont] with X hXout hXv hva haC
    have hχC : ContinuousOn (χ X) (Set.Icc 0 τ) := fun t ht =>
      (hXv t (hsubI ht)).continuousAt.continuousWithinAt
    have hvC : ContinuousOn (v_lag X) (Set.Icc 0 τ) := fun t ht =>
      (hva t (hsubI ht)).continuousAt.continuousWithinAt
    have heRC : ContinuousOn (fun t => eR (χ X t)) (Set.Icc 0 τ) := by
      unfold eR
      exact (continuousOn_const.div hχC.norm fun t ht =>
        (lt_of_lt_of_le hR (hXout t (hsubI ht))).ne').smul hχC
    exact continuousOn_const.mul ((haC.inner heRC).add
      (((hvC.norm.pow 2).sub ((hvC.inner heRC).pow 2)).div hχC.norm fun t ht =>
        (lt_of_lt_of_le hR (hXout t (hsubI ht))).ne'))
  have hR'0 : R_mom' 0 = 0 := by
    dsimp only [R_mom']
    have hzero : (fun X => ρ₀ X * inner ℝ (v_lag X 0) (eR (χ X 0))) =ᵐ[volume.restrict Ω₀] fun _ => (0 : ℝ) := by
      filter_upwards [hrest] with X hX; rw [hX, inner_zero_left, mul_zero]
    rw [integral_congr_ae hzero, integral_zero]
  have hcentrif : ∀ t ∈ Set.Icc 0 τ, ∫ x in Ωs t, inner ℝ (f_body t x) (eR x) ≤ R_mom'' t := by
    intro t ht
    rw [hmass t ht]
    have htI : t ∈ I := hsubI ht
    have hacc_int : IntegrableOn (fun X => ρ₀ X * inner ℝ (a_lag X t) (eR (χ X t))) Ω₀ volume :=
      hMa_int.mono' (ha_in_meas t htI) (hpt.mono fun X hX => (hX t htI).2.2.2.2.1)
    have hR''_int : IntegrableOn (fun X => ρ₀ X * (inner ℝ (a_lag X t) (eR (χ X t)) +
        (‖v_lag X t‖ ^ 2 - (inner ℝ (v_lag X t) (eR (χ X t))) ^ 2) / ‖χ X t‖)) Ω₀ volume :=
      hMa_int.mono' (hR''_meas t htI) (hpt.mono fun X hX => (hX t htI).2.2.2.1)
    exact integral_mono_ae hacc_int hR''_int (hpt.mono fun X hX => (hX t htI).2.2.2.2.2)
  exact thm_6a_finite_strain_pulsed hR hτ hbal hbore hf_supp hR' hR'' hR''_cont hR'0 hcentrif
    hLHS_int hRHS_int

/-- **Theorem 6(b) — Unconditional Small-Strain Elastodynamic Cylindrical Pulsed Law (Eq. 3.23):**
Given an explicit `C²` displacement field `u(x, t)` (with velocity `u_dot(x, t)` and acceleration
`u_ddot(x, t)`) on a fixed solid domain `Ωs ⊆ cylAnnulus R_in R_out L` of uniform mass density
`ρ_m ≥ 0`, starting undeformed and at rest (`u(x, 0) = 0`, `u_dot(x, 0) = 0`), obeying Newton's
second law `f_body t x = ρ_m • u_ddot x t` a.e. on `Ωs`, and satisfying the pointwise hoop-strain
bound `u_ρ(x, τ) / ρ ≤ ε_max` a.e. on `Ωs`, derives `U(t) = ∫_{Ωs} ρ_m (u_ρ(x, t)/ρ) dV` and
proves Eq. (3.23) with zero abstract hoop-strain-moment hypotheses. -/
theorem thm_6b_displacement_cylindrical_pulsed {μ₀ R_in R_out L σY ρ_m ε_max τ δ : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L)
    (hσY : 0 ≤ σY) (hρm : 0 ≤ ρ_m) (hε : 0 ≤ ε_max) (hτ : 0 < τ) (hδ : 0 < δ)
    {Ωs : Set E3} {σ : ℝ → E3 → Mat3} {B f_body : ℝ → E3 → E3}
    {u u_dot u_ddot : E3 → ℝ → E3} {M_v M_a : E3 → ℝ}
    (hbal : ∀ t ∈ Set.Icc 0 τ, WeakForceBalance μ₀ Ωs (σ t) (B t) (fun _ => 0) (f_body t))
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hf_supp : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂volume, x ∉ Ωs → f_body t x = 0)
    (hpoloidal : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B t x) x = 0)
    (hTresca : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ t x) σY)
    (hu_dot : ∀ᵐ x ∂(volume.restrict Ωs), ∀ t ∈ Set.Ioo (-δ) (τ + δ), HasDerivAt (u x) (u_dot x t) t)
    (hu_ddot : ∀ᵐ x ∂(volume.restrict Ωs), ∀ t ∈ Set.Ioo (-δ) (τ + δ), HasDerivAt (u_dot x) (u_ddot x t) t)
    (hu_ddot_cont : ∀ᵐ x ∂(volume.restrict Ωs), ContinuousOn (u_ddot x) (Set.Icc 0 τ))
    (hu0 : ∀ᵐ x ∂(volume.restrict Ωs), u x 0 = 0)
    (hu'0 : ∀ᵐ x ∂(volume.restrict Ωs), u_dot x 0 = 0)
    (hu_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun x => u x t) (volume.restrict Ωs))
    (hud_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun x => u_dot x t) (volume.restrict Ωs))
    (hudd_meas : ∀ t ∈ Set.Ioo (-δ) (τ + δ), AEStronglyMeasurable (fun x => u_ddot x t) (volume.restrict Ωs))
    (hu_int : ∀ t ∈ Set.Ioo (-δ) (τ + δ),
      IntegrableOn (fun x => ρ_m * (inner ℝ (u x t) (eRho x) / cylRho x)) Ωs volume)
    (hv_bd : ∀ᵐ x ∂(volume.restrict Ωs), ∀ t ∈ Set.Ioo (-δ) (τ + δ), ‖u_dot x t‖ ≤ M_v x)
    (ha_bd : ∀ᵐ x ∂(volume.restrict Ωs), ∀ t ∈ Set.Ioo (-δ) (τ + δ), ‖u_ddot x t‖ ≤ M_a x)
    (hMv_int : IntegrableOn M_v Ωs volume)
    (hMa_int : IntegrableOn M_a Ωs volume)
    (hnewton : ∀ t ∈ Set.Icc 0 τ, ∀ᵐ x ∂(volume.restrict Ωs), f_body t x = ρ_m • u_ddot x t)
    (hhoop : ∀ᵐ x ∂(volume.restrict Ωs), inner ℝ (u x τ) (eRho x) / cylRho x ≤ ε_max)
    (hLHS_int : IntervalIntegrable (fun t => (τ - t) *
      ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))) volume 0 τ) :
    (2 / τ ^ 2) * ∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
    σY * Real.log (R_out / R_in) + ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / τ ^ 2 := by
  let I := Set.Ioo (-δ) (τ + δ)
  have hI_open : IsOpen I := isOpen_Ioo
  have hsubI : Set.Icc 0 τ ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΩ_meas : MeasurableSet Ωs := (hbal 0 ⟨le_refl 0, hτ.le⟩).hΩ_meas
  have hc_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have heRho_meas : AEStronglyMeasurable eRho (volume.restrict Ωs) := by
    have heq : eRho = fun x : E3 =>
        (x 0 / cylRho x) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (x 1 / cylRho x) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext x i; fin_cases i <;> simp [eRho, EuclideanSpace.single]
    rw [heq]
    exact (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.div hc_rho.measurable).smul
      measurable_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.div hc_rho.measurable).smul
      measurable_const)).aestronglyMeasurable)
  let U : ℝ → ℝ := fun t => ∫ x in Ωs, ρ_m * (inner ℝ (u x t) (eRho x) / cylRho x)
  let U' : ℝ → ℝ := fun t => ∫ x in Ωs, ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)
  let U'' : ℝ → ℝ := fun t => ∫ x in Ωs, ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)
  have hU'_meas : ∀ t ∈ I,
      AEStronglyMeasurable (fun x => ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)) (volume.restrict Ωs) := fun t ht => by
    have heq : (fun x => ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)) =
        fun x => ρ_m * (inner ℝ (u_dot x t) (eRho x) * (cylRho x)⁻¹) := by ext x; simp [div_eq_mul_inv]
    rw [heq]
    exact aestronglyMeasurable_const.mul
      (((hud_meas t ht).inner heRho_meas).mul hc_rho.measurable.inv.aestronglyMeasurable)
  have hU''_meas : ∀ t ∈ I,
      AEStronglyMeasurable (fun x => ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)) (volume.restrict Ωs) := fun t ht => by
    have heq : (fun x => ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)) =
        fun x => ρ_m * (inner ℝ (u_ddot x t) (eRho x) * (cylRho x)⁻¹) := by ext x; simp [div_eq_mul_inv]
    rw [heq]
    exact aestronglyMeasurable_const.mul
      (((hudd_meas t ht).inner heRho_meas).mul hc_rho.measurable.inv.aestronglyMeasurable)
  have hpt : ∀ᵐ x ∂(volume.restrict Ωs),
      (∀ t ∈ I,
        HasDerivAt (fun s => ρ_m * (inner ℝ (u x s) (eRho x) / cylRho x))
          (ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)) t ∧
        HasDerivAt (fun s => ρ_m * (inner ℝ (u_dot x s) (eRho x) / cylRho x))
          (ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)) t ∧
        ‖ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)‖ ≤ (ρ_m / R_in) * M_v x ∧
        ‖ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)‖ ≤ (ρ_m / R_in) * M_a x) := by
    filter_upwards [ae_restrict_mem hΩ_meas, hu_dot, hu_ddot, hv_bd, ha_bd] with x hxΩ hud hudd hvb hab
    intro t ht
    have hρ_ge : R_in ≤ cylRho x := (hΩ_sub hxΩ).1
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin hρ_ge
    have he1 : ‖eRho x‖ = 1 := norm_eRho hρ_pos
    have hd1 : HasDerivAt (fun s => ρ_m * (inner ℝ (u x s) (eRho x) / cylRho x))
        (ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)) t := by
      have h1 := ((hud t ht).inner ℝ (hasDerivAt_const t (eRho x))).div_const (cylRho x)
      simpa using h1.const_mul ρ_m
    have hd2 : HasDerivAt (fun s => ρ_m * (inner ℝ (u_dot x s) (eRho x) / cylRho x))
        (ρ_m * (inner ℝ (u_ddot x t) (eRho x) / cylRho x)) t := by
      have h1 := ((hudd t ht).inner ℝ (hasDerivAt_const t (eRho x))).div_const (cylRho x)
      simpa using h1.const_mul ρ_m
    refine ⟨hd1, hd2, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρm, abs_div, abs_of_pos hρ_pos]
      have h1 : |inner ℝ (u_dot x t) (eRho x)| ≤ ‖u_dot x t‖ := by
        simpa [he1] using abs_real_inner_le_norm (u_dot x t) (eRho x)
      have hin : |inner ℝ (u_dot x t) (eRho x)| ≤ M_v x := h1.trans (hvb t ht)
      have hdiv : |inner ℝ (u_dot x t) (eRho x)| / cylRho x ≤ M_v x / R_in :=
        (div_le_div_of_nonneg_right hin hρ_pos.le).trans
          (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hin) hRin hρ_ge)
      calc ρ_m * (|inner ℝ (u_dot x t) (eRho x)| / cylRho x)
          ≤ ρ_m * (M_v x / R_in) := mul_le_mul_of_nonneg_left hdiv hρm
        _ = (ρ_m / R_in) * M_v x := by ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρm, abs_div, abs_of_pos hρ_pos]
      have h1 : |inner ℝ (u_ddot x t) (eRho x)| ≤ ‖u_ddot x t‖ := by
        simpa [he1] using abs_real_inner_le_norm (u_ddot x t) (eRho x)
      have hin : |inner ℝ (u_ddot x t) (eRho x)| ≤ M_a x := h1.trans (hab t ht)
      have hdiv : |inner ℝ (u_ddot x t) (eRho x)| / cylRho x ≤ M_a x / R_in :=
        (div_le_div_of_nonneg_right hin hρ_pos.le).trans
          (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hin) hRin hρ_ge)
      calc ρ_m * (|inner ℝ (u_ddot x t) (eRho x)| / cylRho x)
          ≤ ρ_m * (M_a x / R_in) := mul_le_mul_of_nonneg_left hdiv hρm
        _ = (ρ_m / R_in) * M_a x := by ring
  have hU' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt U (U' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ.le] at ht
    have htI : t ∈ I := hsubI ht
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI_open.mem_nhds htI)
      (Filter.eventually_of_mem (hI_open.mem_nhds htI) fun s hs => (hu_int s hs).aestronglyMeasurable)
      (hu_int t htI) (hU'_meas t htI)
      (hpt.mono fun x hx s hs => (hx s hs).2.2.1) (hMv_int.const_mul (ρ_m / R_in))
      (hpt.mono fun x hx s hs => (hx s hs).1)).2
  have hU'_int : ∀ t ∈ I, IntegrableOn (fun x => ρ_m * (inner ℝ (u_dot x t) (eRho x) / cylRho x)) Ωs volume :=
    fun t ht => (hMv_int.const_mul (ρ_m / R_in)).mono' (hU'_meas t ht) (hpt.mono fun x hx => (hx t ht).2.2.1)
  have hU'' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt U' (U'' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ.le] at ht
    have htI : t ∈ I := hsubI ht
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI_open.mem_nhds htI)
      (Filter.eventually_of_mem (hI_open.mem_nhds htI) fun s hs => hU'_meas s hs)
      (hU'_int t htI) (hU''_meas t htI)
      (hpt.mono fun x hx s hs => (hx s hs).2.2.2) (hMa_int.const_mul (ρ_m / R_in))
      (hpt.mono fun x hx s hs => (hx s hs).2.1)).2
  have hU''_cont : ContinuousOn U'' (Set.Icc 0 τ) := by
    refine continuousOn_of_dominated (fun t ht => hU''_meas t (hsubI ht))
      (fun t ht => hpt.mono fun x hx => (hx t (hsubI ht)).2.2.2) (hMa_int.const_mul (ρ_m / R_in)) ?_
    filter_upwards [hu_ddot_cont] with x hxc
    exact continuousOn_const.mul ((hxc.inner continuousOn_const).div_const (cylRho x))
  have hU0 : U 0 = 0 := by
    dsimp only [U]
    have h0 : (fun x => ρ_m * (inner ℝ (u x 0) (eRho x) / cylRho x)) =ᵐ[volume.restrict Ωs] fun _ => (0 : ℝ) := by
      filter_upwards [hu0] with x hx; rw [hx, inner_zero_left, zero_div, mul_zero]
    rw [integral_congr_ae h0, integral_zero]
  have hU'0 : U' 0 = 0 := by
    dsimp only [U']
    have h0 : (fun x => ρ_m * (inner ℝ (u_dot x 0) (eRho x) / cylRho x)) =ᵐ[volume.restrict Ωs] fun _ => (0 : ℝ) := by
      filter_upwards [hu'0] with x hx; rw [hx, inner_zero_left, zero_div, mul_zero]
    rw [integral_congr_ae h0, integral_zero]
  have hU_eq : ∀ t ∈ Set.Icc 0 τ, ∫ x in Ωs, inner ℝ (f_body t x) (eRho x) / cylRho x = U'' t := by
    intro t ht
    refine integral_congr_ae ?_
    filter_upwards [hnewton t ht] with x hnx
    rw [hnx, inner_smul_left, RCLike.conj_to_real]; ring
  have hstrain : U τ ≤ ρ_m * ε_max * volume.real (cylAnnulus R_in R_out L) := by
    have hann_fin : volume (cylAnnulus R_in R_out L) < ⊤ := by
      have hsub : cylAnnulus R_in R_out L ⊆ Metric.closedBall (0 : E3) (R_out + L / 2) := by
        intro x ⟨_, hρ, hz⟩
        rw [mem_closedBall_zero_iff]
        have hsq : ‖x‖ ^ 2 ≤ (R_out + L / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ R_out ^ 2 := by rw [← cylRho_sq]; nlinarith [cylRho_nonneg x]
          have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
          nlinarith [le_trans hRin.le hRout]
        exact le_of_sq_le_sq hsq (by linarith [le_trans hRin.le hRout])
      exact lt_of_le_of_lt (measure_mono hsub) (measure_closedBall_lt_top (x := (0 : E3)))
    have hΩ_fin : volume Ωs < ⊤ := lt_of_le_of_lt (measure_mono hΩ_sub) hann_fin
    have h1 : U τ ≤ ∫ _x in Ωs, (ρ_m * ε_max) := by
      refine integral_mono_ae (hu_int τ (hsubI ⟨hτ.le, le_refl τ⟩))
        (integrableOn_const (hs := hΩ_fin.ne)) ?_
      filter_upwards [hhoop] with x hx
      exact mul_le_mul_of_nonneg_left hx hρm
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have hvol_le : volume.real Ωs ≤ volume.real (cylAnnulus R_in R_out L) :=
      measureReal_mono hΩ_sub hann_fin.ne
    calc U τ ≤ ρ_m * ε_max * volume.real Ωs := h1
      _ ≤ ρ_m * ε_max * volume.real (cylAnnulus R_in R_out L) :=
          mul_le_mul_of_nonneg_left hvol_le (mul_nonneg hρm hε)
  exact thm_6b_cylindrical_pulsed hRin hRout hL hσY hρm hε hτ hbal hΩ_sub hf_supp hpoloidal hTresca
    hU' hU'' hU''_cont hU0 hU'0 hU_eq hstrain hLHS_int

end MagnetStrength
