-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Magnetar
public import MagnetStrength.Proofs.SphericalFull

/-!
# Theorem 7(b): Full 3D Axisymmetric Twist-Torque Identity and Bound (Eq. 3.27)

Proves directly from Lemma 1 (zero stratification assumption, arbitrary axisymmetric
gravitational potential `Φ(r, θ)` and arbitrary axisymmetric steady rotation
`ρ_m Ω(ρ, z)² ρ e_ρ`):
1. The purely azimuthal twist field `v_ω(x) = ω(‖x‖)(-x₁, x₀, 0)` is globally divergence-free
   (`divV (vOmega ω) x = 0`) and orthogonal to both `e_r(x)` and `e_ρ(x)` everywhere.
2. Its symmetric gradient contracts with any symmetric `A` as
   `A : D(v_ω) = ω'(r) * ρ * A_{rφ}` and with `T_M` as `T_M : D(v_ω) = ω'(r) * ρ * (B_r B_φ / μ₀)`.
3. Weak magnetar equilibrium tested against `v_ω` yields the exact radial twist-torque identity
   `∫_{Ω_crust} ψ(r) ρ (τ_{rφ} + B_r B_φ / μ₀) dV = 0` for every smooth `ψ` supported in
   `(R_c, R_*)`, which together with `thm_7b_twist_angular_and_shear` gives the exact `π² τ_max`
   twist-torque ceiling (Eq. 3.27).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-- `rotZ` is a bounded linear map `E3 →L[ℝ] E3`. -/
def rotZCLM : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotZ
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotZ]; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [rotZ] }

lemma rotZCLM_apply (x : E3) : rotZCLM x = rotZ x := rfl

/-- `vOmega om` is orthogonal to both `eR x` and `eRho x` everywhere (eliminating axisymmetric
centrifugal forces and radial gravity identically!). -/
lemma inner_eR_vOmega (om : ℝ → ℝ) (x : E3) : inner ℝ (eR x) (vOmega om x) = 0 := by
  unfold vOmega eR rotZ
  simp [inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  exact Or.inr (Or.inr (by ring))

lemma inner_eRho_vOmega (om : ℝ → ℝ) (x : E3) : inner ℝ (eRho x) (vOmega om x) = 0 := by
  unfold vOmega eRho rotZ
  simp [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  exact Or.inr (by ring)

/-- Explicit Fréchet derivative of `vOmega om` at any point `x ≠ 0` where `om` has derivative `ψ ‖x‖`. -/
lemma hasFDerivAt_vOmega {om ψ : ℝ → ℝ} {x : E3} (hx : 0 < ‖x‖)
    (hω : HasDerivAt om (ψ ‖x‖) ‖x‖) :
    HasFDerivAt (vOmega om)
      (om ‖x‖ • rotZCLM + ((ψ ‖x‖ / ‖x‖) • innerSL ℝ x).smulRight (rotZ x)) x := by
  have hnorm_fd : HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun y : E3 => inner ℝ y y) ((2 : ℝ) • innerSL ℝ x) x := by
      have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      have hL : fderivInnerCLM ℝ (id x, id x) ∘SL
          (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3) =
          (2 : ℝ) • innerSL ℝ x := by
        ext w; simp; linarith [real_inner_comm x w]
      rw [hL] at h1
      exact h1
    have hsqrt := hsq.sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
    have hfun : (fun y : E3 => Real.sqrt (inner ℝ y y)) = fun y : E3 => ‖y‖ := by
      ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
    rw [hfun] at hsqrt
    have hL : (1 / (2 * Real.sqrt (inner ℝ x x))) • ((2 : ℝ) • innerSL ℝ x) = (1 / ‖x‖) • innerSL ℝ x := by
      ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hx.le]; simp; field_simp [hx.ne']
    rw [hL] at hsqrt; exact hsqrt
  have hω_fd : HasFDerivAt (fun y : E3 => om ‖y‖) ((ψ ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
    have h1 := hω.comp_hasFDerivAt x hnorm_fd
    have hL : ψ ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x) = (ψ ‖x‖ / ‖x‖) • innerSL ℝ x := by
      ext w; simp; ring
    rw [hL] at h1; exact h1
  have hprod := hω_fd.smul (rotZCLM.hasFDerivAt (x := x))
  have hfn : ((fun y : E3 => om ‖y‖) • (rotZCLM : E3 → E3)) = vOmega om := rfl
  rw [hfn] at hprod
  exact hprod

/-- `vOmega om` is divergence-free at every `x ≠ 0` where `om` is differentiable. -/
lemma divV_vOmega {om ψ : ℝ → ℝ} {x : E3} (hx : 0 < ‖x‖) (hω : HasDerivAt om (ψ ‖x‖) ‖x‖) :
    divV (vOmega om) x = 0 := by
  have hfd := (hasFDerivAt_vOmega hx hω).fderiv
  have hinner : ∀ k : Fin 3, inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := fun k => by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  unfold divV symGrad
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hfd, Fin.sum_univ_three]
  simp [rotZCLM_apply, rotZ, hinner, EuclideanSpace.single]
  ring

/-- Stress contraction with `vOmega om`: for any symmetric `A : Mat3` and `cylRho x > 0`,
`A : D(v_ω) = ψ(‖x‖) * cylRho x * A_{rφ}`. -/
lemma frobInner_sym_vOmega {om ψ : ℝ → ℝ} {x : E3} (hx : 0 < cylRho x)
    (hω : HasDerivAt om (ψ ‖x‖) ‖x‖) {A : Mat3} (hA : A.IsHermitian) :
    frobInner A (symGrad (vOmega om) x) = ψ ‖x‖ * cylRho x * compRPhi A x := by
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hr_pos : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := by linarith [sq_pos_of_pos hx, sq_nonneg (x 2)]
    nlinarith [norm_nonneg x]
  have hfd := (hasFDerivAt_vOmega hr_pos hω).fderiv
  have hinner : ∀ k : Fin 3, inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := fun k => by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  have hsym : ∀ i j : Fin 3, A i j = A j i := fun i j => by
    have h := congrFun (congrFun hA j) i; simpa [Matrix.conjTranspose_apply] using h
  unfold frobInner symGrad compRPhi quadForm eR ePhi
  simp only [Matrix.of_apply, hfd, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.sum_univ_three]
  simp [rotZCLM_apply, rotZ, hinner, EuclideanSpace.single]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  field_simp [hr_pos.ne', hx.ne']
  ring

/-- Maxwell stress contraction with `vOmega om`:
`T_M : D(v_ω) = ψ(‖x‖) * cylRho x * (B_r B_φ / μ₀)`. -/
lemma frobInner_maxwell_vOmega {μ₀ : ℝ} (hμ : 0 < μ₀) {om ψ : ℝ → ℝ} {x : E3}
    (hx : 0 < cylRho x) (hω : HasDerivAt om (ψ ‖x‖) ‖x‖) (B : E3) :
    frobInner (maxwellTensor μ₀ B) (symGrad (vOmega om) x) =
      ψ ‖x‖ * cylRho x * (vecR B x * vecPhi B x / μ₀) := by
  rw [frobInner_sym_vOmega hx hω (maxwellTensor_isHermitian μ₀ B)]
  congr 1
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hr_pos : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := by linarith [sq_pos_of_pos hx, sq_nonneg (x 2)]
    nlinarith [norm_nonneg x]
  unfold compRPhi quadForm maxwellTensor vecR vecPhi eR ePhi
  simp only [Matrix.of_apply, PiLp.smul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, WithLp.ofLp_toLp, Fin.sum_univ_three]
  norm_num
  field_simp [hμ.ne', hr_pos.ne', hx.ne']
  ring

/-- **Theorem 7(b) (Exact 3D Axisymmetric Twist-Torque Identity & `π² τ_max` Ceiling, Eq. 3.27):**
For any weak magnetar equilibrium with `Ω_crust = sphShell R_c R_*` (`0 < R_c < R_*`),
axisymmetric body force orthogonal to `v_ω` (covering arbitrary axisymmetric gravity `∇Φ(r, θ)`
and arbitrary steady axisymmetric rotation `ρ_m Ω(ρ, z)² ρ e_ρ`, with zero stratification
assumption), and any `C¹` radial twist profile `ω(r)` vanishing on `[0, R_c]` and constant on
`[R_*, ∞)` with derivative `ψ(r)`:
`∫_{Ω_crust} ψ(‖x‖) * cylRho x * (τ_{rφ} + B_r B_φ / μ₀) dV = 0`. -/
theorem thm_7b_axisymmetric_twist {μ₀ R_c R_star : ℝ}
    (hRc : 0 < R_c) (hRle : R_c ≤ R_star)
    {τ_el : E3 → Mat3} {B f_body : E3 → E3} {p : E3 → ℝ}
    (h : WeakForceBalance μ₀ (sphShell R_c R_star) τ_el B p f_body)
    {om ψ : ℝ → ℝ}
    (hω_deriv : ∀ r : ℝ, HasDerivAt om (ψ r) r)
    (hω_zero : ∀ r : ℝ, r ≤ R_c → om r = 0)
    (hω_const : ∀ r : ℝ, R_star ≤ r → ψ r = 0)
    (hω_lip : IsLinearGrowthLip (vOmega om))
    (hf_orth : ∀ᵐ x ∂volume, inner ℝ (f_body x) (vOmega om x) = 0) :
    ∫ x in sphShell R_c R_star,
      ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀) = 0 := by
  have hcut := h.linearGrowthLip_test hω_lip
  have hμ := h.hμ₀
  -- Measure of the `z`-axis `{cylRho x = 0}` is `0`
  have haxis : ∀ᵐ x ∂volume, 0 < cylRho x := by
    rw [ae_iff]
    have h0 : volume {x : E3 | cylRho x = 0} = 0 := by
      have hsub2 : {x : E3 | cylRho x = 0} ⊆ (Submodule.span ℝ ({eZ} : Set E3) : Set E3) := by
        intro x hx
        have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
          have h1 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
          rw [hx] at h1; linarith
        have hx0 : x 0 = 0 := by nlinarith
        have hx1 : x 1 = 0 := by nlinarith
        have hx_eq : x = x 2 • eZ := by
          ext i; fin_cases i <;> simp [eZ, EuclideanSpace.single, hx0, hx1]
        rw [hx_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton eZ))
      have hproper : Submodule.span ℝ ({eZ} : Set E3) ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Submodule.span ℝ ({eZ} : Set E3) := by
          rw [htop]; trivial
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have h0 := congrArg (fun v : E3 => v 0) hc
        simp [eZ, EuclideanSpace.single] at h0
      exact measure_mono_null hsub2 (Measure.addHaar_submodule volume _ hproper)
    have hsub : {x : E3 | ¬ 0 < cylRho x} ⊆ {x : E3 | cylRho x = 0} := fun x hx =>
      le_antisymm (le_of_not_gt hx) (Real.sqrt_nonneg _)
    exact measure_mono_null hsub h0
  -- `divV (vOmega om) = 0` a.e. (everywhere away from the origin!)
  have hp_zero : ∫ x, p x * divV (vOmega om) x = 0 := by
    have hae : (fun x => p x * divV (vOmega om) x) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [haxis] with x hx
      have hr : 0 < ‖x‖ := by
        have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
        have h1 : cylRho x ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, hρ2]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 2)]
        have : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hx) h1
        nlinarith [norm_nonneg x]
      simp [divV_vOmega hr (hω_deriv ‖x‖)]
    rw [integral_congr_ae hae, integral_zero]
  have hf_zero : ∫ x, inner ℝ (f_body x) (vOmega om x) = 0 := by
    rw [integral_congr_ae hf_orth, integral_zero]
  rw [hp_zero, add_zero, hf_zero, add_zero] at hcut
  -- `ψ ‖x‖ = 0` outside `sphShell R_c R_star`
  have hψ_ball : ∀ r : ℝ, r < R_c → ψ r = 0 := by
    intro r hr
    have hloc : om =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hr] with s hs
      exact hω_zero s (le_of_lt hs)
    exact (hω_deriv r).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hloc)
  have hS_meas : MeasurableSet (sphShell R_c R_star) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hTM_eq : ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vOmega om) x) =
      ∫ x in sphShell R_c R_star, ψ ‖x‖ * cylRho x * (vecR (B x) x * vecPhi (B x) x / μ₀) := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [haxis] with x hx
    rw [frobInner_maxwell_vOmega hμ hx (hω_deriv ‖x‖) (B x)]
    by_cases hxS : x ∈ sphShell R_c R_star
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      have hψ0 : ψ ‖x‖ = 0 := by
        by_cases h1 : ‖x‖ < R_c
        · exact hψ_ball ‖x‖ h1
        · have hge : R_c ≤ ‖x‖ := le_of_not_gt h1
          have hgt : R_star < ‖x‖ := lt_of_not_ge fun hle => hxS ⟨hge, hle⟩
          exact hω_const ‖x‖ hgt.le
      simp [hψ0]
  have hσ_eq : ∫ x in sphShell R_c R_star, frobInner (τ_el x) (symGrad (vOmega om) x) =
      ∫ x in sphShell R_c R_star, ψ ‖x‖ * cylRho x * compRPhi (τ_el x) x := by
    refine setIntegral_congr_ae hS_meas ?_
    filter_upwards [haxis, h.hσ_sym] with x hx hsym _
    exact frobInner_sym_vOmega hx (hω_deriv ‖x‖) hsym
  rw [hTM_eq, hσ_eq] at hcut
  obtain ⟨hLip_loc, _, _, _, _, _⟩ := hω_lip
  obtain ⟨K₁, hK₁⟩ := hLip_loc (R_star + 1) (by linarith)
  have hD_bd : ∀ x ∈ sphShell R_c R_star, ‖fderiv ℝ (vOmega om) x‖ ≤ (K₁ : ℝ) := fun x hx =>
    norm_fderiv_le_of_lipschitzOn hK₁ (by linarith [hx.2])
  have hint_A : ∀ (A : E3 → Mat3), (∀ i j : Fin 3, Integrable (fun x => A x i j) volume) →
      IntegrableOn (fun x => frobInner (A x) (symGrad (vOmega om) x)) (sphShell R_c R_star) volume := by
    intro A hA
    have hAn : Integrable (fun x => matEntryNorm (A x)) volume := by
      have hfun : (fun x => matEntryNorm (A x)) = fun x =>
          (|A x 0 0| + |A x 0 1| + |A x 0 2|) +
          (|A x 1 0| + |A x 1 1| + |A x 1 2|) +
          (|A x 2 0| + |A x 2 1| + |A x 2 2|) := by
        ext x; simp [matEntryNorm, Fin.sum_univ_three]
      rw [hfun]
      have he := fun i j => (hA i j).abs
      exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
        (((he 2 0).add (he 2 1)).add (he 2 2))
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (vOmega om)) volume :=
      (measurable_fderiv ℝ (vOmega om)).aestronglyMeasurable
    have hm : AEStronglyMeasurable (fun x => frobInner (A x) (symGrad (vOmega om) x))
        (volume.restrict (sphShell R_c R_star)) := by
      have hterm : ∀ i j : Fin 3,
          AEStronglyMeasurable (fun x => A x i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vOmega om) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vOmega om) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_meas
        have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
        exact (hA i j).aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (h2.add h3))
      have hfun : (fun x => frobInner (A x) (symGrad (vOmega om) x)) = fun x =>
          let f := fun i j => A x i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vOmega om) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vOmega om) x (EuclideanSpace.single i 1) j))
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
      rw [hfun]
      exact ((((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
        (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
        (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))).restrict
    refine (hAn.mul_const (K₁ : ℝ)).integrableOn.mono' hm ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hxS
    rw [Real.norm_eq_abs]
    exact (abs_frobInner_symGrad_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD_bd x hxS) (matEntryNorm_nonneg _))
  have h1_int : IntegrableOn (fun x => ψ ‖x‖ * cylRho x * compRPhi (τ_el x) x)
      (sphShell R_c R_star) volume := by
    refine (hint_A τ_el h.hσ_int).congr ?_
    filter_upwards [ae_restrict_of_ae haxis, ae_restrict_of_ae h.hσ_sym] with x hx hsym
    exact frobInner_sym_vOmega hx (hω_deriv ‖x‖) hsym
  have h2_int : IntegrableOn (fun x => ψ ‖x‖ * cylRho x * (vecR (B x) x * vecPhi (B x) x / μ₀))
      (sphShell R_c R_star) volume := by
    refine (hint_A (fun x => maxwellTensor μ₀ (B x)) (integrable_maxwellTensor_entry hμ h.hB_L2)).congr ?_
    filter_upwards [ae_restrict_of_ae haxis] with x hx
    exact frobInner_maxwell_vOmega hμ hx (hω_deriv ‖x‖) (B x)
  have hfn : (fun x => ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀)) =
      fun x => ψ ‖x‖ * cylRho x * compRPhi (τ_el x) x +
        ψ ‖x‖ * cylRho x * (vecR (B x) x * vecPhi (B x) x / μ₀) := by ext x; ring
  rw [hfn, integral_add h1_int h2_int]
  linarith [hcut]

end MagnetStrength
