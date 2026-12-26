-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Spherical
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Full 3D Spherical Assembly: Theorem 4(a) (Eqs. 3.16–3.18) and Theorem 4(b) (Eq. 3.19)

Proves directly from Lemma 1 and `Spherical.lean`:
1. Exact global Lipschitz bounds and symmetric gradients of `vSph R` and `vSphDiv R`.
2. Theorem 4(a), Eq. (3.16): exact 3D clear-spherical-bore identity for arbitrary 3D fields
   (no `B_φ = 0` assumption).
3. Exact 3D spherical shell integrals `∫_{R ≤ r ≤ R_out} (1/r) dV = 2π (R_out² - R²)` and
   `∫_{R ≤ r ≤ R_out} (1/r³) dV = 4π ln(R_out / R)`, and `volume (sphBall R) = (4/3) π R³`.
4. Theorem 4(a), Eqs. (3.17)–(3.18): Rankine ceiling and universal cubic high-field mass law
   `M_s ≥ ρ_s V_bore [(1 + |B(0)|² / (6 μ₀ σ_T))^{3/2} - 1]`.
5. Theorem 4(b), Step 5 & Eq. (3.19): exterior-divergence-free spherical identity and
   Tresca/von Mises `4 σ_Y ln(R_out / R)` ceiling for surface-current shells on `∂B_R`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

namespace MagnetStrength

/-! ## Spherical Frame Unit Norms & Exact Lipschitz Bounds on `vSph` and `vSphDiv` -/

lemma norm_eR {x : E3} (hx : 0 < ‖x‖) : ‖eR x‖ = 1 := by
  unfold eR
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hx.ne']

lemma norm_eTheta {x : E3} (hx : 0 < cylRho x) : ‖eTheta x‖ = 1 := by
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hr_pos : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := by linarith [sq_pos_of_pos hx, sq_nonneg (x 2)]
    nlinarith [norm_nonneg x]
  have hsq : ‖eTheta x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eTheta, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num
    field_simp [hr_pos.ne', hx.ne']
    have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
      calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
        _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
    rw [hr2, h4, hρ2]; ring
  nlinarith [norm_nonneg (eTheta x)]

/-- `vSph R` is globally Lipschitz with exact constant `1 / R` (radial projection onto the unit ball
divided by `R`!). -/
lemma lipschitzWith_vSph {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨1 / R, by positivity⟩ (vSph R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (vSph R x) (vSph R y) ≤ (1 / R) * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖vSph R x - vSph R y‖ ^ 2 ≤ ((1 / R) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real]
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
    unfold vSph
    by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
    · simp only [hx, hy, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring_nf; exact le_refl _
    · have hy_gt : R < ‖y‖ := lt_of_not_ge hy
      have hy_pos : 0 < ‖y‖ := lt_trans hR hy_gt
      simp only [hx, hy, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖y‖),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have h1 : 1 / ‖y‖ * ‖y‖ = 1 := by field_simp [hy_pos.ne']
      rw [h1, one_pow]
      rw [← sub_nonneg]
      have hfac : (1 / R) ^ 2 * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) -
          ((1 / R * ‖x‖) ^ 2 - 2 * (1 / ‖y‖ * (1 / R * inner ℝ x y)) + 1) =
          (‖y‖ - R) * (‖y‖ + R - 2 * (inner ℝ x y / ‖y‖)) / R ^ 2 := by
        field_simp [hR.ne', hy_pos.ne']; ring
      rw [hfac]
      have hquot : inner ℝ x y / ‖y‖ ≤ R := by
        rw [div_le_iff₀ hy_pos]
        exact hcs.trans (mul_le_mul_of_nonneg_right hx hy_pos.le)
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg R)
    · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx_gt
      simp only [hx, hy, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x‖),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have h1 : 1 / ‖x‖ * ‖x‖ = 1 := by field_simp [hx_pos.ne']
      rw [h1, one_pow]
      rw [← sub_nonneg]
      have hfac : (1 / R) ^ 2 * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) -
          (1 - 2 * (1 / R * (1 / ‖x‖ * inner ℝ x y)) + (1 / R * ‖y‖) ^ 2) =
          (‖x‖ - R) * (‖x‖ + R - 2 * (inner ℝ x y / ‖x‖)) / R ^ 2 := by
        field_simp [hR.ne', hx_pos.ne']; ring
      rw [hfac]
      have hquot : inner ℝ x y / ‖x‖ ≤ R := by
        rw [div_le_iff₀ hx_pos]
        exact hcs.trans (by nlinarith [norm_nonneg x])
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg R)
    · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
      have hy_gt : R < ‖y‖ := lt_of_not_ge hy
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx_gt
      have hy_pos : 0 < ‖y‖ := lt_trans hR hy_gt
      simp only [hx, hy, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x‖),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖y‖),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have h1 : 1 / ‖x‖ * ‖x‖ = 1 := by field_simp [hx_pos.ne']
      have h2 : 1 / ‖y‖ * ‖y‖ = 1 := by field_simp [hy_pos.ne']
      rw [h1, h2, one_pow]
      -- `‖x/‖x‖ - y/‖y‖‖² = 2 - 2 ⟪x,y⟫/(‖x‖‖y‖) ≤ ‖x - y‖² / (‖x‖ ‖y‖) ≤ ‖x - y‖² / R²`
      have hkey : 2 - 2 * (1 / ‖x‖ * (1 / ‖y‖ * inner ℝ x y)) ≤
          (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) / (‖x‖ * ‖y‖) := by
        rw [← sub_nonneg]
        have hfac : (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) / (‖x‖ * ‖y‖) -
            (2 - 2 * (1 / ‖x‖ * (1 / ‖y‖ * inner ℝ x y))) =
            (‖x‖ - ‖y‖) ^ 2 / (‖x‖ * ‖y‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']; ring
        rw [hfac]; positivity
      have hden : R ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
      have hnonneg : 0 ≤ ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
        rw [← norm_sub_sq_real]; exact sq_nonneg _
      have hstep2 : (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) / (‖x‖ * ‖y‖) ≤
          (1 / R) ^ 2 * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) := by
        rw [show (1 / R) ^ 2 * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) =
            (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) / R ^ 2 by ring]
        exact div_le_div_of_nonneg_left hnonneg (sq_pos_of_pos hR) hden
      linarith
  exact le_of_sq_le_sq hsq (by positivity)

lemma isLinearGrowthLip_vSph {R : ℝ} (hR : 0 < R) : IsLinearGrowthLip (vSph R) := by
  have hLip := lipschitzWith_vSph hR
  have hnorm_bd : ∀ x : E3, ‖vSph R x‖ ≤ 1 := by
    intro x
    unfold vSph
    by_cases hx : ‖x‖ ≤ R
    · simp only [hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R)]
      rw [one_div, inv_mul_eq_div, div_le_one hR]; exact hx
    · have hx_pos : 0 < ‖x‖ := lt_trans hR (lt_of_not_ge hx)
      simp only [hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x‖)]
      field_simp [hx_pos.ne']; exact le_refl 1
  refine ⟨fun _ _ => ⟨⟨1 / R, by positivity⟩, fun x _ y _ => hLip x y⟩,
    max 1 (1 / R), 1, by positivity, zero_lt_one, ?_⟩
  refine ae_of_all _ fun x _ => ⟨?_, ?_⟩
  · calc ‖vSph R x‖ ≤ 1 := hnorm_bd x
      _ ≤ max 1 (1 / R) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max 1 (1 / R) * (1 + ‖x‖) := by gcongr; linarith [norm_nonneg x]
  · have hfd : ‖fderiv ℝ (vSph R) x‖ ≤ (⟨1 / R, by positivity⟩ : NNReal) :=
      norm_fderiv_le_of_lipschitz ℝ hLip
    exact hfd.trans (le_max_right _ _)

/-! ## Explicit Symmetric Gradients & Contractions of `vSph` -/

lemma symGrad_vSph_ball {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    symGrad (vSph R) x = (1 / R) • (1 : Mat3) := by
  let L : E3 →L[ℝ] E3 := (1 / R) • ContinuousLinearMap.id ℝ E3
  have hloc : vSph R =ᶠ[𝓝 x] L := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])] with y hy
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    simp [vSph, hy', L]
  have hfd : fderiv ℝ (vSph R) x = L := by rw [hloc.fderiv_eq]; exact L.fderiv
  ext i j
  simp only [symGrad, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hfd, L]
  simp
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> ring

lemma divV_vSph_ball {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    divV (vSph R) x = 3 / R := by
  unfold divV
  rw [symGrad_vSph_ball hR hx]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

lemma symGrad_vSph_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) :
    symGrad (vSph R) x =
      Matrix.of fun i j => ((if i = j then 1 else 0) - x i * x j / ‖x‖ ^ 2) / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hopen : IsOpen {y : E3 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hloc : vSph R =ᶠ[𝓝 x] fun y => (1 / ‖y‖) • y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [vSph, not_le.mpr hy]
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
      ext w
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hx_pos.le]
      simp; field_simp [hx_pos.ne']
    rw [hL] at hsqrt
    exact hsqrt
  have hinv_fd : HasFDerivAt (fun y : E3 => 1 / ‖y‖) (-(1 / ‖x‖ ^ 3) • innerSL ℝ x) x := by
    have h1 := (hasDerivAt_inv hx_pos.ne').comp_hasFDerivAt x hnorm_fd
    have hfn : (Inv.inv ∘ fun y : E3 => ‖y‖) = fun y : E3 => 1 / ‖y‖ := by ext y; simp [one_div]
    rw [hfn] at h1
    rwa [show (-(‖x‖ ^ 2)⁻¹ : ℝ) • ((1 / ‖x‖) • innerSL ℝ x) = -(1 / ‖x‖ ^ 3) • innerSL ℝ x by
      ext w; simp; field_simp [hx_pos.ne']] at h1
  have hg_fd : HasFDerivAt (fun y : E3 => (1 / ‖y‖) • y)
      ((1 / ‖x‖) • ContinuousLinearMap.id ℝ E3 -
        ((1 / ‖x‖ ^ 3) • innerSL ℝ x).smulRight x) x := by
    have h1 := hinv_fd.smul (hasFDerivAt_id x)
    have hL : (1 / ‖x‖) • ContinuousLinearMap.id ℝ E3 + (-(1 / ‖x‖ ^ 3) • innerSL ℝ x).smulRight x =
        (1 / ‖x‖) • ContinuousLinearMap.id ℝ E3 - ((1 / ‖x‖ ^ 3) • innerSL ℝ x).smulRight x := by
      ext w i; simp; ring
    rw [← hL]
    exact h1
  have hfd : fderiv ℝ (vSph R) x =
      (1 / ‖x‖) • ContinuousLinearMap.id ℝ E3 - ((1 / ‖x‖ ^ 3) • innerSL ℝ x).smulRight x := by
    rw [hloc.fderiv_eq, hg_fd.fderiv]
  have hinner : ∀ k : Fin 3, inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := fun k => by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  ext i j
  simp only [symGrad, Matrix.of_apply, hfd]
  simp [hinner]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> field_simp [hx_pos.ne'] <;> ring

lemma divV_vSph_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) :
    divV (vSph R) x = 2 / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  unfold divV
  rw [symGrad_vSph_ext hR hx]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte]
  field_simp [hx_pos.ne']
  linarith [hnorm]

lemma neg_frobInner_maxwell_vSph_ball {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R)
    {x : E3} (hx : ‖x‖ < R) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vSph R) x) =
      ‖B‖ ^ 2 / (2 * μ₀ * R) := by
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [symGrad_vSph_ball hR hx]
  unfold frobInner maxwellTensor
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  rw [hBsq]
  field_simp [hμ.ne', hR.ne']
  ring

lemma neg_frobInner_maxwell_vSph_ext {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R)
    {x : E3} (hx : R < ‖x‖) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vSph R) x) =
      vecR B x ^ 2 / (μ₀ * ‖x‖) := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hBr : vecR B x = (B 0 * x 0 + B 1 * x 1 + B 2 * x 2) / ‖x‖ := by
    unfold vecR eR
    simp [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [symGrad_vSph_ext hR hx, hBr]
  unfold frobInner maxwellTensor
  simp only [Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  field_simp [hμ.ne', hx_pos.ne']
  rw [hnorm, hBsq]; ring

/-- On `{r > R}`, `σ : D(vSph R) = (tr σ - σ_{rr}) / r` (which equals `(σ_{θθ} + σ_{φφ}) / r`
everywhere away from the measure-zero `z`-axis, and is `≤ 2 σ_T / r` under Rankine yield `σ₁ ≤ σ_T`!). -/
lemma frobInner_stress_vSph_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) (A : Mat3) :
    frobInner A (symGrad (vSph R) x) = (Matrix.trace A - compRR A x) / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  rw [symGrad_vSph_ext hR hx]
  unfold frobInner compRR quadForm eR
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  field_simp [hx_pos.ne']
  ring

/-- Pointwise Rankine bound on `tr(σ) - σ_{rr} = σ_{θθ} + σ_{φφ} ≤ 2 σ_T` (no `z`-axis singularity!). -/
lemma trace_sub_compRR_le_of_rankine {A : Mat3} {σT : ℝ} (hRank : ObeysRankine A σT)
    {x : E3} (hx : 0 < ‖x‖) :
    Matrix.trace A - compRR A x ≤ 2 * σT := by
  obtain ⟨hA, hE⟩ := hRank
  have htr : Matrix.trace A = ∑ i : Fin 3, hA.eigenvalues i := hA.trace_eq_sum_eigenvalues
  obtain ⟨⟨i_min, hi_min⟩, _⟩ := quadForm_self_bounds hA (eR x) (norm_eR hx)
  change hA.eigenvalues i_min ≤ compRR A x at hi_min
  rw [htr, Fin.sum_univ_three]
  fin_cases i_min <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi_min;
     linarith [hE 0, hE 1, hE 2])

/-! ## Exact 3D Spherical Ball Volume and Shell Integrals via Polar Coordinates -/

/-- Exact 3D ball volume: `volume.real (sphBall R) = (4/3) π R³` for `R ≥ 0`. -/
theorem volume_real_sphBall {R : ℝ} (hR : 0 ≤ R) :
    volume.real (sphBall R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  have hball : sphBall R = Metric.ball (0 : E3) R := by
    ext x; simp [sphBall, mem_ball_zero_iff]
  rw [hball, Measure.real, EuclideanSpace.volume_ball (x := (0 : E3)) (r := R)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR]
  have hgamma : (Real.Gamma ((3 : ℝ) / 2 + 1)) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hpos : 0 ≤ Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) := by
    rw [hgamma]; positivity
  rw [ENNReal.toReal_ofReal (by rw [hgamma]; positivity)]
  rw [show Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi by
    calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
      _ = Real.pi * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]]
  rw [hgamma]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

/-- **Theorem 4(a) (Exact 3D Clear-Spherical-Bore Identity, Eq. 3.16):**
For any static equilibrium (H1)–(H3) with `Ωs ⊆ ℝ³ \ B_R` (`R > 0`) and arbitrary 3D magnetic
field (no `B_φ = 0` assumption):
`(∫_{B_R} (3 p + ‖B‖² / (2 μ₀)) dV) + (∫_{r > R} (R/r)(2 p + B_r² / μ₀) dV)
  = ∫_{Ωs} (R/r)(tr σ - σ_{rr}) dV`. -/
theorem thm_4a_spherical_identity {μ₀ R : ℝ} (hR : 0 < R)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖}) :
    (∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀))) +
      (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (2 * p x + vecR (B x) x ^ 2 / μ₀)) =
      ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x) := by
  have hcut := lemma1_cutoff h (isLinearGrowthLip_vSph hR)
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
  -- Integrability of `-T_M : D(vSph)` and `p * divV vSph`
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
  have hp_div_int : Integrable (fun x => p x * divV (vSph R) x) volume := by
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (vSph R)) volume :=
      (measurable_fderiv ℝ (vSph R)).aestronglyMeasurable
    have hdiv_meas : AEStronglyMeasurable (divV (vSph R)) volume := by
      have hterm : ∀ i : Fin 3,
          AEStronglyMeasurable (fun x => fderiv ℝ (vSph R) x (EuclideanSpace.single i 1) i) volume := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
      have hfun : divV (vSph R) = fun x =>
          fderiv ℝ (vSph R) x (EuclideanSpace.single 0 1) 0 +
          fderiv ℝ (vSph R) x (EuclideanSpace.single 1 1) 1 +
          fderiv ℝ (vSph R) x (EuclideanSpace.single 2 1) 2 := by
        ext x; simp [divV, symGrad, Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three]; ring
      rw [hfun]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
    refine (h.hp_int.abs.mul_const (3 / R)).mono' (h.hp_int.aestronglyMeasurable.mul hdiv_meas) ?_
    have hcompl : ∀ᵐ x ∂volume, x ∈ sphBall R ∨ x ∈ {y : E3 | R < ‖y‖} := by
      rw [ae_iff]
      have hsub : {x : E3 | ¬ (x ∈ sphBall R ∨ x ∈ {y : E3 | R < ‖y‖})} ⊆ {x : E3 | ‖x‖ = R} := by
        intro x hx; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx (Or.inl hlt)
        · exact hx (Or.inr hgt)
      exact measure_mono_null hsub hzero
    filter_upwards [hcompl] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    rcases hx with hb | he
    · rw [divV_vSph_ball hR hb, abs_of_pos (by positivity : (0 : ℝ) < 3 / R)]
    · have hx_pos : 0 < ‖x‖ := lt_trans hR (show R < ‖x‖ from he)
      rw [divV_vSph_ext hR he, abs_of_pos (by positivity : (0 : ℝ) < 2 / ‖x‖)]
      have hle : 2 / ‖x‖ ≤ 3 / R := by
        have h1 : 2 / ‖x‖ ≤ 2 / R := div_le_div_of_nonneg_left zero_le_two hR (show R < ‖x‖ from he).le
        have h2 : 2 / R ≤ 3 / R := div_le_div_of_nonneg_right (by norm_num) hR.le
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  -- Split both integrals across `sphBall R` and `{r > R}` and multiply by `R`!
  have hTM_split : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSph R) x)) =
      (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀ * R)) +
      (∫ x in {x : E3 | R < ‖x‖}, vecR (B x) x ^ 2 / (μ₀ * ‖x‖)) := by
    rw [← integral_neg, ← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hTM_int.integrableOn hTM_int.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hball_meas fun x hx => neg_frobInner_maxwell_vSph_ball hμ hR hx (B x)
    · exact setIntegral_congr_fun hext_meas fun x hx => neg_frobInner_maxwell_vSph_ext hμ hR hx (B x)
  have hp_split : ∫ x, p x * divV (vSph R) x =
      (∫ x in sphBall R, p x * (3 / R)) +
      (∫ x in {x : E3 | R < ‖x‖}, p x * (2 / ‖x‖)) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hp_div_int.integrableOn hp_div_int.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hball_meas fun x hx => by rw [divV_vSph_ball hR hx]
    · exact setIntegral_congr_fun hext_meas fun x hx => by rw [divV_vSph_ext hR hx]
  have hσ_rhs : ∫ x in Ωs, frobInner (σ x) (symGrad (vSph R) x) =
      ∫ x in Ωs, (Matrix.trace (σ x) - compRR (σ x) x) / ‖x‖ := by
    refine setIntegral_congr_ae h.hΩ_meas ?_
    have hnot_eq : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by
      rw [ae_iff]; simpa using hzero
    filter_upwards [hnot_eq] with x hne hxΩ
    exact frobInner_stress_vSph_ext hR (lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)) (σ x)
  rw [hTM_split, hp_split, hσ_rhs] at hcut
  -- Multiply `hcut` by `R` and combine integrands on `sphBall R` and `{r > R}`!
  have hB_ball_int : IntegrableOn (fun x => ‖B x‖ ^ 2 / (2 * μ₀ * R)) (sphBall R) volume :=
    hTM_int.integrableOn.congr_fun (fun x hx => neg_frobInner_maxwell_vSph_ball hμ hR hx (B x)) hball_meas
  have hB_ext_int : IntegrableOn (fun x => vecR (B x) x ^ 2 / (μ₀ * ‖x‖)) {x : E3 | R < ‖x‖} volume :=
    hTM_int.integrableOn.congr_fun (fun x hx => neg_frobInner_maxwell_vSph_ext hμ hR hx (B x)) hext_meas
  have hp_ball_int : IntegrableOn (fun x => p x * (3 / R)) (sphBall R) volume :=
    hp_div_int.integrableOn.congr_fun (fun x hx => by dsimp only; rw [divV_vSph_ball hR hx]) hball_meas
  have hp_ext_int : IntegrableOn (fun x => p x * (2 / ‖x‖)) {x : E3 | R < ‖x‖} volume :=
    hp_div_int.integrableOn.congr_fun (fun x hx => by dsimp only; rw [divV_vSph_ext hR hx]) hext_meas
  have h1 : R * ((∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀ * R)) + (∫ x in sphBall R, p x * (3 / R))) =
      ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀)) := by
    rw [← integral_add hB_ball_int hp_ball_int, ← integral_const_mul]
    refine setIntegral_congr_fun hball_meas fun x _ => ?_
    field_simp [hμ.ne', hR.ne']; ring
  have h2 : R * ((∫ x in {x : E3 | R < ‖x‖}, vecR (B x) x ^ 2 / (μ₀ * ‖x‖)) +
      (∫ x in {x : E3 | R < ‖x‖}, p x * (2 / ‖x‖))) =
      ∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (2 * p x + vecR (B x) x ^ 2 / μ₀) := by
    rw [← integral_add hB_ext_int hp_ext_int, ← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hx_pos : 0 < ‖x‖ := lt_trans hR hx
    field_simp [hμ.ne', hx_pos.ne']; ring
  have h3 : R * ∫ x in Ωs, (Matrix.trace (σ x) - compRR (σ x) x) / ‖x‖ =
      ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (hbore hx)
    field_simp [hx_pos.ne']
  have hmul := congrArg (fun t => R * t) hcut
  linarith [hmul, h1, h2, h3]

/-! ## Exact 3D Spherical Shell Integrals via `integral_fun_norm_addHaar` -/

/-- Exact 3D radial integral over a spherical shell `sphShell R R_out`:
`∫_{R ≤ ‖x‖ ≤ R_out} f(‖x‖) dV = 4π ∫_R^{R_out} r² f(r) dr`. -/
theorem integral_sphShell_radial {R R_out : ℝ} (hR : 0 < R) (hRout : R ≤ R_out) (f : ℝ → ℝ) :
    ∫ x in sphShell R R_out, f ‖x‖ = 4 * Real.pi * ∫ r in R..R_out, r ^ 2 * f r := by
  have hS_meas : MeasurableSet (sphShell R R_out) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  rw [← integral_indicator hS_meas]
  have hind : (sphShell R R_out).indicator (fun x : E3 => f ‖x‖) =
      fun x : E3 => (Set.Icc R R_out).indicator f ‖x‖ := by
    ext x
    by_cases hx : x ∈ sphShell R R_out
    · have h1 : ‖x‖ ∈ Set.Icc R R_out := hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem h1]
    · have h1 : ‖x‖ ∉ Set.Icc R R_out := hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem h1]
  rw [hind, integral_fun_norm_addHaar (volume : Measure E3)]
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hvol1 : (volume : Measure E3).real (Metric.ball (0 : E3) 1) = (4 / 3 : ℝ) * Real.pi := by
    have hb : sphBall 1 = Metric.ball (0 : E3) 1 := by ext x; simp [sphBall, mem_ball_zero_iff]
    rw [← hb, volume_real_sphBall zero_le_one]; ring
  rw [hdim, hvol1]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc R R_out = Set.Icc R R_out :=
    Set.inter_eq_right.mpr fun r hr => lt_of_lt_of_le hR hr.1
  have hfun : (fun y : ℝ => y ^ (3 - 1) * (Set.Icc R R_out).indicator f y) =
      (Set.Icc R R_out).indicator (fun y : ℝ => y ^ 2 * f y) := by
    ext y
    by_cases hy : y ∈ Set.Icc R R_out <;> simp [Set.indicator, hy]
  rw [hfun, setIntegral_indicator measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hRout]
  ring

theorem integral_sphShell_inv_r {R R_out : ℝ} (hR : 0 < R) (hRout : R ≤ R_out) :
    ∫ x in sphShell R R_out, (1 / ‖x‖) = 2 * Real.pi * (R_out ^ 2 - R ^ 2) := by
  rw [integral_sphShell_radial hR hRout (fun r => 1 / r)]
  have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * (1 / r)) (fun r => r) (Set.uIcc R R_out) := by
    intro r hr
    rw [Set.uIcc_of_le hRout] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
    dsimp only; field_simp [hr_pos.ne']
  rw [intervalIntegral.integral_congr hcongr, integral_id]
  ring

theorem integral_sphShell_inv_r_cube {R R_out : ℝ} (hR : 0 < R) (hRout : R ≤ R_out) :
    ∫ x in sphShell R R_out, (1 / ‖x‖ ^ 3) = 4 * Real.pi * Real.log (R_out / R) := by
  rw [integral_sphShell_radial hR hRout (fun r => 1 / r ^ 3)]
  have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * (1 / r ^ 3)) (fun r => r⁻¹) (Set.uIcc R R_out) := by
    intro r hr
    rw [Set.uIcc_of_le hRout] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
    dsimp only; field_simp [hr_pos.ne']
  rw [intervalIntegral.integral_congr hcongr, integral_inv_of_pos hR (lt_of_lt_of_le hR hRout)]

theorem volume_real_sphShell {R R_out : ℝ} (hR : 0 < R) (hRout : R ≤ R_out) :
    volume.real (sphShell R R_out) = (4 / 3 : ℝ) * Real.pi * (R_out ^ 3 - R ^ 3) := by
  have h1 := integral_sphShell_radial hR hRout (fun _ => (1 : ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  have hfn : (fun r : ℝ => r ^ 2 * (1 : ℝ)) = fun r => r ^ 2 := by ext r; ring
  rw [hfn, integral_pow]
  norm_num; ring

/-! ## Theorem 4(a) Full Rankine Ceiling & Cubic Mass Law (Eqs. 3.17–3.18) -/

/-- **Theorem 4(a) (Arbitrary-3D-Field Clear-Spherical-Bore Rankine Ceiling & Cubic Mass Law,
Eqs. 3.17–3.18):**
For any static equilibrium (H1)–(H3) with `Ωs ⊆ ℝ³ \ B_R` (`R > 0`), `p ≥ 0` a.e., uniform
Rankine tensile bound `σ₁ ≤ σ_T` (`σ_T > 0`) on `Ωs`, and harmonic-bore mean-value inequality
`‖B(0)‖² ≤ (1 / V_bore) ∫_{B_R} ‖B‖² dV` (from current-free `B_R`, Evans Thm. 2.2.2 + Jensen):
1. `(‖B(0)‖² / (2 μ₀)) + 3 ⟨p⟩_{B_R} ≤ ⟨‖B‖² / (2 μ₀) + 3 p⟩_{B_R} ≤ 3 σ_T [(1 + V_s / V_bore)^{2/3} - 1]`.
2. For uniform density `ρ_s > 0`, `M_s = ρ_s V_s ≥ ρ_s V_bore [(1 + ‖B(0)‖² / (6 μ₀ σ_T))^{3/2} - 1]`. -/
theorem thm_4a_rankine_cubic_mass {μ₀ R σT ρs : ℝ} (hR : 0 < R) (hσT : 0 < σT) (hρs : 0 < ρs)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖})
    (hp_nn : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hRank : ∀ᵐ x ∂(volume.restrict Ωs), ObeysRankine (σ x) σT)
    (hMV : ‖B 0‖ ^ 2 ≤ (1 / volume.real (sphBall R)) * ∫ x in sphBall R, ‖B x‖ ^ 2) :
    let Vbore := volume.real (sphBall R)
    let Vs := volume.real Ωs
    let avgB := (1 / Vbore) * ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀))
    (‖B 0‖ ^ 2 / (2 * μ₀) + (3 / Vbore) * ∫ x in sphBall R, p x ≤ avgB) ∧
    (avgB ≤ 3 * σT * ((1 + Vs / Vbore) ^ ((2 : ℝ) / 3) - 1)) ∧
    (ρs * Vbore * ((1 + ‖B 0‖ ^ 2 / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ ρs * Vs) := by
  dsimp only
  have hμ := h.hμ₀
  have hVbore_eq : volume.real (sphBall R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 :=
    volume_real_sphBall hR.le
  have hVbore_pos : 0 < volume.real (sphBall R) := by rw [hVbore_eq]; positivity
  have hVs_nn : 0 ≤ volume.real Ωs := ENNReal.toReal_nonneg
  have hΩ_fin : volume Ωs < ⊤ := by
    obtain ⟨R₀, hR₀⟩ := h.hΩ_bdd.subset_closedBall (0 : E3)
    exact lt_of_le_of_lt (measure_mono hR₀) (measure_closedBall_lt_top (x := (0 : E3)))
  -- Step 1: mean-value + Jensen part
  have hpart1 : ‖B 0‖ ^ 2 / (2 * μ₀) + (3 / volume.real (sphBall R)) * ∫ x in sphBall R, p x ≤
      (1 / volume.real (sphBall R)) * ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀)) := by
    have hB_int : IntegrableOn (fun x => ‖B x‖ ^ 2 / (2 * μ₀)) (sphBall R) volume :=
      ((integrable_norm_sq_of_memLp h.hB_L2).div_const (2 * μ₀)).integrableOn
    have hp_int : IntegrableOn (fun x => 3 * p x) (sphBall R) volume :=
      (h.hp_int.const_mul 3).integrableOn
    rw [integral_add hp_int hB_int, integral_const_mul, integral_div]
    have h1 : ‖B 0‖ ^ 2 / (2 * μ₀) ≤
        (1 / volume.real (sphBall R)) * ((∫ x in sphBall R, ‖B x‖ ^ 2) / (2 * μ₀)) := by
      have hdiv := div_le_div_of_nonneg_right hMV (by positivity : (0 : ℝ) ≤ 2 * μ₀)
      linarith [show (1 / volume.real (sphBall R) * ∫ x in sphBall R, ‖B x‖ ^ 2) / (2 * μ₀) =
        (1 / volume.real (sphBall R)) * ((∫ x in sphBall R, ‖B x‖ ^ 2) / (2 * μ₀)) by ring]
    linarith [show (1 / volume.real (sphBall R)) * (3 * ∫ x in sphBall R, p x) =
      (3 / volume.real (sphBall R)) * ∫ x in sphBall R, p x by ring]
  -- Step 2: Rankine + bathtub rearrangement bound
  have hpart2 : (1 / volume.real (sphBall R)) * ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀)) ≤
      3 * σT * ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) - 1) := by
    have hid := thm_4a_spherical_identity hR h hbore
    have hext_nn : 0 ≤ ∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (2 * p x + vecR (B x) x ^ 2 / μ₀) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae hp_nn] with x hpx
      have h1 : 0 ≤ R / ‖x‖ := by positivity
      have h2 : 0 ≤ 2 * p x + vecR (B x) x ^ 2 / μ₀ := by positivity
      exact mul_nonneg h1 h2
    have hball_le : ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀)) ≤
        ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x) := by linarith
    -- Define equivalent-volume spherical shell `R_out = R (1 + Vs/Vbore)^{1/3}`
    let R_out := R * (1 + volume.real Ωs / volume.real (sphBall R)) ^ ((1 : ℝ) / 3)
    have hRout_ge : R ≤ R_out := by
      have h1 : (1 : ℝ) ≤ (1 + volume.real Ωs / volume.real (sphBall R)) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith [div_nonneg hVs_nn hVbore_pos.le]) (by norm_num)
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * (1 + volume.real Ωs / volume.real (sphBall R)) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left h1 hR.le
    have hRout_cube : R_out ^ 3 = R ^ 3 * (1 + volume.real Ωs / volume.real (sphBall R)) := by
      dsimp only [R_out]
      rw [mul_pow, ← Real.rpow_natCast ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hvol_eq : volume Ωs = volume (sphShell R R_out) := by
      have hS_fin : volume (sphShell R R_out) < ⊤ :=
        lt_of_le_of_lt (measure_mono fun x hx => by rw [mem_closedBall_zero_iff]; exact hx.2)
          (measure_closedBall_lt_top (x := (0 : E3)))
      have hreal : volume.real Ωs = volume.real (sphShell R R_out) := by
        rw [volume_real_sphShell hR hRout_ge, hRout_cube]
        have hV := hVbore_eq
        field_simp [hVbore_pos.ne']
        nlinarith [hV]
      exact (ENNReal.toReal_eq_toReal_iff' hΩ_fin.ne hS_fin.ne).mp hreal
    -- Bound RHS by `2 σT R ∫_{Ωs} (1/‖x‖) ≤ 2 σT R ∫_{sphShell R R_out} (1/‖x‖) = 4π σT R (R_out² - R²)`
    have hinv_Ω : IntegrableOn (fun x : E3 => 1 / ‖x‖) Ωs volume := by
      refine (integrableOn_const (C := 1 / R) (hs := hΩ_fin.ne)).mono'
        (measurable_const.div continuous_norm.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem h.hΩ_meas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le hR (hbore hx)
    have hσ_int_Ω : IntegrableOn (fun x => (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x)) Ωs volume := by
      have hnorm : Integrable (fun x => matEntryNorm (σ x)) volume := by
        have hfun : (fun x => matEntryNorm (σ x)) = fun x =>
            (|σ x 0 0| + |σ x 0 1| + |σ x 0 2|) +
            (|σ x 1 0| + |σ x 1 1| + |σ x 1 2|) +
            (|σ x 2 0| + |σ x 2 1| + |σ x 2 2|) := by
          ext x; simp [matEntryNorm, Fin.sum_univ_three]
        rw [hfun]
        have he := fun i j => (h.hσ_int i j).abs
        exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
          (((he 2 0).add (he 2 1)).add (he 2 2))
      have hmeR : Measurable eR :=
        (measurable_const.div continuous_norm.measurable).smul measurable_id
      have hmq : AEStronglyMeasurable (fun x => compRR (σ x) x) (volume.restrict Ωs) := by
        have hterm : ∀ i j : Fin 3, AEStronglyMeasurable
            (fun x => eR x i * σ x i j * eR x j) (volume.restrict Ωs) := fun i j =>
          (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hmeR).aestronglyMeasurable.mul
            (h.hσ_int i j).aestronglyMeasurable.restrict).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hmeR).aestronglyMeasurable
        have hfun : (fun x => compRR (σ x) x) = fun x =>
            let f := fun i j => eR x i * σ x i j * eR x j
            (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
          ext x; simp [compRR, quadForm, Fin.sum_univ_three]
        rw [hfun]
        exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
          (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
          (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
      have hmtr : AEStronglyMeasurable (fun x => Matrix.trace (σ x)) (volume.restrict Ωs) := by
        have hfun : (fun x => Matrix.trace (σ x)) = fun x => σ x 0 0 + σ x 1 1 + σ x 2 2 := by
          ext x; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
        rw [hfun]
        exact ((h.hσ_int 0 0).aestronglyMeasurable.restrict.add
          (h.hσ_int 1 1).aestronglyMeasurable.restrict).add (h.hσ_int 2 2).aestronglyMeasurable.restrict
      refine (hnorm.const_mul 2).integrableOn.mono'
        ((measurable_const.div continuous_norm.measurable).aestronglyMeasurable.mul (hmtr.sub hmq)) ?_
      filter_upwards [ae_restrict_mem h.hΩ_meas] with x hxΩ
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (hbore hxΩ)
      have hRr : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (hbore hxΩ)
      have htr_le : |Matrix.trace (σ x)| ≤ matEntryNorm (σ x) := by
        simp only [Matrix.trace, Matrix.diag, matEntryNorm, Fin.sum_univ_three]
        have h1 := abs_add_le (σ x 0 0 + σ x 1 1) (σ x 2 2)
        have h2 := abs_add_le (σ x 0 0) (σ x 1 1)
        linarith [abs_nonneg (σ x 0 1), abs_nonneg (σ x 0 2), abs_nonneg (σ x 1 0),
          abs_nonneg (σ x 1 2), abs_nonneg (σ x 2 0), abs_nonneg (σ x 2 1)]
      have hrr_le : |compRR (σ x) x| ≤ matEntryNorm (σ x) := by
        have hu := norm_eR hx_pos
        unfold compRR quadForm matEntryNorm
        calc |∑ i : Fin 3, ∑ j : Fin 3, eR x i * σ x i j * eR x j|
            ≤ ∑ i : Fin 3, |∑ j : Fin 3, eR x i * σ x i j * eR x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |eR x i * σ x i j * eR x j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |σ x i j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hui : |eR x i| ≤ 1 := by
                calc |eR x i| = ‖eR x i‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖eR x‖ := PiLp.norm_apply_le (eR x) i
                  _ = 1 := hu
              have huj : |eR x j| ≤ 1 := by
                calc |eR x j| = ‖eR x j‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖eR x‖ := PiLp.norm_apply_le (eR x) j
                  _ = 1 := hu
              rw [abs_mul, abs_mul]
              calc |eR x i| * |σ x i j| * |eR x j| ≤ 1 * |σ x i j| * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hui (abs_nonneg _)) huj (abs_nonneg _)
                      (by linarith [abs_nonneg (σ x i j)])
                _ = |σ x i j| := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < R / ‖x‖)]
      calc (R / ‖x‖) * |Matrix.trace (σ x) - compRR (σ x) x|
          ≤ 1 * (|Matrix.trace (σ x)| + |compRR (σ x) x|) :=
            mul_le_mul hRr (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ ≤ 2 * matEntryNorm (σ x) := by linarith
    have hstep1 : ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x) ≤
        2 * σT * R * ∫ x in Ωs, (1 / ‖x‖) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hσ_int_Ω (hinv_Ω.const_mul (2 * σT * R)) ?_
      filter_upwards [ae_restrict_mem h.hΩ_meas, hRank] with x hxΩ hRx
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (hbore hxΩ)
      have htr := trace_sub_compRR_le_of_rankine hRx hx_pos
      calc (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x)
          ≤ (R / ‖x‖) * (2 * σT) := mul_le_mul_of_nonneg_left htr (by positivity)
        _ = 2 * σT * R * (1 / ‖x‖) := by ring
    have hbath := bathtub_rearrangement_inv_r hR hRout_ge h.hΩ_meas hbore hvol_eq
    rw [integral_sphShell_inv_r hR hRout_ge] at hbath
    have hstep2 : 2 * σT * R * ∫ x in Ωs, (1 / ‖x‖) ≤ 4 * Real.pi * σT * R * (R_out ^ 2 - R ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hbath (by positivity : (0 : ℝ) ≤ 2 * σT * R)
      linarith
    have hRout_sq : R_out ^ 2 = R ^ 2 * (1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) := by
      dsimp only [R_out]
      rw [mul_pow, ← Real.rpow_natCast ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((1 : ℝ) / 3)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hcomb : ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀)) ≤
        4 * Real.pi * σT * R * (R_out ^ 2 - R ^ 2) := hball_le.trans (hstep1.trans hstep2)
    have hfinal := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / volume.real (sphBall R))
    have heqR : (1 / volume.real (sphBall R)) * (4 * Real.pi * σT * R * (R_out ^ 2 - R ^ 2)) =
        3 * σT * ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) - 1) := by
      calc (1 / volume.real (sphBall R)) * (4 * Real.pi * σT * R * (R_out ^ 2 - R ^ 2))
          = (1 / ((4 / 3 : ℝ) * Real.pi * R ^ 3)) *
              (4 * Real.pi * σT * R * (R ^ 2 * (1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) - R ^ 2)) := by
            rw [hRout_sq]; congr 1; rw [hVbore_eq]
        _ = 3 * σT * ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) - 1) := by
            field_simp [Real.pi_pos.ne', hR.ne']
    exact hfinal.trans_eq heqR
  -- Step 3: Cubic mass inversion from `hpart1` + `hpart2` (dropping `p ≥ 0`)
  have hpart3 : ρs * volume.real (sphBall R) *
      ((1 + ‖B 0‖ ^ 2 / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ ρs * volume.real Ωs := by
    have hp_int_nn : 0 ≤ (3 / volume.real (sphBall R)) * ∫ x in sphBall R, p x :=
      mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_restrict_of_ae hp_nn))
    have hB0_le : ‖B 0‖ ^ 2 / (2 * μ₀) ≤
        3 * σT * ((1 + volume.real Ωs / volume.real (sphBall R)) ^ ((2 : ℝ) / 3) - 1) := by
      linarith [hpart1, hpart2, hp_int_nn]
    exact cubic_mass_inversion hμ hσT hρs hVbore_pos hVs_nn (sq_nonneg _) hB0_le
  exact ⟨hpart1, hpart2, hpart3⟩

end MagnetStrength
