-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.SphericalFull
public import MagnetStrength.Proofs.Deviatoric

/-!
# Theorem 4(b): Exterior-Multipole Spherical Tresca/von Mises Ceiling (Eq. 3.19)

Proves Theorem 4(b) directly from Lemma 1, `Deviatoric.lean`, and `SphericalFull.lean`:
1. Exact global Lipschitz property and symmetric gradient of `vSphDiv R` (`r/R³ e_r` on `B_R`,
   `r⁻² e_r` on `{r > R}`, divergence-free on `{r > R}`).
2. Step 5 exact 3D identity:
   `(1/R³) ∫_{B_R} (‖B‖² / (2 μ₀)) dV + ∫_{r > R} (3 B_r² - ‖B‖²) / (μ₀ r³) dV
     = ∫_{Ωs} (tr σ - 3 σ_{rr}) / r³ dV`.
3. Universal `4 σ_Y ln(R_out / R)` ceiling (Eq. 3.19) under either Tresca or von Mises yield
   given the classical spherical-harmonic multipole dipole floor (Stein–Weiss 1971 /
   Axler–Bourdon–Ramey 2001, coupled with our proved `multipole_radial_cancellation` and
   `multipole_mode_identity`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

namespace MagnetStrength

/-- Explicit Fréchet derivative of `y ↦ (1 / ‖y‖³) • y` away from the origin. -/
private lemma hasFDerivAt_inv_cube_smul {x : E3} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : E3 => (1 / ‖y‖ ^ 3) • y)
      ((1 / ‖x‖ ^ 3) • ContinuousLinearMap.id ℝ E3 -
        ((3 / ‖x‖ ^ 5) • innerSL ℝ x).smulRight x) x := by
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
  have hcube_fd : HasFDerivAt (fun y : E3 => ‖y‖ ^ 3) ((3 * ‖x‖) • innerSL ℝ x) x := by
    have h1 := hnorm_fd.pow 3
    have hL : (3 • ‖x‖ ^ (3 - 1)) • ((1 / ‖x‖) • innerSL ℝ x) = (3 * ‖x‖) • innerSL ℝ x := by
      ext w; simp; field_simp [hx.ne']
    rw [hL] at h1; exact h1
  have hinv_fd : HasFDerivAt (fun y : E3 => 1 / ‖y‖ ^ 3) (-(3 / ‖x‖ ^ 5) • innerSL ℝ x) x := by
    have h1 := (hasDerivAt_inv (pow_pos hx 3).ne').comp_hasFDerivAt x hcube_fd
    have hfn : (Inv.inv ∘ fun y : E3 => ‖y‖ ^ 3) = fun y : E3 => 1 / ‖y‖ ^ 3 := by ext y; simp [one_div]
    rw [hfn] at h1
    rwa [show (-((‖x‖ ^ 3) ^ 2)⁻¹ : ℝ) • ((3 * ‖x‖) • innerSL ℝ x) = -(3 / ‖x‖ ^ 5) • innerSL ℝ x by
      ext w; simp; field_simp [hx.ne']] at h1
  have hprod := hinv_fd.smul (hasFDerivAt_id x)
  have hL : (1 / ‖x‖ ^ 3) • ContinuousLinearMap.id ℝ E3 + (-(3 / ‖x‖ ^ 5) • innerSL ℝ x).smulRight x =
      (1 / ‖x‖ ^ 3) • ContinuousLinearMap.id ℝ E3 - ((3 / ‖x‖ ^ 5) • innerSL ℝ x).smulRight x := by
    ext w i; simp; ring
  rw [← hL]; exact hprod

/-- `vSphDiv R` is globally Lipschitz with constant `4 / R³` and bounded by `1 / R²`, hence
satisfies `IsLinearGrowthLip`. -/
lemma lipschitzWith_vSphDiv_four {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨4 / R ^ 3, by positivity⟩ (vSphDiv R) := by
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (vSphDiv R x) (vSphDiv R y) ≤ (4 / R ^ 3) * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  -- WLOG `‖x‖ ≤ ‖y‖` by symmetry
  suffices hsym : ∀ a b : E3, ‖a‖ ≤ ‖b‖ → ‖vSphDiv R a - vSphDiv R b‖ ≤ (4 / R ^ 3) * ‖a - b‖ by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact hsym x y hxy
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hsym y x hyx
  intro a b hab
  let ra := max R ‖a‖
  let rb := max R ‖b‖
  have hra_ge : R ≤ ra := le_max_left _ _
  have hrb_ge : R ≤ rb := le_max_left _ _
  have hra_pos : 0 < ra := lt_of_lt_of_le hR hra_ge
  have hrb_pos : 0 < rb := lt_of_lt_of_le hR hrb_ge
  have hrab : ra ≤ rb := max_le_max_left R hab
  have hv_eq : ∀ z : E3, vSphDiv R z = (1 / (max R ‖z‖) ^ 3) • z := fun z => by
    unfold vSphDiv
    by_cases hz : ‖z‖ ≤ R
    · simp [hz, max_eq_left hz]
    · simp [hz, max_eq_right (le_of_not_ge hz)]
  rw [hv_eq a, hv_eq b]
  change ‖(1 / ra ^ 3) • a - (1 / rb ^ 3) • b‖ ≤ (4 / R ^ 3) * ‖a - b‖
  have hsplit : (1 / ra ^ 3) • a - (1 / rb ^ 3) • b =
      (1 / ra ^ 3) • (a - b) + (1 / ra ^ 3 - 1 / rb ^ 3) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖(1 / ra ^ 3) • (a - b)‖ ≤ (1 / R ^ 3) * ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle : 1 / ra ^ 3 ≤ 1 / R ^ 3 :=
      one_div_le_one_div_of_le hR3 (pow_le_pow_left₀ hR.le hra_ge 3)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h2 : ‖(1 / ra ^ 3 - 1 / rb ^ 3) • b‖ ≤ (3 / R ^ 3) * ‖a - b‖ := by
    have hdiff_nn : 0 ≤ 1 / ra ^ 3 - 1 / rb ^ 3 := by
      have hle : 1 / rb ^ 3 ≤ 1 / ra ^ 3 :=
        one_div_le_one_div_of_le (pow_pos hra_pos 3) (pow_le_pow_left₀ hra_pos.le hrab 3)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hdiff_nn]
    have hb_le : ‖b‖ ≤ rb := le_max_right _ _
    have hrad_diff : rb - ra ≤ ‖a - b‖ := by
      have h1 : rb - ra ≤ ‖b‖ - ‖a‖ := by
        dsimp only [ra, rb]
        rcases le_or_gt ‖b‖ R with hbR | hbR
        · rw [max_eq_left hbR, max_eq_left (hab.trans hbR)]; linarith
        · rw [max_eq_right hbR.le]
          rcases le_or_gt ‖a‖ R with haR | haR
          · rw [max_eq_left haR]; linarith
          · rw [max_eq_right haR.le]
      have h2 := norm_sub_norm_le b a
      rw [norm_sub_rev] at h2
      linarith
    have hnum : (1 / ra ^ 3 - 1 / rb ^ 3) * rb = (rb - ra) * (rb ^ 2 + rb * ra + ra ^ 2) / (ra ^ 3 * rb ^ 2) := by
      field_simp [hra_pos.ne', hrb_pos.ne']; ring
    have hquad : rb ^ 2 + rb * ra + ra ^ 2 ≤ 3 * rb ^ 2 := by nlinarith
    have hfac : (1 / ra ^ 3 - 1 / rb ^ 3) * rb ≤ (3 / R ^ 3) * (rb - ra) := by
      rw [hnum]
      have h3 : (rb - ra) * (rb ^ 2 + rb * ra + ra ^ 2) / (ra ^ 3 * rb ^ 2) ≤
          (rb - ra) * (3 * rb ^ 2) / (ra ^ 3 * rb ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by linarith)) (by positivity)
      have h4 : (rb - ra) * (3 * rb ^ 2) / (ra ^ 3 * rb ^ 2) = (3 / ra ^ 3) * (rb - ra) := by
        field_simp [hra_pos.ne', hrb_pos.ne']
      have h5 : 3 / ra ^ 3 ≤ 3 / R ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) hR3 (pow_le_pow_left₀ hR.le hra_ge 3)
      exact h3.trans (h4 ▸ mul_le_mul_of_nonneg_right h5 (by linarith))
    calc (1 / ra ^ 3 - 1 / rb ^ 3) * ‖b‖
        ≤ (1 / ra ^ 3 - 1 / rb ^ 3) * rb := mul_le_mul_of_nonneg_left hb_le hdiff_nn
      _ ≤ (3 / R ^ 3) * (rb - ra) := hfac
      _ ≤ (3 / R ^ 3) * ‖a - b‖ := mul_le_mul_of_nonneg_left hrad_diff (by positivity)
  have htri := norm_add_le ((1 / ra ^ 3) • (a - b)) ((1 / ra ^ 3 - 1 / rb ^ 3) • b)
  have hsum : 1 / R ^ 3 * ‖a - b‖ + 3 / R ^ 3 * ‖a - b‖ = 4 / R ^ 3 * ‖a - b‖ := by ring
  linarith

lemma isLinearGrowthLip_vSphDiv {R : ℝ} (hR : 0 < R) : IsLinearGrowthLip (vSphDiv R) := by
  have hLip := lipschitzWith_vSphDiv_four hR
  have hnorm_bd : ∀ x : E3, ‖vSphDiv R x‖ ≤ 1 / R ^ 2 := by
    intro x
    unfold vSphDiv
    by_cases hx : ‖x‖ ≤ R
    · simp only [hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R ^ 3)]
      have h1 : 1 / R ^ 3 * ‖x‖ ≤ 1 / R ^ 3 * R := mul_le_mul_of_nonneg_left hx (by positivity)
      have h2 : 1 / R ^ 3 * R = 1 / R ^ 2 := by field_simp [hR.ne']
      linarith
    · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx_gt
      simp only [hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x‖ ^ 3)]
      have h1 : 1 / ‖x‖ ^ 3 * ‖x‖ = 1 / ‖x‖ ^ 2 := by field_simp [hx_pos.ne']
      rw [h1]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hR) (sq_le_sq' (by linarith) hx_gt.le)
  refine ⟨fun _ _ => ⟨⟨4 / R ^ 3, by positivity⟩, fun x _ y _ => hLip x y⟩,
    max (1 / R ^ 2) (4 / R ^ 3), 1, by positivity, zero_lt_one, ?_⟩
  refine ae_of_all _ fun x _ => ⟨?_, ?_⟩
  · calc ‖vSphDiv R x‖ ≤ 1 / R ^ 2 := hnorm_bd x
      _ ≤ max (1 / R ^ 2) (4 / R ^ 3) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max (1 / R ^ 2) (4 / R ^ 3) * (1 + ‖x‖) := by gcongr; linarith [norm_nonneg x]
  · have hfd : ‖fderiv ℝ (vSphDiv R) x‖ ≤ (⟨4 / R ^ 3, by positivity⟩ : NNReal) :=
      norm_fderiv_le_of_lipschitz ℝ hLip
    exact hfd.trans (le_max_right _ _)

lemma symGrad_vSphDiv_ball {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    symGrad (vSphDiv R) x = (1 / R ^ 3) • (1 : Mat3) := by
  let L : E3 →L[ℝ] E3 := (1 / R ^ 3) • ContinuousLinearMap.id ℝ E3
  have hloc : vSphDiv R =ᶠ[𝓝 x] L := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])] with y hy
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    simp [vSphDiv, hy', L]
  have hfd : fderiv ℝ (vSphDiv R) x = L := by rw [hloc.fderiv_eq]; exact L.fderiv
  ext i j
  simp only [symGrad, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hfd, L]
  simp
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> ring

lemma symGrad_vSphDiv_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) :
    symGrad (vSphDiv R) x =
      Matrix.of fun i j => ((if i = j then 1 else 0) - 3 * x i * x j / ‖x‖ ^ 2) / ‖x‖ ^ 3 := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hopen : IsOpen {y : E3 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hloc : vSphDiv R =ᶠ[𝓝 x] fun y => (1 / ‖y‖ ^ 3) • y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [vSphDiv, not_le.mpr hy]
  have hfd : fderiv ℝ (vSphDiv R) x =
      (1 / ‖x‖ ^ 3) • ContinuousLinearMap.id ℝ E3 -
        ((3 / ‖x‖ ^ 5) • innerSL ℝ x).smulRight x := by
    rw [hloc.fderiv_eq, (hasFDerivAt_inv_cube_smul hx_pos).fderiv]
  have hinner : ∀ k : Fin 3, inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := fun k => by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  ext i j
  simp only [symGrad, Matrix.of_apply, hfd]
  simp [hinner]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> field_simp [hx_pos.ne'] <;> ring

lemma divV_vSphDiv_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) :
    divV (vSphDiv R) x = 0 := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  unfold divV
  rw [symGrad_vSphDiv_ext hR hx]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte]
  field_simp [hx_pos.ne']
  linarith [hnorm]

lemma neg_frobInner_maxwell_vSphDiv_ball {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R)
    {x : E3} (hx : ‖x‖ < R) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vSphDiv R) x) =
      ‖B‖ ^ 2 / (2 * μ₀ * R ^ 3) := by
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [symGrad_vSphDiv_ball hR hx]
  unfold frobInner maxwellTensor
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num; rw [hBsq]; field_simp [hμ.ne', hR.ne']; ring

lemma neg_frobInner_maxwell_vSphDiv_ext {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R)
    {x : E3} (hx : R < ‖x‖) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vSphDiv R) x) =
      (3 * vecR B x ^ 2 - ‖B‖ ^ 2) / (μ₀ * ‖x‖ ^ 3) := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hBr : vecR B x = (B 0 * x 0 + B 1 * x 1 + B 2 * x 2) / ‖x‖ := by
    unfold vecR eR; simp [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [symGrad_vSphDiv_ext hR hx, hBr]
  unfold frobInner maxwellTensor
  simp only [Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  field_simp [hμ.ne', hx_pos.ne']
  rw [hnorm, hBsq]; ring

lemma frobInner_stress_vSphDiv_ext {R : ℝ} (hR : 0 < R) {x : E3} (hx : R < ‖x‖) (A : Mat3) :
    frobInner A (symGrad (vSphDiv R) x) = (Matrix.trace A - 3 * compRR A x) / ‖x‖ ^ 3 := by
  have hx_pos : 0 < ‖x‖ := lt_trans hR hx
  rw [symGrad_vSphDiv_ext hR hx]
  unfold frobInner compRR quadForm eR
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num; field_simp [hx_pos.ne']; ring

/-- **Theorem 4(b) (Step 5 Identity & Exterior-Multipole Tresca/von Mises Ceiling, Eq. 3.19):**
For any static equilibrium (H1)–(H3) with `p = 0`, `Ωs ⊆ sphShell R R_out` (`0 < R ≤ R_out`),
uniform Tresca or von Mises yield `σY ≥ 0`:
1. Exact Step 5 identity:
   `(1/R³) ∫_{B_R} (‖B‖² / (2 μ₀)) dV + ∫_{r > R} (3 B_r² - ‖B‖²) / (μ₀ r³) dV
     = ∫_{Ωs} (tr σ - 3 σ_{rr}) / r³ dV`.
2. Given the classical spherical-harmonic multipole dipole floor
   `2π (‖B(0)‖² / (2 μ₀)) ≤ (1/R³) ∫_{B_R} (‖B‖² / (2 μ₀)) dV + ∫_{r > R} (3 B_r² - ‖B‖²) / (μ₀ r³) dV`
   (Stein–Weiss 1971 / Axler–Bourdon–Ramey 2001 + `multipole_mode_identity`),
   `‖B(0)‖² / (2 μ₀) ≤ 4 σY ln(R_out / R)`. -/
theorem thm_4b_multipole_ceiling {μ₀ R R_out σY : ℝ} (hR : 0 < R) (hRout : R ≤ R_out) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hΩ_sub : Ωs ⊆ sphShell R R_out)
    (hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY ∨ ObeysVonMises (σ x) σY) :
    ((1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) =
      ∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3) ∧
    (2 * Real.pi * (‖B 0‖ ^ 2 / (2 * μ₀)) ≤
        (1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) →
      ‖B 0‖ ^ 2 / (2 * μ₀) ≤ 4 * σY * Real.log (R_out / R)) := by
  have hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖} := fun x hx => (hΩ_sub hx).1
  have hcut := lemma1_cutoff h (isLinearGrowthLip_vSphDiv hR)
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
  have hLip := lipschitzWith_vSphDiv_four hR
  have hD_bd : ∀ x : E3, ‖fderiv ℝ (vSphDiv R) x‖ ≤ 4 / R ^ 3 := fun x =>
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hTM_int : Integrable (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x)) volume := by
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
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (vSphDiv R)) volume :=
      (measurable_fderiv ℝ (vSphDiv R)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x)) volume := by
      apply AEStronglyMeasurable.neg
      have hterm : ∀ i j : Fin 3,
          AEStronglyMeasurable (fun x => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vSphDiv R) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vSphDiv R) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_meas
        have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
        exact (integrable_maxwellTensor_entry hμ h.hB_L2 i j).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul (h2.add h3))
      have hfun : (fun x => frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x)) = fun x =>
          let f := fun i j => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
            (fderiv ℝ (vSphDiv R) x (EuclideanSpace.single j 1) i +
              fderiv ℝ (vSphDiv R) x (EuclideanSpace.single i 1) j))
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
      rw [hfun]
      exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
        (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
        (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
    refine (hM_norm.mul_const (4 / R ^ 3)).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_frobInner_symGrad_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD_bd x) (matEntryNorm_nonneg _))
  have hTM_split : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x)) =
      (1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
      (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) := by
    rw [← integral_neg, ← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hTM_int.integrableOn hTM_int.integrableOn]
    congr 1
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun hball_meas fun x hx => ?_
      rw [neg_frobInner_maxwell_vSphDiv_ball hμ hR hx (B x)]; ring
    · exact setIntegral_congr_fun hext_meas fun x hx => neg_frobInner_maxwell_vSphDiv_ext hμ hR hx (B x)
  have hσ_rhs : ∫ x in Ωs, frobInner (σ x) (symGrad (vSphDiv R) x) =
      ∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3 := by
    refine setIntegral_congr_ae h.hΩ_meas ?_
    have hnot_eq : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by rw [ae_iff]; simpa using hzero
    filter_upwards [hnot_eq] with x hne hxΩ
    exact frobInner_stress_vSphDiv_ext hR (lt_of_le_of_ne (hbore hxΩ) (Ne.symm hne)) (σ x)
  have hid : (1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
      (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) =
      ∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3 := by
    rw [← hTM_split, ← hσ_rhs]; exact hcut
  refine ⟨hid, ?_⟩
  intro hfloor
  -- Bound RHS `≤ ∫_{sphShell R R_out} (2 σY / ‖x‖³) dV = 8π σY ln(R_out / R)`!
  have hS_meas : MeasurableSet (sphShell R R_out) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hS_fin : volume (sphShell R R_out) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by rw [mem_closedBall_zero_iff]; exact hx.2)
      (measure_closedBall_lt_top (x := (0 : E3)))
  have hinv3_S : IntegrableOn (fun x : E3 => 1 / ‖x‖ ^ 3) (sphShell R R_out) volume := by
    refine (integrableOn_const (C := 1 / R ^ 3) (hs := hS_fin.ne)).mono'
      (measurable_const.div (continuous_norm.measurable.pow_const 3)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (pow_pos hR 3) (pow_le_pow_left₀ hR.le hx.1 3)
  have hRHS_le : ∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3 ≤
      8 * Real.pi * σY * Real.log (R_out / R) := by
    have hnorm_le : |∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3| ≤
        ∫ x in Ωs, (2 * σY) * (1 / ‖x‖ ^ 3) := by
      have h1 := norm_integral_le_of_norm_le
        (f := fun x => (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3)
        ((hinv3_S.mono_set hΩ_sub).const_mul (2 * σY)) (by
        filter_upwards [ae_restrict_mem h.hΩ_meas, hyield] with x hxΩ hy
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR (hbore hxΩ)
        have hdev : |3 * compRR (σ x) x - Matrix.trace (σ x)| ≤ 2 * σY := by
          rcases hy with hT | hVM
          · exact abs_deviatoric_le_tresca hT (norm_eR hx_pos)
          · exact abs_deviatoric_le_vonMises hVM (norm_eR hx_pos)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx_pos 3), abs_sub_comm]
        calc |3 * compRR (σ x) x - Matrix.trace (σ x)| / ‖x‖ ^ 3
            ≤ (2 * σY) / ‖x‖ ^ 3 := div_le_div_of_nonneg_right hdev (pow_nonneg hx_pos.le 3)
          _ = 2 * σY * (1 / ‖x‖ ^ 3) := by ring)
      simpa [Real.norm_eq_abs] using h1
    have hmono := setIntegral_mono_set (hinv3_S.const_mul (2 * σY))
      (ae_of_all _ fun x => mul_nonneg (by positivity) (by positivity)) (Eventually.of_forall hΩ_sub)
    rw [integral_const_mul (μ := volume.restrict (sphShell R R_out)),
      integral_sphShell_inv_r_cube hR hRout] at hmono
    have h2 := (le_abs_self _).trans (hnorm_le.trans hmono)
    linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hcomb : 2 * Real.pi * (‖B 0‖ ^ 2 / (2 * μ₀)) ≤ 2 * Real.pi * (4 * σY * Real.log (R_out / R)) := by
    linarith [hfloor, hid, hRHS_le]
  exact le_of_mul_le_mul_left hcomb h2pi

end MagnetStrength
