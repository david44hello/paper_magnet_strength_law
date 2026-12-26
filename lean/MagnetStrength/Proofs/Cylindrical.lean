-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Deviatoric
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Theorems 1(a), 2, and Corollary 1(a)–(b): Cylindrical & Unified Radial–Axial Virial Laws

Proves directly from Lemma 1 and Mathlib (with zero external hypotheses):
1. Theorem 1(a): exact 3D cylindrical weighted-virial identity (Eq. 3.1), heterogeneous
   Tresca & von Mises ceilings (Eq. 3.2), and uniform logarithmic ceilings (Eq. 3.3).
2. Theorem 2: unified one-parameter joint radial–axial master identity (Eq. 3.8) and sharp
   pointwise Tresca & von Mises stress ceilings (Eq. 3.9).
3. Corollary 1(a): axisymmetric pure-toroidal ceiling (Eq. 3.10) — both Tresca and von Mises.
4. Corollary 1(b), Eq. (3.11): finite-solenoid `λ ≥ 0` inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MagnetStrength

/-! ## Cylindrical Frame Properties & Exact Lipschitz Bound on `vCyl` -/

lemma cylRho_nonneg (x : E3) : 0 ≤ cylRho x := Real.sqrt_nonneg _

lemma cylRho_sq (x : E3) : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma norm_eRho {x : E3} (hx : 0 < cylRho x) : ‖eRho x‖ = 1 := by
  have hsq : ‖eRho x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eRho, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num
    have h1 := cylRho_sq x
    field_simp [hx.ne']
    linarith
  nlinarith [norm_nonneg (eRho x)]

lemma norm_ePhi {x : E3} (hx : 0 < cylRho x) : ‖ePhi x‖ = 1 := by
  have hsq : ‖ePhi x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ePhi, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num
    have h1 := cylRho_sq x
    field_simp [hx.ne']
    linarith
  nlinarith [norm_nonneg (ePhi x)]

/-- Exact global Lipschitz property of `vCyl R_in` with constant `1 / R_in²`. -/
lemma lipschitzWith_vCyl {R_in : ℝ} (hR : 0 < R_in) :
    LipschitzWith ⟨1 / R_in ^ 2, by positivity⟩ (vCyl R_in) := by
  have hR2 : 0 < R_in ^ 2 := sq_pos_of_pos hR
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (vCyl R_in x) (vCyl R_in y) ≤ (1 / R_in ^ 2) * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖vCyl R_in x - vCyl R_in y‖ ^ 2 ≤ ((1 / R_in ^ 2) * ‖x - y‖) ^ 2 := by
    have hL : ‖vCyl R_in x - vCyl R_in y‖ ^ 2 =
        (vCyl R_in x 0 - vCyl R_in y 0) ^ 2 + (vCyl R_in x 1 - vCyl R_in y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hz : vCyl R_in x 2 = 0 ∧ vCyl R_in y 2 = 0 := ⟨by simp [vCyl], by simp [vCyl]⟩
      rw [hz.1, hz.2]; ring
    have hR_norm : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x 2 - y 2)]
    rw [hL, mul_pow]
    suffices h2d : (vCyl R_in x 0 - vCyl R_in y 0) ^ 2 + (vCyl R_in x 1 - vCyl R_in y 1) ^ 2 ≤
        (1 / R_in ^ 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by
      exact h2d.trans (mul_le_mul_of_nonneg_left hR_norm (sq_nonneg _))
    set rx := x 0 ^ 2 + x 1 ^ 2
    set ry := y 0 ^ 2 + y 1 ^ 2
    have hcs : (x 0 * y 0 + x 1 * y 1) ^ 2 ≤ rx * ry := by
      have : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 := sq_nonneg _
      dsimp only [rx, ry]; nlinarith
    have hx0 : vCyl R_in x 0 = (if rx ≤ R_in ^ 2 then 1 / R_in ^ 2 else 1 / rx) * x 0 := by
      simp [vCyl, rx]
    have hx1 : vCyl R_in x 1 = (if rx ≤ R_in ^ 2 then 1 / R_in ^ 2 else 1 / rx) * x 1 := by
      simp [vCyl, rx]
    have hy0 : vCyl R_in y 0 = (if ry ≤ R_in ^ 2 then 1 / R_in ^ 2 else 1 / ry) * y 0 := by
      simp [vCyl, ry]
    have hy1 : vCyl R_in y 1 = (if ry ≤ R_in ^ 2 then 1 / R_in ^ 2 else 1 / ry) * y 1 := by
      simp [vCyl, ry]
    rw [hx0, hx1, hy0, hy1]
    by_cases hx : rx ≤ R_in ^ 2 <;> by_cases hy : ry ≤ R_in ^ 2
    · simp only [hx, hy, ↓reduceIte]; ring_nf; exact le_refl _
    · have hy_gt : R_in ^ 2 < ry := lt_of_not_ge hy
      have hy_pos : 0 < ry := lt_trans hR2 hy_gt
      simp only [hx, hy, ↓reduceIte]
      have hdot : x 0 * y 0 + x 1 * y 1 ≤ Real.sqrt rx * Real.sqrt ry := by
        have h1 : (x 0 * y 0 + x 1 * y 1) ^ 2 ≤ (Real.sqrt rx * Real.sqrt ry) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact hcs
        exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hdot_le : x 0 * y 0 + x 1 * y 1 ≤ R_in * Real.sqrt ry := by
        have hrx : Real.sqrt rx ≤ R_in := (Real.sqrt_le_iff).mpr ⟨hR.le, hx⟩
        exact hdot.trans (mul_le_mul_of_nonneg_right hrx (Real.sqrt_nonneg _))
      have hsq_ry : Real.sqrt ry ^ 2 = ry := Real.sq_sqrt hy_pos.le
      have hkey : 0 ≤ ry + R_in ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1) := by
        have : 0 ≤ (Real.sqrt ry - R_in) ^ 2 := sq_nonneg _
        nlinarith [hsq_ry, hdot_le]
      rw [← sub_nonneg]
      have hfac : (1 / R_in ^ 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) -
          ((1 / R_in ^ 2 * x 0 - 1 / ry * y 0) ^ 2 + (1 / R_in ^ 2 * x 1 - 1 / ry * y 1) ^ 2) =
          (ry - R_in ^ 2) * (ry + R_in ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1)) / (R_in ^ 4 * ry) := by
        field_simp [hR.ne', hy_pos.ne']
        dsimp only [rx, ry]; ring
      rw [hfac]
      exact div_nonneg (mul_nonneg (by linarith) hkey) (by positivity)
    · have hx_gt : R_in ^ 2 < rx := lt_of_not_ge hx
      have hx_pos : 0 < rx := lt_trans hR2 hx_gt
      simp only [hx, hy, ↓reduceIte]
      have hdot : x 0 * y 0 + x 1 * y 1 ≤ Real.sqrt rx * Real.sqrt ry := by
        have h1 : (x 0 * y 0 + x 1 * y 1) ^ 2 ≤ (Real.sqrt rx * Real.sqrt ry) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact hcs
        exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hdot_le : x 0 * y 0 + x 1 * y 1 ≤ Real.sqrt rx * R_in := by
        have hry : Real.sqrt ry ≤ R_in := (Real.sqrt_le_iff).mpr ⟨hR.le, hy⟩
        exact hdot.trans (mul_le_mul_of_nonneg_left hry (Real.sqrt_nonneg _))
      have hsq_rx : Real.sqrt rx ^ 2 = rx := Real.sq_sqrt hx_pos.le
      have hkey : 0 ≤ rx + R_in ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1) := by
        have : 0 ≤ (Real.sqrt rx - R_in) ^ 2 := sq_nonneg _
        nlinarith [hsq_rx, hdot_le]
      rw [← sub_nonneg]
      have hfac : (1 / R_in ^ 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) -
          ((1 / rx * x 0 - 1 / R_in ^ 2 * y 0) ^ 2 + (1 / rx * x 1 - 1 / R_in ^ 2 * y 1) ^ 2) =
          (rx - R_in ^ 2) * (rx + R_in ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1)) / (R_in ^ 4 * rx) := by
        field_simp [hR.ne', hx_pos.ne']
        dsimp only [rx, ry]; ring
      rw [hfac]
      exact div_nonneg (mul_nonneg (by linarith) hkey) (by positivity)
    · have hx_gt : R_in ^ 2 < rx := lt_of_not_ge hx
      have hy_gt : R_in ^ 2 < ry := lt_of_not_ge hy
      have hx_pos : 0 < rx := lt_trans hR2 hx_gt
      have hy_pos : 0 < ry := lt_trans hR2 hy_gt
      simp only [hx, hy, ↓reduceIte]
      have hinv : (1 / rx * x 0 - 1 / ry * y 0) ^ 2 + (1 / rx * x 1 - 1 / ry * y 1) ^ 2 =
          ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / (rx * ry) := by
        field_simp [hx_pos.ne', hy_pos.ne']
        dsimp only [rx, ry]; ring
      rw [hinv]
      have hden : R_in ^ 4 ≤ rx * ry := by nlinarith
      have hle : 1 / (rx * ry) ≤ (1 / R_in ^ 2) ^ 2 := by
        rw [show (1 / R_in ^ 2) ^ 2 = 1 / R_in ^ 4 by ring]
        exact one_div_le_one_div_of_le (by positivity) hden
      calc ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / (rx * ry)
          = (1 / (rx * ry)) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
        _ ≤ (1 / R_in ^ 2) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

lemma isLinearGrowthLip_vCyl {R_in : ℝ} (hR : 0 < R_in) : IsLinearGrowthLip (vCyl R_in) := by
  have hR2 : 0 < R_in ^ 2 := sq_pos_of_pos hR
  have hLip := lipschitzWith_vCyl hR
  have hnorm_bd : ∀ x : E3, ‖vCyl R_in x‖ ≤ 1 / R_in := by
    intro x
    have hsq : ‖vCyl R_in x‖ ^ 2 ≤ (1 / R_in) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [vCyl, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      norm_num
      set rx := x 0 ^ 2 + x 1 ^ 2
      by_cases hx : rx ≤ R_in ^ 2
      · simp only [hx, ↓reduceIte]
        have h1 : ((R_in ^ 2)⁻¹ * x 0) ^ 2 + ((R_in ^ 2)⁻¹ * x 1) ^ 2 = rx / R_in ^ 4 := by
          dsimp only [rx]; ring
        rw [h1, show (R_in ^ 2)⁻¹ = R_in ^ 2 / R_in ^ 4 by field_simp [hR.ne']]
        exact div_le_div_of_nonneg_right hx (by positivity)
      · have hx_gt : R_in ^ 2 < rx := lt_of_not_ge hx
        have hx_pos : 0 < rx := lt_trans hR2 hx_gt
        simp only [hx, ↓reduceIte]
        have h1 : (rx⁻¹ * x 0) ^ 2 + (rx⁻¹ * x 1) ^ 2 = rx⁻¹ := by
          have : rx = x 0 ^ 2 + x 1 ^ 2 := rfl
          field_simp [hx_pos.ne']
          linarith [this]
        rw [h1]
        exact inv_anti₀ hR2 hx_gt.le
    exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨fun R _ => ⟨⟨1 / R_in ^ 2, by positivity⟩, fun x _ y _ => hLip x y⟩,
    max (1 / R_in) (1 / R_in ^ 2), 1, by positivity, zero_lt_one, ?_⟩
  refine ae_of_all _ fun x _ => ⟨?_, ?_⟩
  · calc ‖vCyl R_in x‖ ≤ 1 / R_in := hnorm_bd x
      _ ≤ max (1 / R_in) (1 / R_in ^ 2) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max (1 / R_in) (1 / R_in ^ 2) * (1 + ‖x‖) := by
          gcongr; linarith [norm_nonneg x]
  · have hfd : ‖fderiv ℝ (vCyl R_in) x‖ ≤ (⟨1 / R_in ^ 2, by positivity⟩ : NNReal) :=
      norm_fderiv_le_of_lipschitz ℝ hLip
    exact hfd.trans (le_max_right _ _)

/-! ## Explicit Symmetric Gradients & Contractions of `vCyl` -/

lemma symGrad_vCyl_bore {R_in : ℝ} (hR : 0 < R_in) {x : E3} (hx : cylRho x < R_in) :
    symGrad (vCyl R_in) x =
      Matrix.of fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 / R_in ^ 2 else 0 := by
  let L : E3 →L[ℝ] E3 :=
    (1 / R_in ^ 2) • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ eZ).smulRight eZ)
  have hyeZ : ∀ y : E3, inner ℝ eZ y = y 2 := fun y => by
    rw [eZ, EuclideanSpace.inner_single_left]; simp
  have hL_eq : ∀ y : E3, cylRho y < R_in → vCyl R_in y = L y := by
    intro y hy
    have hy2 : y 0 ^ 2 + y 1 ^ 2 ≤ R_in ^ 2 := by
      have : cylRho y ^ 2 < R_in ^ 2 := by nlinarith [cylRho_nonneg y]
      linarith [cylRho_sq y]
    ext i
    simp [vCyl, hy2, L, hyeZ]
    fin_cases i <;> simp [eZ, EuclideanSpace.single] <;> ring
  have hopen : IsOpen {y : E3 | cylRho y < R_in} :=
    isOpen_lt (Real.continuous_sqrt.comp
      (((EuclideanSpace.proj 0).continuous.pow 2).add ((EuclideanSpace.proj 1).continuous.pow 2)))
      continuous_const
  have hloc : vCyl R_in =ᶠ[𝓝 x] L :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) hL_eq
  have hfd : fderiv ℝ (vCyl R_in) x = L := by rw [hloc.fderiv_eq]; exact L.fderiv
  ext i j
  simp only [symGrad, Matrix.of_apply, hfd, L]
  simp [hyeZ]
  fin_cases i <;> fin_cases j <;> simp [eZ, EuclideanSpace.single] <;> ring

lemma divV_vCyl_bore {R_in : ℝ} (hR : 0 < R_in) {x : E3} (hx : cylRho x < R_in) :
    divV (vCyl R_in) x = 2 / R_in ^ 2 := by
  unfold divV
  rw [symGrad_vCyl_bore hR hx]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

lemma symGrad_vCyl_ext {R_in : ℝ} (hR : 0 < R_in) {x : E3} (hx : R_in < cylRho x) :
    let r2 := x 0 ^ 2 + x 1 ^ 2
    symGrad (vCyl R_in) x =
      Matrix.of fun i j =>
        if i = 0 ∧ j = 0 then (x 1 ^ 2 - x 0 ^ 2) / r2 ^ 2
        else if i = 1 ∧ j = 1 then (x 0 ^ 2 - x 1 ^ 2) / r2 ^ 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -(2 * x 0 * x 1) / r2 ^ 2
        else 0 := by
  have hx_pos : 0 < cylRho x := lt_trans hR hx
  have hr2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by linarith [cylRho_sq x, sq_pos_of_pos hx_pos]
  let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ eZ).smulRight eZ
  have hPeZ : ∀ y : E3, inner ℝ eZ y = y 2 := fun y => by
    rw [eZ, EuclideanSpace.inner_single_left]; simp
  let g : E3 → E3 := fun y => (1 / (y 0 ^ 2 + y 1 ^ 2)) • P y
  have hopen : IsOpen {y : E3 | R_in < cylRho y} :=
    isOpen_lt continuous_const (Real.continuous_sqrt.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)))
  have hloc : vCyl R_in =ᶠ[𝓝 x] g := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy2 : ¬ (y 0 ^ 2 + y 1 ^ 2 ≤ R_in ^ 2) := by
      have : R_in ^ 2 < cylRho y ^ 2 := by nlinarith [hR]
      linarith [cylRho_sq y]
    ext i
    simp [vCyl, g, P, hy2, hPeZ]
    fin_cases i <;> simp [eZ, EuclideanSpace.single] <;> ring
  have hfd_r2 : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
       (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have hsum := h0.add h1
    have hL : ((2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x ^ (2 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x ^ (2 - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) =
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
         (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) := by
      ext w; simp
    rw [hL] at hsum
    exact hsum
  have hfd_inv : HasFDerivAt (fun y : E3 => 1 / (y 0 ^ 2 + y 1 ^ 2))
      (-(1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
         (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) x := by
    have h1 := (hasDerivAt_inv hr2_pos.ne').comp_hasFDerivAt x hfd_r2
    have hfn : (Inv.inv ∘ fun y : E3 => y 0 ^ 2 + y 1 ^ 2) = fun y => 1 / (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; simp [one_div]
    rw [hfn] at h1
    rwa [show (-((x 0 ^ 2 + x 1 ^ 2) ^ 2)⁻¹ : ℝ) •
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
         (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) =
        -(1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
           (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) by
      ext w; simp] at h1
  have hfd_g : HasFDerivAt g
      ((1 / (x 0 ^ 2 + x 1 ^ 2)) • P +
       ((-(1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
         ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).smulRight (P x))) x :=
    hfd_inv.smul (P.hasFDerivAt (x := x))
  have hfd_eq : fderiv ℝ (vCyl R_in) x =
      (1 / (x 0 ^ 2 + x 1 ^ 2)) • P +
      ((-(1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
         (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).smulRight (P x)) := by
    rw [hloc.fderiv_eq, hfd_g.fderiv]
  ext i j
  simp only [symGrad, Matrix.of_apply, hfd_eq]
  simp [P, hPeZ]
  fin_cases i <;> fin_cases j <;> simp [eZ, EuclideanSpace.single] <;> field_simp [hr2_pos.ne'] <;> ring

lemma divV_vCyl_ext {R_in : ℝ} (hR : 0 < R_in) {x : E3} (hx : R_in < cylRho x) :
    divV (vCyl R_in) x = 0 := by
  unfold divV
  rw [symGrad_vCyl_ext hR hx]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  ring

lemma neg_frobInner_maxwell_vCyl_bore {μ₀ R_in : ℝ} (hμ : 0 < μ₀) (hR : 0 < R_in)
    {x : E3} (hx : cylRho x < R_in) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vCyl R_in) x) =
      B 2 ^ 2 / (μ₀ * R_in ^ 2) := by
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [symGrad_vCyl_bore hR hx]
  unfold frobInner maxwellTensor
  simp only [Matrix.of_apply, Fin.sum_univ_three, hBsq]
  norm_num
  field_simp [hμ.ne', hR.ne']
  ring

lemma neg_frobInner_maxwell_vCyl_ext {μ₀ R_in : ℝ} (hμ : 0 < μ₀) (hR : 0 < R_in)
    {x : E3} (hx : R_in < cylRho x) (B : E3) :
    -frobInner (maxwellTensor μ₀ B) (symGrad (vCyl R_in) x) =
      (vecRho B x ^ 2 - vecPhi B x ^ 2) / (μ₀ * cylRho x ^ 2) := by
  have hx_pos : 0 < cylRho x := lt_trans hR hx
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := cylRho_sq x
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hBρ : vecRho B x = (B 0 * x 0 + B 1 * x 1) / cylRho x := by
    unfold vecRho eRho
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hBφ : vecPhi B x = (-B 0 * x 1 + B 1 * x 0) / cylRho x := by
    unfold vecPhi ePhi
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [symGrad_vCyl_ext hR hx, hBρ, hBφ]
  unfold frobInner maxwellTensor
  simp only [Matrix.of_apply, Fin.sum_univ_three, hBsq]
  norm_num
  have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hx_pos]
  have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
      _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
  field_simp [hμ.ne', hx_pos.ne', hne]
  rw [h4]; ring

lemma frobInner_stress_vCyl_ext {R_in : ℝ} (hR : 0 < R_in) {x : E3} (hx : R_in < cylRho x)
    {A : Mat3} (hA : A.IsHermitian) :
    frobInner A (symGrad (vCyl R_in) x) =
      (compPhiPhi A x - compRhoRho A x) / cylRho x ^ 2 := by
  have hx_pos : 0 < cylRho x := lt_trans hR hx
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := cylRho_sq x
  have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hx_pos]
  have hsym01 : A 0 1 = A 1 0 := by
    have h := congrFun (congrFun hA 1) 0; simpa [Matrix.conjTranspose_apply] using h
  rw [symGrad_vCyl_ext hR hx]
  unfold frobInner compPhiPhi compRhoRho quadForm ePhi eRho
  simp only [Matrix.of_apply, WithLp.ofLp_toLp, Fin.sum_univ_three]
  norm_num
  have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
      _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
  rw [hsym01]
  field_simp [hx_pos.ne', hne]
  rw [h4]; ring

/-- Pointwise von Mises bound for Theorem 1(a): `|σ_{φφ} - σ_{ρρ}| ≤ (2 / √3) σ_Y^vM`. -/
lemma abs_phi_sub_rho_le_vonMises {A : Mat3} {σY : ℝ} (hVM : ObeysVonMises A σY)
    {x : E3} (hx : 0 < cylRho x) :
    |compPhiPhi A x - compRhoRho A x| ≤ (2 / Real.sqrt 3) * σY := by
  let D : Mat3 := Matrix.of fun i j => ePhi x i * ePhi x j - eRho x i * eRho x j
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := cylRho_sq x
  have htr : Matrix.trace D = 0 := by
    unfold D ePhi eRho
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, WithLp.ofLp_toLp, Fin.sum_univ_three]
    norm_num; ring
  have hAD : frobInner A D = compPhiPhi A x - compRhoRho A x := by
    unfold frobInner D compPhiPhi compRhoRho quadForm
    simp only [Matrix.of_apply, Fin.sum_univ_three]; ring
  have hD2 : frobNormSq D = 2 := by
    unfold frobNormSq frobInner D ePhi eRho
    simp only [Matrix.of_apply, WithLp.ofLp_toLp, Fin.sum_univ_three]
    norm_num
    field_simp [hx.ne']
    have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
      calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
        _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
    rw [h4]; ring
  have h1 := abs_frobInner_le_vonMises (A := A) (D := D) htr
  rw [hAD, hD2] at h1
  have hcoeff : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 2 = 2 / Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 : ℝ) * 2 = 4 / 3 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  calc |compPhiPhi A x - compRhoRho A x|
      ≤ (Real.sqrt (2 / 3 : ℝ) * Real.sqrt 2) * vonMisesStress A := by linarith
    _ = (2 / Real.sqrt 3) * vonMisesStress A := by rw [hcoeff]
    _ ≤ (2 / Real.sqrt 3) * σY := mul_le_mul_of_nonneg_left hVM.2 (by positivity)

/-! ## Pointwise Stress Bounds for Theorem 2 (Eq. 3.9) -/

/-- **Theorem 2 (Pointwise Tresca & von Mises Bounds, Eq. 3.9):**
At any point `x` with `cylRho x > 0` and any `λ ≥ 0`:
1. Under Tresca yield `σ₁ - σ₃ ≤ σY`: `|I_σ(x; λ)| ≤ max(1/ρ² + λ, 2λ) σY`.
2. Under von Mises yield `σ_vM ≤ σY`: `|I_σ(x; λ)| ≤ 2 √(λ² + 1/(3 ρ⁴)) σY`. -/
theorem thm_2_pointwise_stress_bounds {A : Mat3} {lam σY : ℝ} (hlam : 0 ≤ lam)
    {x : E3} (hx : 0 < cylRho x) :
    (ObeysTresca A σY →
      |(1 / cylRho x ^ 2 - lam) * compRhoRho A x
        - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x
        + 2 * lam * compZZ A| ≤ max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY) ∧
    (ObeysVonMises A σY →
      |(1 / cylRho x ^ 2 - lam) * compRhoRho A x
        - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x
        + 2 * lam * compZZ A| ≤ 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY) := by
  have heρ := norm_eRho hx
  have heφ := norm_ePhi hx
  have hez : ‖eZ‖ = 1 := norm_e3_single 2
  have hzz : compZZ A = quadForm A eZ eZ := by
    unfold compZZ quadForm eZ
    simp [EuclideanSpace.single]
  constructor
  · intro hT
    have hρφ : |compRhoRho A x - compPhiPhi A x| ≤ σY := by
      rw [abs_le]
      have h1 := quadForm_sub_le_of_tresca hT heφ heρ
      have h2 := quadForm_sub_le_of_tresca hT heρ heφ
      unfold compRhoRho compPhiPhi; exact ⟨by linarith, h2⟩
    have hzφ : |compZZ A - compPhiPhi A x| ≤ σY := by
      rw [hzz, abs_le]
      have h1 := quadForm_sub_le_of_tresca hT heφ hez
      have h2 := quadForm_sub_le_of_tresca hT hez heφ
      unfold compPhiPhi; exact ⟨by linarith, h2⟩
    have hzρ : |compZZ A - compRhoRho A x| ≤ σY := by
      rw [hzz, abs_le]
      have h1 := quadForm_sub_le_of_tresca hT heρ hez
      have h2 := quadForm_sub_le_of_tresca hT hez heρ
      unfold compRhoRho; exact ⟨by linarith, h2⟩
    by_cases hcase : lam ≤ 1 / cylRho x ^ 2
    · have hrew : (1 / cylRho x ^ 2 - lam) * compRhoRho A x
          - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x + 2 * lam * compZZ A =
          (1 / cylRho x ^ 2 - lam) * (compRhoRho A x - compPhiPhi A x) +
          (2 * lam) * (compZZ A - compPhiPhi A x) := by ring
      rw [hrew, max_eq_left (by linarith)]
      calc |(1 / cylRho x ^ 2 - lam) * (compRhoRho A x - compPhiPhi A x) +
            (2 * lam) * (compZZ A - compPhiPhi A x)|
          ≤ |(1 / cylRho x ^ 2 - lam) * (compRhoRho A x - compPhiPhi A x)| +
            |(2 * lam) * (compZZ A - compPhiPhi A x)| := abs_add_le _ _
        _ = (1 / cylRho x ^ 2 - lam) * |compRhoRho A x - compPhiPhi A x| +
            (2 * lam) * |compZZ A - compPhiPhi A x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / cylRho x ^ 2 - lam),
              abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam)]
        _ ≤ (1 / cylRho x ^ 2 - lam) * σY + (2 * lam) * σY := by
            exact add_le_add (mul_le_mul_of_nonneg_left hρφ (by linarith))
              (mul_le_mul_of_nonneg_left hzφ (by linarith))
        _ = (1 / cylRho x ^ 2 + lam) * σY := by ring
    · have hge : 1 / cylRho x ^ 2 ≤ lam := le_of_not_ge hcase
      have hrew : (1 / cylRho x ^ 2 - lam) * compRhoRho A x
          - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x + 2 * lam * compZZ A =
          (lam - 1 / cylRho x ^ 2) * (compZZ A - compRhoRho A x) +
          (lam + 1 / cylRho x ^ 2) * (compZZ A - compPhiPhi A x) := by ring
      rw [hrew, max_eq_right (by linarith)]
      have hpos_sum : 0 ≤ lam + 1 / cylRho x ^ 2 := by positivity
      calc |(lam - 1 / cylRho x ^ 2) * (compZZ A - compRhoRho A x) +
            (lam + 1 / cylRho x ^ 2) * (compZZ A - compPhiPhi A x)|
          ≤ |(lam - 1 / cylRho x ^ 2) * (compZZ A - compRhoRho A x)| +
            |(lam + 1 / cylRho x ^ 2) * (compZZ A - compPhiPhi A x)| := abs_add_le _ _
        _ = (lam - 1 / cylRho x ^ 2) * |compZZ A - compRhoRho A x| +
            (lam + 1 / cylRho x ^ 2) * |compZZ A - compPhiPhi A x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ lam - 1 / cylRho x ^ 2),
              abs_of_nonneg hpos_sum]
        _ ≤ (lam - 1 / cylRho x ^ 2) * σY + (lam + 1 / cylRho x ^ 2) * σY := by
            exact add_le_add (mul_le_mul_of_nonneg_left hzρ (by linarith))
              (mul_le_mul_of_nonneg_left hzφ hpos_sum)
        _ = (2 * lam) * σY := by ring
  · intro hVM
    let D : Mat3 := Matrix.of fun i j =>
      (1 / cylRho x ^ 2 - lam) * (eRho x i * eRho x j)
        - (1 / cylRho x ^ 2 + lam) * (ePhi x i * ePhi x j)
        + 2 * lam * (eZ i * eZ j)
    have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := cylRho_sq x
    have htr : Matrix.trace D = 0 := by
      unfold D eRho ePhi eZ
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, EuclideanSpace.single,
        PiLp.single_apply, Fin.sum_univ_three]
      norm_num
      field_simp [hx.ne']
      have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
        calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
          _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
      rw [h4, hρ2]; ring
    have hAD : frobInner A D = (1 / cylRho x ^ 2 - lam) * compRhoRho A x
        - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x + 2 * lam * compZZ A := by
      rw [hzz]
      unfold frobInner D compRhoRho compPhiPhi quadForm
      simp only [Matrix.of_apply, Fin.sum_univ_three]; ring
    have hD2 : frobNormSq D = 6 * lam ^ 2 + 2 / cylRho x ^ 4 := by
      unfold frobNormSq frobInner D eRho ePhi eZ
      simp only [Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply, Fin.sum_univ_three]
      norm_num
      have h4 : cylRho x ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
        calc cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 := by ring
          _ = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [hρ2]
      have h8 : cylRho x ^ 8 = (x 0 ^ 2 + x 1 ^ 2) ^ 4 := by
        calc cylRho x ^ 8 = (cylRho x ^ 4) ^ 2 := by ring
          _ = (x 0 ^ 2 + x 1 ^ 2) ^ 4 := by rw [h4]; ring
      field_simp [hx.ne']
      rw [h8, h4, hρ2]; ring
    have h1 := abs_frobInner_le_vonMises (A := A) (D := D) htr
    rw [hAD, hD2] at h1
    have hcoeff : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (6 * lam ^ 2 + 2 / cylRho x ^ 4) =
        2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        show (2 / 3 : ℝ) * (6 * lam ^ 2 + 2 / cylRho x ^ 4) =
          4 * (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc |(1 / cylRho x ^ 2 - lam) * compRhoRho A x
          - (1 / cylRho x ^ 2 + lam) * compPhiPhi A x + 2 * lam * compZZ A|
        ≤ (Real.sqrt (2 / 3 : ℝ) * Real.sqrt (6 * lam ^ 2 + 2 / cylRho x ^ 4)) *
            vonMisesStress A := by linarith
      _ = 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * vonMisesStress A := by rw [hcoeff]
      _ ≤ 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY :=
          mul_le_mul_of_nonneg_left hVM.2 (by positivity)

/-! ## Cylindrical Measure-Zero Boundary and Annular Volume Integrals -/

/-- Measure-preserving equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `x ↦ (x 2, (x 0, x 1))`. -/
def e3ToZCyl : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma volume_preserving_e3ToZCyl :
    MeasurePreserving e3ToZCyl (volume : Measure E3) (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      (volume : Measure (Fin 3 → ℝ)) (volume.prod (volume : Measure (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
      (volume.prod (volume : Measure (Fin 2 → ℝ))) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

lemma e3ToZCyl_apply (x : E3) : e3ToZCyl x = (x 2, (x 0, x 1)) := by
  rfl

lemma measurable_eRho : Measurable eRho := by
  have hc : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable.div hc.measurable
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).measurable.div hc.measurable
  · exact measurable_const

lemma measurable_ePhi : Measurable ePhi := by
  have hc : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).measurable.neg.div hc.measurable
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable.div hc.measurable
  · exact measurable_const

/-- The cylindrical boundary `{x ∈ ℝ³ | ρ(x) = R_in}` has 3D Lebesgue measure `0`. -/
lemma measure_cylSphere_zero {R_in : ℝ} (hR : 0 < R_in) :
    volume {x : E3 | cylRho x = R_in} = 0 := by
  have hcircle2 : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R_in ^ 2} = 0 := by
    let e2 := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have hE2 : MeasurePreserving e2
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume.prod volume : Measure (ℝ × ℝ)) :=
      (volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    rw [← hE2.measure_preimage_emb e2.measurableEmbedding]
    have hpre : e2 ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R_in ^ 2} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R_in := by
      ext y
      simp only [mem_preimage, mem_setOf_eq, Metric.mem_sphere, dist_zero_right, e2,
        MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply]
      have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      constructor
      · intro h
        have h1 : ‖y‖ ^ 2 = R_in ^ 2 := by rw [hsq]; exact h
        nlinarith [norm_nonneg y, hR]
      · intro h; rw [← hsq, h]
    rw [hpre]
    exact Measure.addHaar_sphere volume 0 R_in
  have hpre3 : e3ToZCyl ⁻¹' ((Set.univ : Set ℝ) ×ˢ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R_in ^ 2}) =
      {x : E3 | cylRho x = R_in} := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_setOf_eq, e3ToZCyl_apply]
    constructor
    · intro h
      have h1 : cylRho x ^ 2 = R_in ^ 2 := by rw [cylRho_sq]; exact h
      nlinarith [cylRho_nonneg x, hR]
    · intro h; rw [← cylRho_sq, h]
  rw [← hpre3, volume_preserving_e3ToZCyl.measure_preimage_emb e3ToZCyl.measurableEmbedding,
    Measure.prod_prod, hcircle2, mul_zero]

/-- Exact 3D cylindrical annular integral:
`∫_{R_in ≤ ρ ≤ R_out, |z| ≤ L/2} 1 / (2π ρ²) dV = L ln(R_out / R_in)`. -/
theorem integral_cylAnnulus_inv_rho_sq {R_in R_out L : ℝ} (hRin : 0 < R_in)
    (hRout : R_in ≤ R_out) (hL : 0 ≤ L) :
    ∫ x in cylAnnulus R_in R_out L, (1 / (2 * Real.pi * cylRho x ^ 2)) =
      L * Real.log (R_out / R_in) := by
  let A2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | R_in ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R_out ^ 2}
  let Iz : Set ℝ := Set.Icc (-L / 2) (L / 2)
  have hA2_meas : MeasurableSet A2 :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet.inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hpre : e3ToZCyl ⁻¹' (Iz ×ˢ A2) = cylAnnulus R_in R_out L := by
    ext x
    simp only [mem_preimage, mem_prod, Iz, A2, cylAnnulus, mem_Icc, mem_setOf_eq, e3ToZCyl_apply,
      abs_le]
    have hρ2 := cylRho_sq x
    have hρ0 := cylRho_nonneg x
    have hRout0 : 0 ≤ R_out := le_trans hRin.le hRout
    constructor
    · rintro ⟨⟨hz1, hz2⟩, h1, h2⟩
      refine ⟨?_, ?_, ⟨by linarith, by linarith⟩⟩ <;> nlinarith
    · rintro ⟨h1, h2, hz1, hz2⟩
      exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  have h3d : ∫ x in cylAnnulus R_in R_out L, (1 / (2 * Real.pi * cylRho x ^ 2)) =
      ∫ q in Iz ×ˢ A2, (1 / (2 * Real.pi * (q.2.1 ^ 2 + q.2.2 ^ 2))) ∂(volume.prod (volume.prod volume)) := by
    rw [← hpre]
    have hcomp := volume_preserving_e3ToZCyl.setIntegral_preimage_emb e3ToZCyl.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => 1 / (2 * Real.pi * (q.2.1 ^ 2 + q.2.2 ^ 2))) (Iz ×ˢ A2)
    rw [← hcomp]
    refine setIntegral_congr_fun (measurableSet_preimage e3ToZCyl.measurable
      (measurableSet_Icc.prod hA2_meas)) fun x _ => ?_
    simp [e3ToZCyl_apply, cylRho_sq]
  rw [h3d]
  have hprod : ∫ q in Iz ×ˢ A2, (1 / (2 * Real.pi * (q.2.1 ^ 2 + q.2.2 ^ 2))) ∂(volume.prod (volume.prod volume)) =
      (∫ _z in Iz, (1 : ℝ)) * (∫ p in A2, (1 / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)))) := by
    have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume.prod volume : Measure (ℝ × ℝ)))
      (f := fun _ : ℝ => (1 : ℝ))
      (g := fun p : ℝ × ℝ => 1 / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) Iz A2
    simpa only [one_mul, Measure.volume_eq_prod] using h1
  rw [hprod]
  have hIz : ∫ _z in Iz, (1 : ℝ) = L := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
    simp; ring
  have hA2 : ∫ p in A2, (1 / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) = Real.log (R_out / R_in) := by
    rw [← integral_indicator hA2_meas, ← integral_comp_polarCoord_symm]
    have hcongr : ∫ q in polarCoord.target,
        q.1 • A2.indicator (fun p : ℝ × ℝ => 1 / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2))) (polarCoord.symm q) =
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.Icc R_in R_out).indicator (fun r : ℝ => 1 / (2 * Real.pi * r)) q.1 * (fun _ : ℝ => (1 : ℝ)) q.2 := by
      rw [polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      have hq1_pos : 0 < q.1 := hq.1
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      have hsc : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have h1 := Real.cos_sq_add_sin_sq q.2; nlinarith
      by_cases hmem : q.1 ∈ Set.Icc R_in R_out
      · have hA : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∈ A2 := by
          simp only [A2, mem_setOf_eq, hsc]
          exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
        simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hmem, hsc]
        field_simp [hq1_pos.ne', Real.pi_pos.ne']
      · have hnotA : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∉ A2 := by
          simp only [A2, mem_setOf_eq, hsc]
          intro ⟨h1, h2⟩
          exact hmem ⟨by nlinarith [hRin], by nlinarith [le_trans hRin.le hRout]⟩
        simp [Set.indicator_of_notMem hnotA, Set.indicator_of_notMem hmem]
    rw [hcongr]
    have hprod2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := (Set.Icc R_in R_out).indicator (fun r : ℝ => 1 / (2 * Real.pi * r)))
      (g := fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    rw [Measure.volume_eq_prod, hprod2]
    have hθ : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      simp; ring
    have hr : ∫ r in Set.Ioi (0 : ℝ), (Set.Icc R_in R_out).indicator (fun r : ℝ => 1 / (2 * Real.pi * r)) r =
        (1 / (2 * Real.pi)) * Real.log (R_out / R_in) := by
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc R_in R_out = Set.Icc R_in R_out :=
        Set.inter_eq_right.mpr fun r hr => lt_of_lt_of_le hRin hr.1
      rw [setIntegral_indicator measurableSet_Icc, hinter,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hRout]
      have hfn : (fun r : ℝ => 1 / (2 * Real.pi * r)) = fun r => (1 / (2 * Real.pi)) * r⁻¹ := by
        ext r; field_simp
      rw [hfn, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hRin (lt_of_lt_of_le hRin hRout)]
    rw [hθ, hr]
    field_simp [Real.pi_pos.ne']
  rw [hIz, hA2]

/-! ## Theorem 1(a): Exact 3D Cylindrical Identity and Logarithmic Ceilings -/

/-- **Theorem 1(a) (Exact 3D Weighted-Virial Identity, Eq. 3.1):**
For any static equilibrium (H1)–(H3) with clear cylindrical bore `Ωs ⊆ {ρ ≥ R_in}` (`R_in > 0`),
`(∫_{ρ < R_in} (p + B_z² / (2 μ₀)) / (π R_in²) dV)
  + (∫_{ρ > R_in} (B_ρ² - B_φ²) / (2π μ₀ ρ²) dV)
  = ∫_{Ωs} (σ_{φφ} - σ_{ρρ}) / (2π ρ²) dV`. -/
theorem thm_1a_cylindrical_identity {μ₀ R_in : ℝ} (hR : 0 < R_in)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x}) :
    (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) +
      (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2)) =
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) := by
  have hcut := lemma1_cutoff h (isLinearGrowthLip_vCyl hR)
  have hzero := measure_cylSphere_zero hR
  have hμ := h.hμ₀
  have hpi := Real.pi_pos
  have hLip := lipschitzWith_vCyl hR
  have hpart_ae : (cylBore R_in ∪ cylExt R_in : Set E3) =ᵐ[volume] (Set.univ : Set E3) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) measure_empty, ?_⟩
    have hsub : (Set.univ : Set E3) \ (cylBore R_in ∪ cylExt R_in) ⊆ {x : E3 | cylRho x = R_in} := by
      intro x hx
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inl hlt)
      · exact hx.2 (Or.inr hgt)
    exact measure_mono_null hsub hzero
  have hdisj : Disjoint (cylBore R_in) (cylExt R_in) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (show cylRho _ < R_in from h1) (show R_in < cylRho _ from h2)
  have hcont_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have hbore_meas : MeasurableSet (cylBore R_in) := (isOpen_lt hcont_rho continuous_const).measurableSet
  have hext_meas : MeasurableSet (cylExt R_in) := (isOpen_lt continuous_const hcont_rho).measurableSet
  -- Integrability of `-T_M : D(vCyl)` and `p * divV vCyl`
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
  -- Split `-∫ T_M : D(vCyl)` across `cylBore` and `cylExt`
  have hTM_split : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vCyl R_in) x)) =
      (∫ x in cylBore R_in, B x 2 ^ 2 / (μ₀ * R_in ^ 2)) +
      (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)) := by
    rw [← integral_neg, ← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hTM_int.integrableOn hTM_int.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hbore_meas fun x hx => neg_frobInner_maxwell_vCyl_bore hμ hR hx (B x)
    · exact setIntegral_congr_fun hext_meas fun x hx => neg_frobInner_maxwell_vCyl_ext hμ hR hx (B x)
  -- Split `∫ p * divV vCyl` across `cylBore` and `cylExt` (vanishes on `cylExt`!)
  have hp_int_bore : IntegrableOn (fun x => p x * (2 / R_in ^ 2)) (cylBore R_in) volume :=
    (h.hp_int.mul_const (2 / R_in ^ 2)).integrableOn
  have hp_split : ∫ x, p x * divV (vCyl R_in) x =
      ∫ x in cylBore R_in, p x * (2 / R_in ^ 2) := by
    have hae : (fun x => p x * divV (vCyl R_in) x) =ᵐ[volume]
        (cylBore R_in).indicator (fun x => p x * (2 / R_in ^ 2)) := by
      have hcompl : ∀ᵐ x ∂volume, x ∈ cylBore R_in ∨ x ∈ cylExt R_in := by
        rw [ae_iff]
        have hsub : {x : E3 | ¬ (x ∈ cylBore R_in ∨ x ∈ cylExt R_in)} ⊆ {x : E3 | cylRho x = R_in} := by
          intro x hx
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hx (Or.inl hlt)
          · exact hx (Or.inr hgt)
        exact measure_mono_null hsub hzero
      filter_upwards [hcompl] with x hx
      rcases hx with hb | he
      · rw [Set.indicator_of_mem hb, divV_vCyl_bore hR hb]
      · have hnb : x ∉ cylBore R_in := fun hb => lt_asymm (show cylRho x < R_in from hb) (show R_in < cylRho x from he)
        rw [Set.indicator_of_notMem hnb, divV_vCyl_ext hR he, mul_zero]
    rw [integral_congr_ae hae, integral_indicator hbore_meas]
  -- Simplify RHS on `Ωs`: since `Ωs ⊆ {ρ ≥ R_in}` and `{ρ = R_in}` has measure `0`, `ρ > R_in` a.e. on `Ωs`!
  have hσ_rhs : ∫ x in Ωs, frobInner (σ x) (symGrad (vCyl R_in) x) =
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2 := by
    refine setIntegral_congr_ae h.hΩ_meas ?_
    have hnot_eq : ∀ᵐ x ∂volume, cylRho x ≠ R_in := by
      rw [ae_iff]; simpa using hzero
    filter_upwards [h.hσ_sym, hnot_eq] with x hσsym hne hxΩ
    have hge : R_in ≤ cylRho x := hbore hxΩ
    have hgt : R_in < cylRho x := lt_of_le_of_ne hge (Ne.symm hne)
    exact frobInner_stress_vCyl_ext hR hgt hσsym
  -- Combine `hTM_split`, `hp_split`, `hσ_rhs` into `hcut` and divide by `2π`!
  rw [hTM_split, hp_split, hσ_rhs] at hcut
  have hB_bore_int : IntegrableOn (fun x => B x 2 ^ 2 / (μ₀ * R_in ^ 2)) (cylBore R_in) volume := by
    have h1 := hTM_int.integrableOn (s := cylBore R_in)
    exact h1.congr_fun (fun x hx => neg_frobInner_maxwell_vCyl_bore hμ hR hx (B x)) hbore_meas
  have hsum_bore : (∫ x in cylBore R_in, B x 2 ^ 2 / (μ₀ * R_in ^ 2)) +
      (∫ x in cylBore R_in, p x * (2 / R_in ^ 2)) =
      2 * Real.pi * ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    rw [← integral_add hB_bore_int hp_int_bore, ← integral_const_mul]
    refine setIntegral_congr_fun hbore_meas fun x _ => ?_
    field_simp [hμ.ne', hR.ne', hpi.ne']
    ring
  have hsum_ext : ∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2) =
      2 * Real.pi * ∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hρ : 0 < cylRho x := lt_trans hR hx
    field_simp [hμ.ne', hρ.ne', hpi.ne']
  have hsum_rhs : ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2 =
      2 * Real.pi * ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
    have hρ : 0 < cylRho x := lt_of_lt_of_le hR (hbore hx)
    field_simp [hρ.ne', hpi.ne']
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have h2pi_eq : 2 * Real.pi *
      ((∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) +
       (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2))) =
      2 * Real.pi * ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) := by
    linarith [hcut, hsum_bore, hsum_ext, hsum_rhs]
  exact mul_left_cancel₀ h2pi_ne h2pi_eq

/-- **Theorem 1(a) (Uniform Tresca & von Mises Logarithmic Ceilings, Eqs. 3.2–3.3):**
For any finite-length 3D poloidal magnet (`B_φ = 0` a.e. on `{ρ > R_in}`) with support in
`{R_in ≤ ρ ≤ R_out, |z| ≤ L/2}` (`R_in > 0`, `R_in ≤ R_out`, `L > 0`):
1. Under uniform Tresca yield `σY`: `(1/L) ∫_{ρ < R_in} (p + B_z²/(2 μ₀)) / (π R_in²) dV ≤ σY ln(R_out/R_in)`.
2. Under uniform von Mises yield `σY`: `(1/L) ∫_{ρ < R_in} (p + B_z²/(2 μ₀)) / (π R_in²) dV ≤ (2/√3) σY ln(R_out/R_in)`. -/
theorem thm_1a_cylindrical_log {μ₀ R_in R_out L σY : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hpoloidal : ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0) :
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) →
      (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
        σY * Real.log (R_out / R_in)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) σY) →
      (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
        (2 / Real.sqrt 3) * σY * Real.log (R_out / R_in)) := by
  have hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x} := fun x hx => (hΩ_sub hx).1
  have hid := thm_1a_cylindrical_identity hRin h hbore
  have hμ := h.hμ₀
  have hpi := Real.pi_pos
  -- Fringing integral `∫_{ρ > R_in} (B_ρ² - B_φ²) / (2π μ₀ ρ²) ≥ 0` when `B_φ = 0` a.e.
  have hfringe : 0 ≤ ∫ x in cylExt R_in,
      (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpoloidal] with x hφ0
    rw [hφ0, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    positivity
  have hbore_le : ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) ≤
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) := by
    linarith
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
        have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ R_out ^ 2 := by
          rw [← cylRho_sq]; nlinarith [cylRho_nonneg x]
        have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by
          rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
        nlinarith [le_trans hRin.le hRout]
      exact le_of_sq_le_sq hsq (by linarith [le_trans hRin.le hRout])
    exact lt_of_le_of_lt (measure_mono hsub) (measure_closedBall_lt_top (x := (0 : E3)))
  have hinv_int_ann : IntegrableOn (fun x : E3 => 1 / (2 * Real.pi * cylRho x ^ 2))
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
  have hσ_int_Ω : IntegrableOn
      (fun x => (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)) Ωs volume := by
    -- Bounded by `matEntryNorm (σ x) / (2π R_in²)`!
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
    have hc : Continuous cylRho :=
      Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
    have hmeas_q : ∀ (u : E3 → E3), Measurable u →
        AEStronglyMeasurable (fun x => quadForm (σ x) (u x) (u x)) (volume.restrict Ωs) := by
      intro u hu
      have hterm : ∀ i j : Fin 3, AEStronglyMeasurable
          (fun x => u x i * σ x i j * u x j) (volume.restrict Ωs) := fun i j =>
        (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hu).aestronglyMeasurable.mul
          (h.hσ_int i j).aestronglyMeasurable.restrict).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hu).aestronglyMeasurable
      have hfun : (fun x => quadForm (σ x) (u x) (u x)) = fun x =>
          let f := fun i j => u x i * σ x i j * u x j
          (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
        ext x; simp [quadForm, Fin.sum_univ_three]
      rw [hfun]
      exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
        (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
        (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
    have hm_num : AEStronglyMeasurable
        (fun x => compPhiPhi (σ x) x - compRhoRho (σ x) x) (volume.restrict Ωs) :=
      (hmeas_q ePhi measurable_ePhi).sub (hmeas_q eRho measurable_eRho)
    have hinv_meas : Measurable (fun x : E3 => 1 / (2 * Real.pi * cylRho x ^ 2)) :=
      measurable_const.div (measurable_const.mul (hc.measurable.pow_const 2))
    have hm : AEStronglyMeasurable
        (fun x => (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2))
        (volume.restrict Ωs) :=
      (hm_num.mul hinv_meas.aestronglyMeasurable).congr
        (ae_of_all _ fun x => by
          show (compPhiPhi (σ x) x - compRhoRho (σ x) x) * (1 / (2 * Real.pi * cylRho x ^ 2)) =
            (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)
          ring)
    refine ((hnorm.const_mul (2 / (2 * Real.pi * R_in ^ 2))).integrableOn).mono' hm ?_
    filter_upwards [ae_restrict_mem h.hΩ_meas] with x hxΩ
    have hρ_ge : R_in ≤ cylRho x := hbore hxΩ
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin hρ_ge
    have hq_bd : ∀ u : E3, ‖u‖ = 1 → |quadForm (σ x) u u| ≤ matEntryNorm (σ x) := by
      intro u hu
      unfold quadForm matEntryNorm
      calc |∑ i : Fin 3, ∑ j : Fin 3, u i * σ x i j * u j|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, u i * σ x i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |u i * σ x i j * u j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |σ x i j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hui : |u i| ≤ 1 := by
              calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖u‖ := PiLp.norm_apply_le u i
                _ = 1 := hu
            have huj : |u j| ≤ 1 := by
              calc |u j| = ‖u j‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖u‖ := PiLp.norm_apply_le u j
                _ = 1 := hu
            rw [abs_mul, abs_mul]
            calc |u i| * |σ x i j| * |u j| ≤ 1 * |σ x i j| * 1 := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_right hui (abs_nonneg _)) huj (abs_nonneg _)
                    (by linarith [abs_nonneg (σ x i j)])
              _ = |σ x i j| := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * cylRho x ^ 2)]
    have hnum_le : |compPhiPhi (σ x) x - compRhoRho (σ x) x| ≤ 2 * matEntryNorm (σ x) := by
      calc |compPhiPhi (σ x) x - compRhoRho (σ x) x|
          ≤ |compPhiPhi (σ x) x| + |compRhoRho (σ x) x| := abs_sub _ _
        _ ≤ matEntryNorm (σ x) + matEntryNorm (σ x) :=
            add_le_add (hq_bd _ (norm_ePhi hρ_pos)) (hq_bd _ (norm_eRho hρ_pos))
        _ = 2 * matEntryNorm (σ x) := by ring
    have hden_le : 2 * Real.pi * R_in ^ 2 ≤ 2 * Real.pi * cylRho x ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hρ_ge) (by positivity)
    calc |compPhiPhi (σ x) x - compRhoRho (σ x) x| / (2 * Real.pi * cylRho x ^ 2)
        ≤ (2 * matEntryNorm (σ x)) / (2 * Real.pi * R_in ^ 2) :=
          div_le_div₀ (mul_nonneg zero_le_two (matEntryNorm_nonneg _)) hnum_le (by positivity) hden_le
      _ = 2 / (2 * Real.pi * R_in ^ 2) * matEntryNorm (σ x) := by ring
  -- Helper to pass from a uniform pointwise bound `c` on `σ_{φφ} - σ_{ρρ}` to `c * ln(R_out / R_in)`
  have hreduce : ∀ c : ℝ, 0 ≤ c →
      (∀ᵐ x ∂(volume.restrict Ωs), compPhiPhi (σ x) x - compRhoRho (σ x) x ≤ c) →
      (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
        c * Real.log (R_out / R_in) := by
    intro c hc hpt
    have hstep1 : ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) ≤
        ∫ x in Ωs, c * (1 / (2 * Real.pi * cylRho x ^ 2)) := by
      refine integral_mono_ae hσ_int_Ω ((hinv_int_ann.mono_set hΩ_sub).const_mul c) ?_
      filter_upwards [ae_restrict_mem h.hΩ_meas, hpt] with x hxΩ hle
      have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin (hbore hxΩ)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hle (by positivity)
    have hstep2 : ∫ x in Ωs, c * (1 / (2 * Real.pi * cylRho x ^ 2)) ≤
        c * (L * Real.log (R_out / R_in)) := by
      have hmono := setIntegral_mono_set (hinv_int_ann.const_mul c)
        (ae_of_all _ fun x => mul_nonneg hc (one_div_nonneg.mpr
          (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _))))
        (Eventually.of_forall hΩ_sub)
      rw [integral_const_mul (μ := volume.restrict (cylAnnulus R_in R_out L)),
        integral_cylAnnulus_inv_rho_sq hRin hRout hL.le] at hmono
      exact hmono
    have hcomb : ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) ≤
        c * (L * Real.log (R_out / R_in)) := hbore_le.trans (hstep1.trans hstep2)
    calc (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))
        ≤ (1 / L) * (c * (L * Real.log (R_out / R_in))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = c * Real.log (R_out / R_in) := by field_simp [hL.ne']
  constructor
  · intro hT
    refine hreduce σY hσY ?_
    filter_upwards [ae_restrict_mem h.hΩ_meas, hT] with x hxΩ hTx
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin (hbore hxΩ)
    exact quadForm_sub_le_of_tresca hTx (norm_ePhi hρ_pos) (norm_eRho hρ_pos)
  · intro hVM
    refine hreduce ((2 / Real.sqrt 3) * σY) (by positivity) ?_
    filter_upwards [ae_restrict_mem h.hΩ_meas, hVM] with x hxΩ hVMx
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin (hbore hxΩ)
    exact (le_abs_self _).trans (abs_phi_sub_rho_le_vonMises hVMx hρ_pos)

/-! ## Theorem 2: Unified One-Parameter Joint Radial–Axial Master Law (Eq. 3.8) -/

/-- **Theorem 2 (Unified Master Identity, Eq. 3.8):**
For any static equilibrium (H1)–(H3) with hollow central bore `Ωs ⊆ {ρ ≥ R₀}` (`R₀ > 0`) and
every `λ ≥ 0`, combining Theorem 1(a) and Theorem 3 along `v_λ = -v_cyl(R₀) + λ v_dev(e_z)` yields
`(∫_{ρ > R₀} ((1/ρ² + λ) B_φ² + (λ - 1/ρ²) B_ρ² - 2λ B_z²) / μ₀ dV)
 - (∫_{ρ < R₀} ((1/R₀² + 2λ) B_z² - λ (B_ρ² + B_φ²)) / μ₀ dV)
 - (∫_{ρ < R₀} (2 p / R₀²) dV)
 = ∫_{Ωs} I_σ(x; λ) dV`. -/
theorem thm_2_unified_identity {μ₀ R₀ lam : ℝ} (hR₀ : 0 < R₀)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x}) :
    (∫ x in cylExt R₀,
        ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2
          - 2 * lam * B x 2 ^ 2) / μ₀)
      - (∫ x in cylBore R₀,
        ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2
          - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀)
      - (∫ x in cylBore R₀, 2 * p x / R₀ ^ 2) =
      ∫ x in Ωs, stressI σ lam x := by
  have h1a := thm_1a_cylindrical_identity hR₀ h hbore
  have h3 : ∫ x, (‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 - 2 * (inner ℝ (B x) eZ) ^ 2) / μ₀ =
      ∫ x in Ωs, (3 * quadForm (σ x) eZ eZ - Matrix.trace (σ x)) :=
    thm_3_deviatoric_identity h (norm_e3_single 2)
  have hμ := h.hμ₀
  have hpi := Real.pi_pos
  have hzero := measure_cylSphere_zero hR₀
  have hcont_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have hbore_meas : MeasurableSet (cylBore R₀) := (isOpen_lt hcont_rho continuous_const).measurableSet
  have hext_meas : MeasurableSet (cylExt R₀) := (isOpen_lt continuous_const hcont_rho).measurableSet
  have hdisj : Disjoint (cylBore R₀) (cylExt R₀) :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (show cylRho _ < R₀ from h1) (show R₀ < cylRho _ from h2)
  have hpart_ae : (cylBore R₀ ∪ cylExt R₀ : Set E3) =ᵐ[volume] (Set.univ : Set E3) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) measure_empty, ?_⟩
    have hsub : (Set.univ : Set E3) \ (cylBore R₀ ∪ cylExt R₀) ⊆ {x : E3 | cylRho x = R₀} := by
      intro x hx
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inl hlt)
      · exact hx.2 (Or.inr hgt)
    exact measure_mono_null hsub hzero
  -- Check pointwise decomposition: for `cylRho x > 0`, `‖B - B_z e_z‖² = B_ρ² + B_φ²` and
  -- `3 σ_{zz} - tr σ = 2 σ_{zz} - σ_{ρρ} - σ_{φφ}`!
  have hBperp_cyl : ∀ x : E3, 0 < cylRho x →
      ‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 = vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 := by
    intro x hx
    have hρ2 := cylRho_sq x
    have hinner : inner ℝ (B x) eZ = B x 2 := by
      rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
    have hL : ‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 = B x 0 ^ 2 + B x 1 ^ 2 := by
      rw [hinner, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, eZ, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    have hBρ : vecRho (B x) x = (B x 0 * x 0 + B x 1 * x 1) / cylRho x := by
      unfold vecRho eRho; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have hBφ : vecPhi (B x) x = (-B x 0 * x 1 + B x 1 * x 0) / cylRho x := by
      unfold vecPhi ePhi; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hL, hBρ, hBφ]
    field_simp [hx.ne']
    rw [hρ2]; ring
  have htr_cyl : ∀ x : E3, 0 < cylRho x →
      3 * quadForm (σ x) eZ eZ - Matrix.trace (σ x) =
        2 * compZZ (σ x) - compRhoRho (σ x) x - compPhiPhi (σ x) x := by
    intro x hx
    have hρ2 := cylRho_sq x
    have hzz : quadForm (σ x) eZ eZ = σ x 2 2 := by
      unfold quadForm eZ; simp [EuclideanSpace.single]
    rw [hzz]
    unfold compZZ compRhoRho compPhiPhi quadForm eRho ePhi
    simp only [Matrix.trace, Matrix.diag, WithLp.ofLp_toLp, Fin.sum_univ_three]
    norm_num
    field_simp [hx.ne']
    rw [hρ2]; ring
  -- Measure of the `z`-axis `{cylRho x = 0}` is `0` (contained in `{x 0 = 0}`!)
  have haxis_zero : volume {x : E3 | cylRho x = 0} = 0 := by
    have h0 : (volume.prod volume : Measure (ℝ × ℝ)) {(0, 0)} = 0 := by
      rw [← Measure.volume_eq_prod]; exact measure_singleton (0, 0)
    have hpre : e3ToZCyl ⁻¹' ((Set.univ : Set ℝ) ×ˢ {(0, 0)}) = {x : E3 | cylRho x = 0} := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_singleton_iff, Prod.mk.injEq,
        mem_setOf_eq, e3ToZCyl_apply]
      constructor
      · rintro ⟨h0, h1⟩; simp [cylRho, h0, h1]
      · intro h
        have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [← cylRho_sq, h]; norm_num
        exact ⟨by nlinarith, by nlinarith⟩
    rw [← hpre, volume_preserving_e3ToZCyl.measure_preimage_emb e3ToZCyl.measurableEmbedding,
      Measure.prod_prod, h0, mul_zero]
  have hae_pos : ∀ᵐ x ∂volume, 0 < cylRho x := by
    rw [ae_iff]
    have hsub : {x : E3 | ¬ 0 < cylRho x} ⊆ {x : E3 | cylRho x = 0} := fun x hx =>
      le_antisymm (le_of_not_gt hx) (cylRho_nonneg x)
    exact measure_mono_null hsub haxis_zero
  have heZ_norm : ‖eZ‖ = 1 := norm_e3_single 2
  have h3_int : Integrable (fun x => (‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 - 2 * (inner ℝ (B x) eZ) ^ 2) / μ₀) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hBeZ : ∀ x, inner ℝ (B x) eZ = B x 2 := fun x => by
      rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
    have hfn : (fun x => (‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 - 2 * (inner ℝ (B x) eZ) ^ 2) / μ₀) =
        fun x => (‖B x‖ ^ 2 - 3 * B x 2 ^ 2) / μ₀ := by
      ext x
      rw [norm_sub_sq_real, norm_smul, heZ_norm, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, hBeZ x]
      ring
    rw [hfn]
    have hB2_int : Integrable (fun x => B x 2 ^ 2) volume := by
      refine hsq.mono' (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable
        h.hB_L2.aestronglyMeasurable).pow 2) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |B x 2| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) 2
      nlinarith [sq_abs (B x 2), abs_nonneg (B x 2), norm_nonneg (B x)]
    exact (hsq.sub (hB2_int.const_mul 3)).div_const μ₀
  have h3_split : ∫ x, (‖B x - (inner ℝ (B x) eZ) • eZ‖ ^ 2 - 2 * (inner ℝ (B x) eZ) ^ 2) / μ₀ =
      (∫ x in cylBore R₀, (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀) +
      (∫ x in cylExt R₀, (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas h3_int.integrableOn h3_int.integrableOn]
    congr 1
    · refine setIntegral_congr_ae hbore_meas ?_
      filter_upwards [hae_pos] with x hpos _
      have hBeZ : inner ℝ (B x) eZ = B x 2 := by
        rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
      rw [hBperp_cyl x hpos, hBeZ]
    · refine setIntegral_congr_ae hext_meas ?_
      filter_upwards [hae_pos] with x hpos _
      have hBeZ : inner ℝ (B x) eZ = B x 2 := by
        rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
      rw [hBperp_cyl x hpos, hBeZ]
  have h3_ext_int : IntegrableOn (fun x => (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀)
      (cylExt R₀) volume := by
    refine h3_int.integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae hae_pos] with x hpos
    have hBeZ : inner ℝ (B x) eZ = B x 2 := by
      rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
    rw [hBperp_cyl x hpos, hBeZ]
  have h3_bore_int : IntegrableOn (fun x => (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀)
      (cylBore R₀) volume := by
    refine h3_int.integrableOn.congr ?_
    filter_upwards [ae_restrict_of_ae hae_pos] with x hpos
    have hBeZ : inner ℝ (B x) eZ = B x 2 := by
      rw [real_inner_comm, eZ, EuclideanSpace.inner_single_left]; simp
    rw [hBperp_cyl x hpos, hBeZ]
  have hB2_bore_int : IntegrableOn (fun x => B x 2 ^ 2 / (μ₀ * R₀ ^ 2)) (cylBore R₀) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    refine ((hsq.div_const (μ₀ * R₀ ^ 2)).integrableOn).mono'
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable
        h.hB_L2.aestronglyMeasurable).pow 2).mul aestronglyMeasurable_const |>.congr
        (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)).restrict (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |B x 2| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) 2
    exact div_le_div_of_nonneg_right (by nlinarith [sq_abs (B x 2), abs_nonneg (B x 2), norm_nonneg (B x)])
      (by positivity)
  have h1_ext_int : IntegrableOn
      (fun x => (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)) (cylExt R₀) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hmρ : AEStronglyMeasurable (fun x => vecRho (B x) x) volume :=
      continuous_inner.comp_aestronglyMeasurable (h.hB_L2.aestronglyMeasurable.prodMk measurable_eRho.aestronglyMeasurable)
    have hmφ : AEStronglyMeasurable (fun x => vecPhi (B x) x) volume :=
      continuous_inner.comp_aestronglyMeasurable (h.hB_L2.aestronglyMeasurable.prodMk measurable_ePhi.aestronglyMeasurable)
    have hinv_m : Measurable (fun x : E3 => 1 / (μ₀ * cylRho x ^ 2)) :=
      measurable_const.div (measurable_const.mul (hcont_rho.measurable.pow_const 2))
    have hm : AEStronglyMeasurable
        (fun x => (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)) (volume.restrict (cylExt R₀)) :=
      ((((hmρ.pow 2).sub (hmφ.pow 2)).mul hinv_m.aestronglyMeasurable).congr
        (ae_of_all _ fun x => by
          show (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) * (1 / (μ₀ * cylRho x ^ 2)) =
            (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)
          ring)).restrict
    refine ((hsq.div_const (μ₀ * R₀ ^ 2)).integrableOn).mono' hm ?_
    filter_upwards [ae_restrict_mem hext_meas] with x hx
    have hρ_pos : 0 < cylRho x := lt_trans hR₀ hx
    have hsum : vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 ≤ ‖B x‖ ^ 2 := by
      have h1 := hBperp_cyl x hρ_pos
      rw [← h1, norm_sub_sq_real, norm_smul, heZ_norm, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right]
      nlinarith [sq_nonneg (inner ℝ (B x) eZ)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < μ₀ * cylRho x ^ 2)]
    have hnum : |vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2| ≤ ‖B x‖ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (vecRho (B x) x), sq_nonneg (vecPhi (B x) x)]
    have hden : μ₀ * R₀ ^ 2 ≤ μ₀ * cylRho x ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hx.le) hμ.le
    exact div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
  -- Combine exterior integrals: `lam * h3_ext - h1_ext`
  have hext_comb : lam * (∫ x in cylExt R₀, (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀) -
      (∫ x in cylExt R₀, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2)) =
      ∫ x in cylExt R₀,
        ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2) / μ₀ := by
    rw [← integral_const_mul, ← integral_sub (h3_ext_int.const_mul lam) h1_ext_int]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hρ_pos : 0 < cylRho x := lt_trans hR₀ hx
    field_simp [hμ.ne', hρ_pos.ne']
    ring
  -- Combine bore integrals: `-(2π) * h1a_bore + lam * h3_bore`
  have hbore_comb : -(2 * Real.pi * ∫ x in cylBore R₀, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R₀ ^ 2)) +
      lam * (∫ x in cylBore R₀, (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀) =
      -(∫ x in cylBore R₀, ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2
        - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀) -
      (∫ x in cylBore R₀, 2 * p x / R₀ ^ 2) := by
    have hp_bore_int : IntegrableOn (fun x => 2 * p x / R₀ ^ 2) (cylBore R₀) volume :=
      ((h.hp_int.const_mul 2).div_const (R₀ ^ 2)).integrableOn
    have h1a_bore_split : 2 * Real.pi * ∫ x in cylBore R₀, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R₀ ^ 2) =
        (∫ x in cylBore R₀, 2 * p x / R₀ ^ 2) + (∫ x in cylBore R₀, B x 2 ^ 2 / (μ₀ * R₀ ^ 2)) := by
      rw [← integral_add hp_bore_int hB2_bore_int, ← integral_const_mul]
      refine setIntegral_congr_fun hbore_meas fun x _ => ?_
      field_simp [hμ.ne', hR₀.ne', hpi.ne']
    have hB_comb : (∫ x in cylBore R₀, B x 2 ^ 2 / (μ₀ * R₀ ^ 2)) -
        lam * (∫ x in cylBore R₀, (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2 - 2 * B x 2 ^ 2) / μ₀) =
        ∫ x in cylBore R₀, ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2
          - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀ := by
      rw [← integral_const_mul, ← integral_sub hB2_bore_int (h3_bore_int.const_mul lam)]
      refine setIntegral_congr_fun hbore_meas fun x _ => ?_
      field_simp [hμ.ne', hR₀.ne']; ring
    linarith
  -- Combine RHS integrals on `Ωs`: `-(2π) * h1a_rhs + lam * h3_rhs = ∫_{Ωs} I_σ(x; λ)`
  have hσ_rhs_comb : -(2 * Real.pi * ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)) +
      lam * (∫ x in Ωs, (3 * quadForm (σ x) eZ eZ - Matrix.trace (σ x))) =
      ∫ x in Ωs, stressI σ lam x := by
    -- Both integrands are integrable on `Ωs` (bounded by `matEntryNorm (σ x)`)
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
    have h3_rhs_int : IntegrableOn (fun x => 3 * quadForm (σ x) eZ eZ - Matrix.trace (σ x)) Ωs volume := by
      have hfn : (fun x => 3 * quadForm (σ x) eZ eZ - Matrix.trace (σ x)) =
          fun x => 2 * σ x 2 2 - σ x 0 0 - σ x 1 1 := by
        ext x
        have hzz : quadForm (σ x) eZ eZ = σ x 2 2 := by unfold quadForm eZ; simp [EuclideanSpace.single]
        rw [hzz]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring
      rw [hfn]
      exact ((((h.hσ_int 2 2).const_mul 2).sub (h.hσ_int 0 0)).sub (h.hσ_int 1 1)).integrableOn
    have h1_rhs_int : IntegrableOn
        (fun x => (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2) Ωs volume := by
      have hmeas_q : ∀ (u : E3 → E3), Measurable u →
          AEStronglyMeasurable (fun x => quadForm (σ x) (u x) (u x)) (volume.restrict Ωs) := by
        intro u hu
        have hterm : ∀ i j : Fin 3, AEStronglyMeasurable
            (fun x => u x i * σ x i j * u x j) (volume.restrict Ωs) := fun i j =>
          (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hu).aestronglyMeasurable.mul
            (h.hσ_int i j).aestronglyMeasurable.restrict).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hu).aestronglyMeasurable
        have hfun : (fun x => quadForm (σ x) (u x) (u x)) = fun x =>
            let f := fun i j => u x i * σ x i j * u x j
            (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
          ext x; simp [quadForm, Fin.sum_univ_three]
        rw [hfun]
        exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
          (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
          (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
      have hinv_m : Measurable (fun x : E3 => 1 / cylRho x ^ 2) :=
        measurable_const.div (hcont_rho.measurable.pow_const 2)
      have hm : AEStronglyMeasurable
          (fun x => (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2) (volume.restrict Ωs) :=
        (((hmeas_q ePhi measurable_ePhi).sub (hmeas_q eRho measurable_eRho)).mul hinv_m.aestronglyMeasurable).congr
          (ae_of_all _ fun x => by
            show (compPhiPhi (σ x) x - compRhoRho (σ x) x) * (1 / cylRho x ^ 2) =
              (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2
            ring)
      refine ((hnorm.const_mul (2 / R₀ ^ 2)).integrableOn).mono' hm ?_
      filter_upwards [ae_restrict_mem h.hΩ_meas] with x hxΩ
      have hρ_ge : R₀ ≤ cylRho x := hbore hxΩ
      have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hR₀ hρ_ge
      have hq_bd : ∀ u : E3, ‖u‖ = 1 → |quadForm (σ x) u u| ≤ matEntryNorm (σ x) := by
        intro u hu
        unfold quadForm matEntryNorm
        calc |∑ i : Fin 3, ∑ j : Fin 3, u i * σ x i j * u j|
            ≤ ∑ i : Fin 3, |∑ j : Fin 3, u i * σ x i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |u i * σ x i j * u j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |σ x i j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hui : |u i| ≤ 1 := by
                calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖u‖ := PiLp.norm_apply_le u i
                  _ = 1 := hu
              have huj : |u j| ≤ 1 := by
                calc |u j| = ‖u j‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖u‖ := PiLp.norm_apply_le u j
                  _ = 1 := hu
              rw [abs_mul, abs_mul]
              calc |u i| * |σ x i j| * |u j| ≤ 1 * |σ x i j| * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hui (abs_nonneg _)) huj (abs_nonneg _)
                      (by linarith [abs_nonneg (σ x i j)])
                _ = |σ x i j| := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hρ_pos)]
      have hnum : |compPhiPhi (σ x) x - compRhoRho (σ x) x| ≤ 2 * matEntryNorm (σ x) := by
        calc |compPhiPhi (σ x) x - compRhoRho (σ x) x|
            ≤ |compPhiPhi (σ x) x| + |compRhoRho (σ x) x| := abs_sub _ _
          _ ≤ matEntryNorm (σ x) + matEntryNorm (σ x) :=
              add_le_add (hq_bd _ (norm_ePhi hρ_pos)) (hq_bd _ (norm_eRho hρ_pos))
          _ = 2 * matEntryNorm (σ x) := by ring
      calc |compPhiPhi (σ x) x - compRhoRho (σ x) x| / cylRho x ^ 2
          ≤ (2 * matEntryNorm (σ x)) / R₀ ^ 2 :=
            div_le_div₀ (mul_nonneg zero_le_two (matEntryNorm_nonneg _)) hnum (sq_pos_of_pos hR₀)
              (sq_le_sq' (by linarith) hρ_ge)
        _ = 2 / R₀ ^ 2 * matEntryNorm (σ x) := by ring
    have h1a_scale : 2 * Real.pi * ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2) =
        ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
      have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hR₀ (hbore hx)
      field_simp [hpi.ne', hρ_pos.ne']
    have h1_neg : IntegrableOn
        (fun x => -((compPhiPhi (σ x) x - compRhoRho (σ x) x) / cylRho x ^ 2)) Ωs volume :=
      h1_rhs_int.neg
    rw [h1a_scale, ← integral_const_mul, ← integral_neg, ← integral_add h1_neg (h3_rhs_int.const_mul lam)]
    refine setIntegral_congr_fun h.hΩ_meas fun x hx => ?_
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hR₀ (hbore hx)
    rw [htr_cyl x hρ_pos]
    unfold stressI
    field_simp [hρ_pos.ne']
    ring
  -- Put all pieces together!
  have h1a_ext_scale : 2 * Real.pi * ∫ x in cylExt R₀,
      (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2) =
      ∫ x in cylExt R₀, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (μ₀ * cylRho x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x hx => ?_
    have hρ_pos : 0 < cylRho x := lt_trans hR₀ hx
    field_simp [hpi.ne', hμ.ne', hρ_pos.ne']
  have h1a_mul := congrArg (fun t => 2 * Real.pi * t) h1a
  have h3_mul := congrArg (fun t => lam * t) h3
  rw [h3_split] at h3_mul
  linarith [h1a_mul, h3_mul, h1a_ext_scale, hext_comb, hbore_comb, hσ_rhs_comb]

end MagnetStrength
