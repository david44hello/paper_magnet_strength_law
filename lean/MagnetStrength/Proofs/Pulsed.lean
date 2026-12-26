-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Cutoff
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Theorem 6: Exact Finite-Strain Dynamic and Pulsed-Magnet Inertial-Confinement Laws

Proves the core calculus and virial lemmas for Theorem 6(a) (exact finite-strain spherical
pulsed law, Eq. 3.22, via the coordinate-free centrifugal inequality `a · e_r ≤ r̈` and double
time integration `∫₀^τ (τ - t) r̈(t) dt = r(τ) - r(0)`) and Theorem 6(b) (small-strain
cylindrical Tresca pulsed law, Eq. 3.23, and exact static-to-inertial crossover time
`τ_inertia`). Zero external hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace MagnetStrength

/-- **Coordinate-free favorable centrifugal inequality (Theorem 6, Step 2):**
For any `C²` trajectory `γ : ℝ → E3` with `γ t ≠ 0`, setting `r(t) = ‖γ t‖`:
1. `r'(t) = ⟪γ'(t), e_r(γ t)⟫`,
2. `r''(t) = ⟪γ''(t), e_r(γ t)⟫ + (‖γ'(t)‖² - ⟪γ'(t), e_r(γ t)⟫²) / ‖γ t‖`,
3. Consequently `⟪γ''(t), e_r(γ t)⟫ ≤ r''(t)` with no spherical-coordinate polar singularities. -/
theorem centrifugal_inequality {γ v a : ℝ → E3} {t : ℝ}
    (hγ : γ t ≠ 0)
    (hv : HasDerivAt γ (v t) t)
    (ha : HasDerivAt v (a t) t)
    (hv_loc : ∀ᶠ s in nhds t, HasDerivAt γ (v s) s) :
    HasDerivAt (fun s => ‖γ s‖) (inner ℝ (v t) (eR (γ t))) t ∧
    HasDerivAt (fun s => inner ℝ (v s) (eR (γ s)))
      (inner ℝ (a t) (eR (γ t)) +
        (‖v t‖ ^ 2 - (inner ℝ (v t) (eR (γ t))) ^ 2) / ‖γ t‖) t ∧
    inner ℝ (a t) (eR (γ t)) ≤
      inner ℝ (a t) (eR (γ t)) +
        (‖v t‖ ^ 2 - (inner ℝ (v t) (eR (γ t))) ^ 2) / ‖γ t‖ := by
  have hr_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hγ
  have heR_norm : ‖eR (γ t)‖ = 1 := by
    unfold eR
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hr_pos.ne']
  -- Step 1: derivative of `‖γ s‖ = √(⟪γ s, γ s⟫)`
  have hsq : HasDerivAt (fun s => inner ℝ (γ s) (γ s)) (2 * inner ℝ (v t) (γ t)) t := by
    have h1 := hv.inner ℝ hv
    convert h1 using 1
    rw [real_inner_comm (γ t) (v t)]
    ring
  have hnorm_eq : (fun s => ‖γ s‖) = fun s => Real.sqrt (inner ℝ (γ s) (γ s)) := by
    ext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hr_deriv : HasDerivAt (fun s => ‖γ s‖) (inner ℝ (v t) (eR (γ t))) t := by
    rw [hnorm_eq]
    have hsqrt := hsq.sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
    convert hsqrt using 1
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hr_pos.le]
    unfold eR
    rw [inner_smul_right]
    field_simp [hr_pos.ne']
  -- Step 2: derivative of `eR (γ s) = (1 / ‖γ s‖) • γ s`
  have hinv_r : HasDerivAt (fun s => 1 / ‖γ s‖) (-inner ℝ (v t) (eR (γ t)) / ‖γ t‖ ^ 2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).div hr_deriv hr_pos.ne' using 1
    ring
  have heR_deriv : HasDerivAt (fun s => eR (γ s))
      ((-inner ℝ (v t) (eR (γ t)) / ‖γ t‖ ^ 2) • γ t + (1 / ‖γ t‖) • v t) t := by
    have hsm := hinv_r.smul hv
    have hfn : ((fun s => 1 / ‖γ s‖) • γ) = fun s => eR (γ s) := rfl
    rw [hfn] at hsm
    convert hsm using 1
    abel
  -- Step 3: derivative of `⟪v s, eR (γ s)⟫`
  have hdd : HasDerivAt (fun s => inner ℝ (v s) (eR (γ s)))
      (inner ℝ (a t) (eR (γ t)) +
        (‖v t‖ ^ 2 - (inner ℝ (v t) (eR (γ t))) ^ 2) / ‖γ t‖) t := by
    have hprod := ha.inner ℝ heR_deriv
    convert hprod using 1
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hvγ : inner ℝ (v t) (γ t) = ‖γ t‖ * inner ℝ (v t) (eR (γ t)) := by
      unfold eR
      rw [inner_smul_right]
      field_simp [hr_pos.ne']
    rw [hvγ]
    field_simp [hr_pos.ne']
    ring
  -- Step 4: favorable sign via Cauchy–Schwarz
  have hcs : (inner ℝ (v t) (eR (γ t))) ^ 2 ≤ ‖v t‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (v t) (eR (γ t))
    rw [heR_norm, mul_one] at h1
    nlinarith [sq_abs (inner ℝ (v t) (eR (γ t))), abs_nonneg (inner ℝ (v t) (eR (γ t))),
      norm_nonneg (v t)]
  have hnonneg : 0 ≤ (‖v t‖ ^ 2 - (inner ℝ (v t) (eR (γ t))) ^ 2) / ‖γ t‖ :=
    div_nonneg (by linarith) hr_pos.le
  exact ⟨hr_deriv, hdd, by linarith⟩

/-- **Double time integration identity (Theorem 6, Step 3):**
For any `C²` scalar function `r` on `[0, τ]` starting from rest (`r'(0) = 0`),
`∫₀^τ (τ - t) r''(t) dt = r(τ) - r(0)`. -/
theorem double_time_integral_eq {r r' r'' : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hr' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt r (r' t) t)
    (hr'' : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt r' (r'' t) t)
    (hcont : ContinuousOn r'' (Set.Icc 0 τ))
    (hrest : r' 0 = 0) :
    ∫ t in (0 : ℝ)..τ, (τ - t) * r'' t = r τ - r 0 := by
  let F : ℝ → ℝ := fun t => (τ - t) * r' t + r t
  have hF : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt F ((τ - t) * r'' t) t := by
    intro t ht
    have hsub : HasDerivAt (fun s : ℝ => τ - s) (-1) t := by
      convert (hasDerivAt_const t τ).sub (hasDerivAt_id' t) using 1
      ring
    have h1 := hsub.mul (hr'' t ht)
    have h2 := h1.add (hr' t ht)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t => (τ - t) * r'' t) volume 0 τ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hτ]
    exact (continuousOn_const.sub continuousOn_id).mul hcont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [hrest]
  ring

/-- Static-to-inertial crossover time `τ_inertia` of Theorem 6(b) equals the unique positive time
at which the inertial term `ρ_m ε_max (R_out² - R_in²) / τ²` matches the static Tresca ceiling
`σ_Y ln(R_out / R_in)`. -/
theorem tauInertia_crossover {ρ_m ε_max R_in R_out σY : ℝ}
    (hρm : 0 ≤ ρ_m) (hε : 0 ≤ ε_max) (hRin : 0 < R_in) (hRout : R_in < R_out) (hσY : 0 < σY) :
    let τ := tauInertia ρ_m ε_max R_in R_out σY
    (0 < ρ_m → 0 < ε_max →
      ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / τ ^ 2 = σY * Real.log (R_out / R_in)) := by
  dsimp only
  intro hρm_pos hε_pos
  have hratio : 1 < R_out / R_in := (one_lt_div hRin).mpr hRout
  have hlog : 0 < Real.log (R_out / R_in) := Real.log_pos hratio
  have hdiff : 0 < R_out ^ 2 - R_in ^ 2 := by nlinarith
  have hnum : 0 < ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) := mul_pos (mul_pos hρm_pos hε_pos) hdiff
  have hden : 0 < σY * Real.log (R_out / R_in) := mul_pos hσY hlog
  unfold tauInertia
  rw [Real.sq_sqrt (div_nonneg hnum.le hden.le)]
  field_simp [hnum.ne', hden.ne']

end MagnetStrength
