-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.SphericalMultipole
public import MagnetStrength.Proofs.HarmonicMeanValue

/-!
# Theorem 4(b): Unconditional Dipole Floor via Pohozaev + Green (Zero Spherical Harmonics)

Proves the dipole floor of Theorem 4(b) (Steps 6–7) unconditionally from physical Maxwell
hypotheses with ZERO spherical-harmonic expansion:
1. `pohozaev_exterior_identity`: for any `B ∈ L²(ℝ³)` that is current-free outside `B_R`
   (weak `∇ · T_M(B) = 0` on `{r > R}`), testing against the smooth inner/outer cutoff of
   `w(x) = (1/r³ - 1/R³) x` gives
   `∫_{r > R} (3 B_r² - ‖B‖²) / (μ₀ r³) dV = (1 / R³) ∫_{r > R} ‖B‖² / (2 μ₀) dV`.
2. `dipole_exterior_lower_bound`: for any `B ∈ L²(ℝ³)` with weak `∇ · B = 0` on `ℝ³` and
   `C²` harmonic components on `B_R`, testing `∇ · B = 0` against the continuous dipole
   potential `Ψ(x) = (1/2) ⟪B(0), x⟫` (`r ≤ R`), `(R³/(2 r³)) ⟪B(0), x⟫` (`r > R`) plus
   `meanValue_ball_of_harmonic` yields `∫_{r > R} ‖B‖² dV ≥ (2π/3) R³ ‖B(0)‖²`.
3. `thm_4b_dipole_floor`: combining (1), (2), and `meanValue_sq_of_harmonic_vec` gives
   `2π (‖B(0)‖² / (2 μ₀)) ≤ (1/R³) ∫_{B_R} ‖B‖²/(2 μ₀) + ∫_{r > R} (3 B_r² - ‖B‖²)/(μ₀ r³)`,
   discharging the `hfloor` hypothesis of Theorem 4(b) completely!
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## 1. Helper: Smooth Unit Radial Bump and Norm Derivative on `E3` -/

/-- Fixed smooth bump function on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
private def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma unitBump_one_of_abs_le {s : ℝ} (hs : |s| ≤ 1) : (unitBump : ℝ → ℝ) s = 1 :=
  unitBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, unitBump] using hs)

private lemma unitBump_zero_of_abs_ge {s : ℝ} (hs : 2 ≤ |s|) : (unitBump : ℝ → ℝ) s = 0 :=
  unitBump.zero_of_le_dist (by simpa [Real.dist_eq, unitBump] using hs)

private lemma unitBump_deriv_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s : ℝ, |deriv (unitBump : ℝ → ℝ) s| ≤ M₀ := by
  have hb1 : ContDiff ℝ 1 (unitBump : ℝ → ℝ) := unitBump.contDiff (n := 1)
  have hcont : Continuous (deriv (unitBump : ℝ → ℝ)) := hb1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (-2 : ℝ) 2
  · exact (by simpa [Real.norm_eq_abs] using hM s hs : |deriv (unitBump : ℝ → ℝ) s| ≤ M).trans (le_max_left _ _)
  · have hgt : 2 < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hloc : (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
      exact unitBump_zero_of_abs_ge ht.le
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

private lemma hasDerivAt_inv_cube {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => 1 / t ^ 3) (-3 / r ^ 4) r := by
  have h1 := (hasDerivAt_pow 3 r).inv (pow_pos hr 3).ne'
  have hfn : ((fun x : ℝ => x ^ 3)⁻¹) = fun t => 1 / t ^ 3 := by ext t; simp [one_div]
  rw [hfn] at h1
  convert h1 using 1; field_simp [hr.ne']; ring

private lemma norm_innerSL_le (x : E3) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun w => by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x w

private lemma hasFDerivAt_norm_E3 {x : E3} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E3 => inner ℝ y y) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hL : fderivInnerCLM ℝ (id x, id x) ∘SL
        (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3) =
        (2 : ℝ) • innerSL ℝ x := by
      ext w; simp; linarith [real_inner_comm x w]
    rw [hL] at h1; exact h1
  have hsqrt := hsq.sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
  have hfun : (fun y : E3 => Real.sqrt (inner ℝ y y)) = fun y : E3 => ‖y‖ := by
    ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  rw [hfun] at hsqrt
  have hL : (1 / (2 * Real.sqrt (inner ℝ x x))) • ((2 : ℝ) • innerSL ℝ x) = (1 / ‖x‖) • innerSL ℝ x := by
    ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hx.le]; simp; field_simp [hx.ne']
  rw [hL] at hsqrt; exact hsqrt

private lemma inner_grad3_eq_fderiv {φ : E3 → ℝ} {x : E3} (v : E3) :
    inner ℝ v (grad3 φ x) = fderiv ℝ φ x v := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  unfold grad3 partialDeriv
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private lemma norm_grad3_le {φ : E3 → ℝ} (x : E3) :
    ‖grad3 φ x‖ ≤ 2 * ‖fderiv ℝ φ x‖ := by
  have hcomp : ∀ k : Fin 3, |partialDeriv k φ x| ≤ ‖fderiv ℝ φ x‖ := fun k => by
    unfold partialDeriv
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ φ x) (EuclideanSpace.single k (1 : ℝ))
    rw [norm_e3_single, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have hsq : ‖grad3 φ x‖ ^ 2 ≤ (2 * ‖fderiv ℝ φ x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [grad3, WithLp.ofLp_toLp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 := sq_le_sq' (by linarith [abs_nonneg (partialDeriv 0 φ x), hcomp 0]) (hcomp 0)
    have h1 := sq_le_sq' (by linarith [abs_nonneg (partialDeriv 1 φ x), hcomp 1]) (hcomp 1)
    have h2 := sq_le_sq' (by linarith [abs_nonneg (partialDeriv 2 φ x), hcomp 2]) (hcomp 2)
    rw [sq_abs] at h0 h1 h2
    nlinarith [norm_nonneg (fderiv ℝ φ x)]
  exact le_of_sq_le_sq hsq (by positivity)

/-! ## 2. Exterior Pohozaev Identity (Current-Free Exterior `∇ · T_M = 0` on `{r > R}`) -/

/-- **Exterior Pohozaev Identity (Theorem 4(b), Step 6–7 without spherical harmonics):**
For any `B ∈ L²(ℝ³)` whose Maxwell stress tensor is weakly divergence-free on `{r > R}`
(no currents outside `B_R`),
`∫_{r > R} (3 B_r² - ‖B‖²) / (μ₀ r³) dV = (1 / R³) ∫_{r > R} ‖B‖² / (2 μ₀) dV`. -/
theorem pohozaev_exterior_identity {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R) {B : E3 → E3}
    (hB_L2 : MemLp B 2 volume)
    (hTM_ext : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : E3 | R < ‖x‖} →
      ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad φ x) = 0) :
    ∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3) =
      (1 / R ^ 3) * ∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2 / (2 * μ₀) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := unitBump_deriv_bound
  have hB_norm_int : Integrable (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) volume := by
    have hfun : (fun x => matEntryNorm (maxwellTensor μ₀ (B x))) = fun x =>
        (|maxwellTensor μ₀ (B x) 0 0| + |maxwellTensor μ₀ (B x) 0 1| + |maxwellTensor μ₀ (B x) 0 2|) +
        (|maxwellTensor μ₀ (B x) 1 0| + |maxwellTensor μ₀ (B x) 1 1| + |maxwellTensor μ₀ (B x) 1 2|) +
        (|maxwellTensor μ₀ (B x) 2 0| + |maxwellTensor μ₀ (B x) 2 1| + |maxwellTensor μ₀ (B x) 2 2|) := by
      ext x; simp [matEntryNorm, Fin.sum_univ_three]
    rw [hfun]
    have he := fun i j => (integrable_maxwellTensor_entry hμ hB_L2 i j).abs
    exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
      (((he 2 0).add (he 2 1)).add (he 2 2))
  -- Sequence of smooth test fields `φ n` compactly supported in `{r > R}` approximating `(1/r³ - 1/R³) x`
  let ε : ℕ → ℝ := fun n => R / (4 * ((n : ℝ) + 1))
  let M : ℕ → ℝ := fun n => 4 * R * ((n : ℝ) + 1)
  let η : ℕ → ℝ → ℝ := fun n r => if r ≤ R then 0 else 1 - unitBump ((r - R) / ε n)
  let χ : ℕ → ℝ → ℝ := fun n r => unitBump (r / M n)
  let g : ℕ → ℝ → ℝ := fun n r => η n r * χ n r * (1 / r ^ 3 - 1 / R ^ 3)
  let φ : ℕ → E3 → E3 := fun n x => g n ‖x‖ • x
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hM_pos : ∀ n, 0 < M n := fun n => by dsimp only [M]; positivity
  have hε_le : ∀ n, ε n ≤ R / 4 := fun n => by
    dsimp only [ε]
    have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left hR.le (by norm_num) h1
  have hη_zero : ∀ n r, r ≤ R + ε n → η n r = 0 := fun n r hr => by
    dsimp only [η]
    split_ifs with hle
    · rfl
    · have hlt : R < r := lt_of_not_ge hle
      have habs : |(r - R) / ε n| ≤ 1 := by
        rw [abs_of_pos (div_pos (by linarith) (hε_pos n)), div_le_one (hε_pos n)]; linarith
      rw [unitBump_one_of_abs_le habs, sub_self]
  have hη_one : ∀ n r, R + 2 * ε n ≤ r → η n r = 1 := fun n r hr => by
    dsimp only [η]
    have hgt : ¬ r ≤ R := not_le.mpr (by linarith [hε_pos n])
    simp only [hgt, ↓reduceIte]
    have habs : 2 ≤ |(r - R) / ε n| := by
      rw [abs_of_pos (div_pos (by linarith [hε_pos n]) (hε_pos n)), le_div_iff₀ (hε_pos n)]; linarith
    rw [unitBump_zero_of_abs_ge habs, sub_zero]
  have hη_bounds : ∀ n r, 0 ≤ η n r ∧ η n r ≤ 1 := fun n r => by
    dsimp only [η]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by linarith [unitBump.le_one (x := (r - R) / ε n)],
        by linarith [unitBump.nonneg (x := (r - R) / ε n)]⟩
  have hη_smooth : ∀ n, ContDiff ℝ ∞ (η n) := fun n => by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : r < R + ε n
    · have hloc : η n =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
        exact hη_zero n t ht.le
      exact contDiffAt_const.congr_of_eventuallyEq hloc
    · have hgt : R < r := by linarith [hε_pos n]
      have hloc : η n =ᶠ[𝓝 r] fun t => 1 - unitBump ((t - R) / ε n) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        dsimp only [η]; simp [not_le.mpr ht]
      have hcd : ContDiff ℝ ∞ (fun t => 1 - unitBump ((t - R) / ε n)) :=
        contDiff_const.sub ((unitBump.contDiff (n := ⊤)).comp
          ((contDiff_id.sub contDiff_const).div_const (ε n)))
      exact hcd.contDiffAt.congr_of_eventuallyEq hloc
  have hχ_smooth : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    (unitBump.contDiff (n := ⊤)).comp (contDiff_id.div_const (M n))
  have hχ_bounds : ∀ n r, 0 ≤ χ n r ∧ χ n r ≤ 1 := fun n r =>
    ⟨unitBump.nonneg, unitBump.le_one⟩
  have hφ_zero_in : ∀ n (x : E3), ‖x‖ ≤ R + ε n → φ n x = 0 := fun n x hx => by
    simp [φ, g, hη_zero n ‖x‖ hx]
  have hφ_zero_out : ∀ n (x : E3), 2 * M n ≤ ‖x‖ → φ n x = 0 := fun n x hx => by
    have hχ0 : χ n ‖x‖ = 0 := by
      dsimp only [χ]; apply unitBump_zero_of_abs_ge
      rw [abs_of_nonneg (div_nonneg (norm_nonneg x) (hM_pos n).le), le_div_iff₀ (hM_pos n)]; linarith
    simp [φ, g, hχ0]
  have hφ_smooth : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < R + ε n
    · have hloc : φ n =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        exact hφ_zero_in n y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hloc
    · have hx_pos : 0 < ‖x‖ := by linarith [hε_pos n, hR]
      have hnorm_cd : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x :=
        contDiffAt_id.norm ℝ (norm_pos_iff.mp hx_pos)
      have hpow_cd : ContDiffAt ℝ ∞ (fun r : ℝ => r ^ 3) ‖x‖ := (contDiff_id.pow 3).contDiffAt
      have hg_cd : ContDiffAt ℝ ∞ (g n) ‖x‖ :=
        (((hη_smooth n).contDiffAt.mul (hχ_smooth n).contDiffAt).mul
          ((contDiffAt_const.div hpow_cd (pow_pos hx_pos 3).ne').sub contDiffAt_const))
      exact (hg_cd.comp x hnorm_cd).smul contDiffAt_id
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := fun n => by
    refine (isCompact_closedBall (0 : E3) (2 * M n)).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    exact hx (hφ_zero_out n x (le_of_not_ge hgt))
  have hφ_in_ext : ∀ n, tsupport (φ n) ⊆ {x : E3 | R < ‖x‖} := fun n => by
    have hsub : tsupport (φ n) ⊆ {x : E3 | R + ε n ≤ ‖x‖} :=
      closure_minimal (fun x hx => by
        by_contra hlt; exact hx (hφ_zero_in n x (lt_of_not_ge hlt).le))
        (isClosed_le continuous_const continuous_norm)
    exact hsub.trans fun x hx => by
      have hx' : R + ε n ≤ ‖x‖ := hx
      change R < ‖x‖
      linarith [hε_pos n]
  -- Uniform derivative bound `‖fderiv ℝ (φ n) x‖ ≤ (4 + 30 * M₀) / R ^ 3`
  let C_unif : ℝ := (4 + 30 * M₀) / R ^ 3
  have hC_nn : 0 ≤ C_unif := by dsimp only [C_unif]; positivity
  have hD_unif : ∀ n (x : E3), ‖fderiv ℝ (φ n) x‖ ≤ C_unif := by
    intro n x
    by_cases hx : ‖x‖ < R + ε n
    · have hloc : φ n =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        exact hφ_zero_in n y hy.le
      rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hC_nn
    · have hx_ge : R + ε n ≤ ‖x‖ := le_of_not_gt hx
      have hx_gt : R < ‖x‖ := by linarith [hε_pos n]
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx_gt
      -- Compute `deriv (g n) ‖x‖`
      have hd_η : HasDerivAt (η n) (deriv (η n) ‖x‖) ‖x‖ :=
        ((hη_smooth n).differentiable (by simp) ‖x‖).hasDerivAt
      have hd_χ : HasDerivAt (χ n) (deriv (χ n) ‖x‖) ‖x‖ :=
        ((hχ_smooth n).differentiable (by simp) ‖x‖).hasDerivAt
      have hd_inv3 : HasDerivAt (fun r : ℝ => 1 / r ^ 3 - 1 / R ^ 3) (-3 / ‖x‖ ^ 4) ‖x‖ :=
        (hasDerivAt_inv_cube hx_pos).sub_const (1 / R ^ 3)
      have hd_g_mul := (hd_η.mul hd_χ).mul hd_inv3
      have hd_g_eq_fn : (η n * χ n * fun r => 1 / r ^ 3 - 1 / R ^ 3) = g n := rfl
      rw [hd_g_eq_fn] at hd_g_mul
      have hd_g : HasDerivAt (g n) (deriv (g n) ‖x‖) ‖x‖ := hd_g_mul.differentiableAt.hasDerivAt
      have hd_g_eq : deriv (g n) ‖x‖ =
          deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3) +
          η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3) +
          η n ‖x‖ * χ n ‖x‖ * (-3 / ‖x‖ ^ 4) := by
        rw [hd_g_mul.deriv]; dsimp only [Pi.mul_apply]; ring
      have hfd_φ : HasFDerivAt (φ n)
          (g n ‖x‖ • ContinuousLinearMap.id ℝ E3 +
            ((deriv (g n) ‖x‖ / ‖x‖) • innerSL ℝ x).smulRight x) x := by
        have hgn : HasFDerivAt (fun y : E3 => g n ‖y‖) ((deriv (g n) ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
          have h1 := hd_g.comp_hasFDerivAt x (hasFDerivAt_norm_E3 hx_pos)
          have hL : deriv (g n) ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x) = (deriv (g n) ‖x‖ / ‖x‖) • innerSL ℝ x := by
            ext w; simp; ring
          rw [hL] at h1; exact h1
        exact hgn.smul (hasFDerivAt_id x)
      rw [hfd_φ.fderiv]
      have hnorm_sum : ‖g n ‖x‖ • ContinuousLinearMap.id ℝ E3 +
          ((deriv (g n) ‖x‖ / ‖x‖) • innerSL ℝ x).smulRight x‖ ≤
          |g n ‖x‖| + ‖x‖ * |deriv (g n) ‖x‖| := by
        have h1 : ‖g n ‖x‖ • ContinuousLinearMap.id ℝ E3‖ ≤ |g n ‖x‖| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
        have h2 : ‖((deriv (g n) ‖x‖ / ‖x‖) • innerSL ℝ x).smulRight x‖ ≤ ‖x‖ * |deriv (g n) ‖x‖| := by
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
            abs_div, abs_of_pos hx_pos]
          calc (|deriv (g n) ‖x‖| / ‖x‖) * ‖innerSL ℝ x‖ * ‖x‖
              ≤ (|deriv (g n) ‖x‖| / ‖x‖) * ‖x‖ * ‖x‖ := by
                gcongr; exact norm_innerSL_le x
            _ = ‖x‖ * |deriv (g n) ‖x‖| := by field_simp [hx_pos.ne']
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      -- Bound `|g n ‖x‖| ≤ 1 / R³`
      have hdiff_le : |1 / ‖x‖ ^ 3 - 1 / R ^ 3| ≤ 1 / R ^ 3 := by
        have h1 : 1 / ‖x‖ ^ 3 ≤ 1 / R ^ 3 :=
          one_div_le_one_div_of_le (pow_pos hR 3) (pow_le_pow_left₀ hR.le hx_gt.le 3)
        rw [abs_of_nonpos (by linarith)]; linarith [show (0 : ℝ) < 1 / ‖x‖ ^ 3 by positivity]
      have hg_le : |g n ‖x‖| ≤ 1 / R ^ 3 := by
        dsimp only [g]; rw [abs_mul, abs_mul, abs_of_nonneg (hη_bounds n ‖x‖).1,
          abs_of_nonneg (hχ_bounds n ‖x‖).1]
        have hηχ : η n ‖x‖ * χ n ‖x‖ ≤ 1 := by
          have := mul_le_mul (hη_bounds n ‖x‖).2 (hχ_bounds n ‖x‖).2 (hχ_bounds n ‖x‖).1 zero_le_one
          linarith
        calc η n ‖x‖ * χ n ‖x‖ * |1 / ‖x‖ ^ 3 - 1 / R ^ 3|
            ≤ 1 * (1 / R ^ 3) := mul_le_mul hηχ hdiff_le (abs_nonneg _) zero_le_one
          _ = 1 / R ^ 3 := one_mul _
      -- Bound `‖x‖ * |deriv (g n) ‖x‖| ≤ (3 + 30 * M₀) / R³` term-by-term!
      have ht1 : ‖x‖ * |deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3)| ≤ 28 * M₀ / R ^ 3 := by
        by_cases hbig : R + 2 * ε n < ‖x‖
        · have hloc : η n =ᶠ[𝓝 ‖x‖] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hbig] with t ht
            exact hη_one n t ht.le
          rw [hloc.deriv_eq, deriv_const]; simp; positivity
        · have hx_le2 : ‖x‖ ≤ R + 2 * ε n := le_of_not_gt hbig
          have hx_le2R : ‖x‖ ≤ 2 * R := by linarith [hε_le n]
          have hdη_eq : deriv (η n) ‖x‖ = -(deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) / ε n) := by
            have hloc : η n =ᶠ[𝓝 ‖x‖] fun t => 1 - unitBump ((t - R) / ε n) := by
              filter_upwards [isOpen_Ioi.mem_nhds hx_gt] with t ht
              dsimp only [η]; simp [not_le.mpr ht]
            rw [hloc.deriv_eq]
            have h1 : HasDerivAt (fun t : ℝ => (t - R) / ε n) (1 / ε n) ‖x‖ := by
              convert ((hasDerivAt_id' ‖x‖).sub_const R).div_const (ε n) using 1
            have h2 := ((unitBump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp ‖x‖ h1
            have h3 := (hasDerivAt_const ‖x‖ (1 : ℝ)).sub h2
            change deriv ((fun _ : ℝ => (1 : ℝ)) - (unitBump : ℝ → ℝ) ∘ fun t => (t - R) / ε n) ‖x‖ = _
            rw [h3.deriv]; ring
          have hdη_bd : |deriv (η n) ‖x‖| ≤ M₀ / ε n := by
            rw [hdη_eq, abs_neg, abs_div, abs_of_pos (hε_pos n)]
            exact div_le_div_of_nonneg_right (hM₀ _) (hε_pos n).le
          have hdiff_small : |1 / ‖x‖ ^ 3 - 1 / R ^ 3| ≤ 14 * ε n / R ^ 4 := by
            have h1 : 1 / ‖x‖ ^ 3 ≤ 1 / R ^ 3 :=
              one_div_le_one_div_of_le (pow_pos hR 3) (pow_le_pow_left₀ hR.le hx_gt.le 3)
            rw [abs_of_nonpos (by linarith)]
            have heq : -(1 / ‖x‖ ^ 3 - 1 / R ^ 3) =
                (‖x‖ - R) * (‖x‖ ^ 2 + ‖x‖ * R + R ^ 2) / (‖x‖ ^ 3 * R ^ 3) := by
              field_simp [hx_pos.ne', hR.ne']; ring
            rw [heq]
            have hnum : (‖x‖ - R) * (‖x‖ ^ 2 + ‖x‖ * R + R ^ 2) ≤ (2 * ε n) * (7 * R ^ 2) :=
              mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
            have hden : R ^ 6 ≤ ‖x‖ ^ 3 * R ^ 3 := by
              have h3 : R ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ hR.le hx_gt.le 3
              nlinarith [pow_pos hR 3]
            calc (‖x‖ - R) * (‖x‖ ^ 2 + ‖x‖ * R + R ^ 2) / (‖x‖ ^ 3 * R ^ 3)
                ≤ (2 * ε n) * (7 * R ^ 2) / (‖x‖ ^ 3 * R ^ 3) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (2 * ε n) * (7 * R ^ 2) / R ^ 6 :=
                  div_le_div_of_nonneg_left (by positivity) (pow_pos hR 6) hden
              _ = 14 * ε n / R ^ 4 := by field_simp [hR.ne']; ring
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bounds n ‖x‖).1]
          calc ‖x‖ * (|deriv (η n) ‖x‖| * χ n ‖x‖ * |1 / ‖x‖ ^ 3 - 1 / R ^ 3|)
              ≤ (2 * R) * ((M₀ / ε n) * 1 * (14 * ε n / R ^ 4)) := by
                have hinner : |deriv (η n) ‖x‖| * χ n ‖x‖ * |1 / ‖x‖ ^ 3 - 1 / R ^ 3| ≤
                    (M₀ / ε n) * 1 * (14 * ε n / R ^ 4) :=
                  mul_le_mul (mul_le_mul hdη_bd (hχ_bounds n ‖x‖).2 (hχ_bounds n ‖x‖).1 (div_nonneg hM₀_nn (hε_pos n).le))
                    hdiff_small (abs_nonneg _) (mul_nonneg (div_nonneg hM₀_nn (hε_pos n).le) zero_le_one)
                exact mul_le_mul hx_le2R hinner
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (hχ_bounds n ‖x‖).1) (abs_nonneg _)) (by linarith)
            _ = 28 * M₀ / R ^ 3 := by field_simp [(hε_pos n).ne', hR.ne']; ring
      have ht2 : ‖x‖ * |η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3)| ≤ 2 * M₀ / R ^ 3 := by
        by_cases hbig : 2 * M n < ‖x‖
        · have hloc : χ n =ᶠ[𝓝 ‖x‖] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hbig] with t ht
            dsimp only [χ]; apply unitBump_zero_of_abs_ge
            have hM0 := hM_pos n
            have ht_pos : 0 < t := lt_trans (by linarith) ht
            rw [abs_of_pos (div_pos ht_pos hM0), le_div_iff₀ hM0]
            have ht_gt : 2 * M n < t := ht
            linarith
          rw [hloc.deriv_eq, deriv_const]; simp; positivity
        · have hx_le2M : ‖x‖ ≤ 2 * M n := le_of_not_gt hbig
          have hdχ_bd : |deriv (χ n) ‖x‖| ≤ M₀ / M n := by
            have h1 : HasDerivAt (fun t : ℝ => t / M n) (1 / M n) ‖x‖ := by
              simpa using (hasDerivAt_id' ‖x‖).div_const (M n)
            have h2 := ((unitBump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp ‖x‖ h1
            have h3 : deriv (χ n) ‖x‖ = deriv (unitBump : ℝ → ℝ) (‖x‖ / M n) * (1 / M n) := h2.deriv
            rw [h3, abs_mul, abs_of_pos (one_div_pos.mpr (hM_pos n)), mul_one_div]
            exact div_le_div_of_nonneg_right (hM₀ _) (hM_pos n).le
          rw [abs_mul, abs_mul, abs_of_nonneg (hη_bounds n ‖x‖).1]
          calc ‖x‖ * (η n ‖x‖ * |deriv (χ n) ‖x‖| * |1 / ‖x‖ ^ 3 - 1 / R ^ 3|)
              ≤ (2 * M n) * (1 * (M₀ / M n) * (1 / R ^ 3)) := by
                have hinner : η n ‖x‖ * |deriv (χ n) ‖x‖| * |1 / ‖x‖ ^ 3 - 1 / R ^ 3| ≤
                    1 * (M₀ / M n) * (1 / R ^ 3) :=
                  mul_le_mul (mul_le_mul (hη_bounds n ‖x‖).2 hdχ_bd (abs_nonneg _) zero_le_one)
                    hdiff_le (abs_nonneg _) (mul_nonneg zero_le_one (div_nonneg hM₀_nn (hM_pos n).le))
                exact mul_le_mul hx_le2M hinner
                  (mul_nonneg (mul_nonneg (hη_bounds n ‖x‖).1 (abs_nonneg _)) (abs_nonneg _))
                  (by linarith [hM_pos n])
            _ = 2 * M₀ / R ^ 3 := by field_simp [(hM_pos n).ne', hR.ne']
      have ht3 : ‖x‖ * |η n ‖x‖ * χ n ‖x‖ * (-3 / ‖x‖ ^ 4)| ≤ 3 / R ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hη_bounds n ‖x‖).1, abs_of_nonneg (hχ_bounds n ‖x‖).1,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (pow_pos hx_pos 4)]
        have h3_le : 3 / ‖x‖ ^ 3 ≤ 3 / R ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hR 3) (pow_le_pow_left₀ hR.le hx_gt.le 3)
        calc ‖x‖ * (η n ‖x‖ * χ n ‖x‖ * (3 / ‖x‖ ^ 4))
            ≤ ‖x‖ * (1 * 1 * (3 / ‖x‖ ^ 4)) := by
              have hprod : η n ‖x‖ * χ n ‖x‖ ≤ 1 * 1 :=
                mul_le_mul (hη_bounds n ‖x‖).2 (hχ_bounds n ‖x‖).2 (hχ_bounds n ‖x‖).1 zero_le_one
              gcongr
          _ = 3 / ‖x‖ ^ 3 := by field_simp [hx_pos.ne']
          _ ≤ 3 / R ^ 3 := h3_le
      have hdg_bound : ‖x‖ * |deriv (g n) ‖x‖| ≤ (3 + 30 * M₀) / R ^ 3 := by
        rw [hd_g_eq]
        have htri1 := abs_add_le
          (deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3) +
            η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3))
          (η n ‖x‖ * χ n ‖x‖ * (-3 / ‖x‖ ^ 4))
        have htri2 := abs_add_le
          (deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3))
          (η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3))
        have htri : |deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3) +
            η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3) +
            η n ‖x‖ * χ n ‖x‖ * (-3 / ‖x‖ ^ 4)| ≤
            |deriv (η n) ‖x‖ * χ n ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3)| +
            |η n ‖x‖ * deriv (χ n) ‖x‖ * (1 / ‖x‖ ^ 3 - 1 / R ^ 3)| +
            |η n ‖x‖ * χ n ‖x‖ * (-3 / ‖x‖ ^ 4)| := by linarith
        have hmul := mul_le_mul_of_nonneg_left htri hx_pos.le
        have hsum : 28 * M₀ / R ^ 3 + 2 * M₀ / R ^ 3 + 3 / R ^ 3 = (3 + 30 * M₀) / R ^ 3 := by ring
        linarith
      have htot : 1 / R ^ 3 + (3 + 30 * M₀) / R ^ 3 = C_unif := by dsimp only [C_unif]; ring
      linarith
  -- Dominated convergence on `F n x := -frobInner (maxwellTensor μ₀ (B x)) (symGrad (φ n) x)`
  let F : ℕ → E3 → ℝ := fun n x => -frobInner (maxwellTensor μ₀ (B x)) (symGrad (φ n) x)
  let G : E3 → ℝ := {x : E3 | R < ‖x‖}.indicator
    (fun x => (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3) - ‖B x‖ ^ 2 / (2 * μ₀ * R ^ 3))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n => by
    apply AEStronglyMeasurable.neg
    have hD_meas : AEStronglyMeasurable (fderiv ℝ (φ n)) volume :=
      ((hφ_smooth n).continuous_fderiv (by simp)).aestronglyMeasurable
    have hterm : ∀ i j : Fin 3,
        AEStronglyMeasurable (fun x => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
          (fderiv ℝ (φ n) x (EuclideanSpace.single j 1) i +
            fderiv ℝ (φ n) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_meas
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_meas
      exact (integrable_maxwellTensor_entry hμ hB_L2 i j).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (h2.add h3))
    have hfun : (fun x => frobInner (maxwellTensor μ₀ (B x)) (symGrad (φ n) x)) = fun x =>
        let f := fun i j => maxwellTensor μ₀ (B x) i j * ((1 / 2 : ℝ) *
          (fderiv ℝ (φ n) x (EuclideanSpace.single j 1) i +
            fderiv ℝ (φ n) x (EuclideanSpace.single i 1) j))
        (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
      ext x; simp [frobInner, symGrad, Matrix.of_apply, Fin.sum_univ_three]
    rw [hfun]
    exact (((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)).add
      (((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)) |>.add
      (((hterm 2 0).add (hterm 2 1)).add (hterm 2 2))
  have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ C_unif * matEntryNorm (maxwellTensor μ₀ (B x)) :=
    fun n => ae_of_all _ fun x => by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_neg]
      exact ((abs_frobInner_symGrad_le (maxwellTensor μ₀ (B x)) (fderiv ℝ (φ n) x)).trans
        (mul_le_mul_of_nonneg_left (hD_unif n x) (matEntryNorm_nonneg _))).trans_eq (mul_comm _ _)
  have hzeroR : volume {x : E3 | ‖x‖ = R} = 0 := by
    have hsp : {x : E3 | ‖x‖ = R} = Metric.sphere (0 : E3) R := by ext x; simp
    rw [hsp]; exact Measure.addHaar_sphere volume 0 R
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    have hne : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by rw [ae_iff]; simpa using hzeroR
    filter_upwards [hne] with x hneR
    rcases lt_or_gt_of_ne hneR with hlt | hgt
    · have hGx : G x = 0 := Set.indicator_of_notMem (not_lt.mpr hlt.le) _
      have hFx : ∀ n, F n x = 0 := fun n => by
        have hloc : φ n =ᶠ[𝓝 x] fun _ => (0 : E3) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖x‖ < R + ε n by linarith [hε_pos n])] with y hy
          exact hφ_zero_in n y hy.le
        have hsg : symGrad (φ n) x = 0 := by
          ext i j; simp [symGrad, hloc.fderiv_eq]
        simp [F, hsg, frobInner]
      simp [hFx, hGx]
    · have hGx : G x = (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3) -
          ‖B x‖ ^ 2 / (2 * μ₀ * R ^ 3) := Set.indicator_of_mem hgt _
      -- For large `n`, `R + 2 * ε n < ‖x‖ < M n`, so `φ n =ᶠ[𝓝 x] fun y => vSphDiv R y - (1 / R³) • y`
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R / (2 * (‖x‖ - R)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (‖x‖ / (4 * R))
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have hlow : R + 2 * ε n < ‖x‖ := by
        dsimp only [ε]
        have h1 : R / (2 * (‖x‖ - R)) < (n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (‖x‖ - R))).mp h1
        have h3 : 2 * (R / (4 * ((n : ℝ) + 1))) = R / (2 * ((n : ℝ) + 1)) := by
          field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        rw [h3]
        have h4 : R / (2 * ((n : ℝ) + 1)) < ‖x‖ - R := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      have hhigh : ‖x‖ < M n := by
        dsimp only [M]
        have h1 : ‖x‖ / (4 * R) < (n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mp h1
        linarith
      have hloc : φ n =ᶠ[𝓝 x] fun y => vSphDiv R y - (1 / R ^ 3) • y := by
        have hopen : IsOpen {y : E3 | R + 2 * ε n < ‖y‖ ∧ ‖y‖ < M n} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hlow, hhigh⟩] with y ⟨hy1, hy2⟩
        have hy_gt : R < ‖y‖ := by linarith [hε_pos n]
        have hη1 : η n ‖y‖ = 1 := hη_one n ‖y‖ hy1.le
        have hχ1 : χ n ‖y‖ = 1 := by
          dsimp only [χ]; apply unitBump_one_of_abs_le
          rw [abs_of_nonneg (div_nonneg (norm_nonneg y) (hM_pos n).le), div_le_one (hM_pos n)]; exact hy2.le
        simp only [φ, g, hη1, hχ1, one_mul, sub_smul, vSphDiv, not_le.mpr hy_gt, ↓reduceIte]
      have hsg : symGrad (φ n) x = symGrad (vSphDiv R) x - (1 / R ^ 3) • (1 : Mat3) := by
        have hfd1 : HasFDerivAt (vSphDiv R) (fderiv ℝ (vSphDiv R) x) x := by
          have hloc_v : vSphDiv R =ᶠ[𝓝 x] fun y => (1 / ‖y‖ ^ 3) • y := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
            simp [vSphDiv, not_le.mpr hy]
          have h1 := ((hasDerivAt_inv_cube (lt_trans hR hgt)).comp_hasFDerivAt x
            (hasFDerivAt_norm_E3 (lt_trans hR hgt))).smul (hasFDerivAt_id x)
          exact (h1.congr_of_eventuallyEq hloc_v).differentiableAt.hasFDerivAt
        have hfd2 : HasFDerivAt (fun y : E3 => (1 / R ^ 3) • y)
            ((1 / R ^ 3) • ContinuousLinearMap.id ℝ E3) x :=
          ((1 / R ^ 3) • ContinuousLinearMap.id ℝ E3).hasFDerivAt
        have hfd_eq : fderiv ℝ (φ n) x = fderiv ℝ (vSphDiv R) x - (1 / R ^ 3) • ContinuousLinearMap.id ℝ E3 := by
          rw [hloc.fderiv_eq]
          change fderiv ℝ (vSphDiv R - fun y => (1 / R ^ 3) • y) x = _
          rw [(hfd1.sub hfd2).fderiv]
        ext i j
        simp only [symGrad, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
          smul_eq_mul, hfd_eq]
        fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single] <;> ring
      dsimp only [F]
      have hsub_r : frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x - (1 / R ^ 3) • (1 : Mat3)) =
          frobInner (maxwellTensor μ₀ (B x)) (symGrad (vSphDiv R) x) -
            (1 / R ^ 3) * frobInner (maxwellTensor μ₀ (B x)) (1 : Mat3) := by
        unfold frobInner; simp [Fin.sum_univ_three]; ring
      rw [hsg, hsub_r, hGx]
      have h1 := neg_frobInner_maxwell_vSphDiv_ext hμ hR hgt (B x)
      have htrM : frobInner (maxwellTensor μ₀ (B x)) (1 : Mat3) = -‖B x‖ ^ 2 / (2 * μ₀) := by
        have hBsq : ‖B x‖ ^ 2 = B x 0 ^ 2 + B x 1 ^ 2 + B x 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        unfold frobInner maxwellTensor
        simp only [Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three]
        norm_num; rw [hBsq]; field_simp [hμ.ne']; ring
      rw [htrM]; ring_nf at h1 ⊢; linarith
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x => C_unif * matEntryNorm (maxwellTensor μ₀ (B x))) hF_meas
    (hB_norm_int.const_mul C_unif) hF_bound hF_lim
  have hF_zero : ∀ n, ∫ x, F n x = 0 := fun n => by
    dsimp only [F]; rw [integral_neg, hTM_ext (φ n) (hφ_smooth n) (hφ_supp n) (hφ_in_ext n), neg_zero]
  have hG_zero : ∫ x, G x = 0 := (by simpa [hF_zero] using htend : (0 : ℝ) = ∫ x, G x).symm
  have hext_meas : MeasurableSet {x : E3 | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [integral_indicator hext_meas] at hG_zero
  have hint_B2 : IntegrableOn (fun x => ‖B x‖ ^ 2 / (2 * μ₀ * R ^ 3)) {x : E3 | R < ‖x‖} volume :=
    ((integrable_norm_sq_of_memLp hB_L2).div_const (2 * μ₀ * R ^ 3)).integrableOn
  have hint_ext : IntegrableOn (fun x => (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3))
      {x : E3 | R < ‖x‖} volume := by
    have hmeas_G : AEStronglyMeasurable G volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim
    have hint_G : Integrable G volume := by
      refine (hB_norm_int.const_mul C_unif).mono' hmeas_G ?_
      filter_upwards [hF_lim, ae_all_iff.mpr hF_bound] with x hlim hbd
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) (Eventually.of_forall hbd)
    have hint_diff : IntegrableOn
        (fun x => (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3) - ‖B x‖ ^ 2 / (2 * μ₀ * R ^ 3))
        {x : E3 | R < ‖x‖} volume :=
      (integrable_indicator_iff hext_meas).mp hint_G
    have hadd := hint_diff.add hint_B2
    refine hadd.congr (ae_of_all _ fun x => ?_); dsimp only [Pi.add_apply]; ring
  rw [integral_sub hint_ext hint_B2] at hG_zero
  have hscale : ∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2 / (2 * μ₀ * R ^ 3) =
      (1 / R ^ 3) * ∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2 / (2 * μ₀) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hext_meas fun x _ => ?_; ring
  linarith

/-! ## 3. Exterior Dipole Lower Bound via Continuous Potential & `∇ · B = 0` -/

/-- Exact spherical average `∫_{S²} ⟪v, uS⟫² dσ = (4π / 3) ‖v‖²` for every `v : E3`,
proved purely from coordinate-flip and coordinate-swap symmetries of Lebesgue volume on `B₁`! -/
theorem integral_toSphere_inner_sq (v : E3) :
    ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ v uS.val) ^ 2 ∂(volume : Measure E3).toSphere =
      (4 / 3 : ℝ) * Real.pi * ‖v‖ ^ 2 := by
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have hball_meas : MeasurableSet (sphBall 1) := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hball_fin : volume (sphBall 1) < ⊤ := by
    rw [show sphBall 1 = Metric.ball (0 : E3) 1 by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  -- Compute `∫_{B₁} (inner ℝ v x)²` two ways: via `integral_eq_integral_toSphere` and via coordinates!
  have hint_sq : Integrable ((sphBall 1).indicator (fun x : E3 => (inner ℝ v x) ^ 2)) volume := by
    rw [integrable_indicator_iff hball_meas]
    refine (integrableOn_const (C := ‖v‖ ^ 2) (hs := hball_fin.ne)).mono'
      (((innerSL ℝ v).continuous.pow 2).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hball_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs : |inner ℝ v x| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
    have h1 : ‖v‖ * ‖x‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v, show ‖x‖ < 1 from hx]
    have h2 : |inner ℝ v x| ≤ ‖v‖ := hcs.trans h1
    nlinarith [sq_abs (inner ℝ v x), abs_nonneg (inner ℝ v x), norm_nonneg v]
  have hpolar : ∫ x in sphBall 1, (inner ℝ v x) ^ 2 =
      (1 / 5 : ℝ) * ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ v uS.val) ^ 2 ∂μS := by
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint_sq]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1,
          (sphBall 1).indicator (fun x => (inner ℝ v x) ^ 2) (r • uS.val) ∂μS =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun s => s ^ 4 * ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ v uS.val) ^ 2 ∂μS) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x => (inner ℝ v x) ^ 2) (r • uS.val) =
              r ^ 2 * (inner ℝ v uS.val) ^ 2 := fun uS => by
          rw [Set.indicator_of_mem (by change ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt),
            inner_smul_right]; ring
        simp_rw [hcongr, integral_const_mul]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun (hm : r ∈ Set.Ioo (0 : ℝ) 1) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x => (inner ℝ v x) ^ 2) (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  -- Coordinate integrals on `B₁`: off-diagonals vanish by reflection, diagonals are equal by swap
  have hcoord_int : ∀ i j : Fin 3, IntegrableOn (fun x : E3 => x i * x j) (sphBall 1) volume := fun i j => by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hball_meas] with x hx
    have hi : |x i| ≤ 1 := by
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith [show ‖x‖ < 1 from hx]
    have hj : |x j| ≤ 1 := by
      have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      linarith [show ‖x‖ < 1 from hx]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  have hoff : ∀ i j : Fin 3, i ≠ j → ∫ x in sphBall 1, x i * x j = 0 := by
    intro i j hij
    -- Reflection flipping coordinate `i` is a `LinearIsometryEquiv`!
    let R_i : E3 ≃ₗᵢ[ℝ] E3 :=
      { toFun := fun x => WithLp.toLp 2 (fun k : Fin 3 => if k = i then -x k else x k)
        invFun := fun x => WithLp.toLp 2 (fun k : Fin 3 => if k = i then -x k else x k)
        map_add' := fun x y => by ext k; dsimp only; by_cases hk : k = i <;> simp [hk] <;> ring
        map_smul' := fun c x => by ext k; dsimp only; by_cases hk : k = i <;> simp [hk]
        left_inv := fun x => by ext k; dsimp only; by_cases hk : k = i <;> simp [hk]
        right_inv := fun x => by ext k; dsimp only; by_cases hk : k = i <;> simp [hk]
        norm_map' := fun x => by
          have hsq : ‖(WithLp.toLp 2 (fun k : Fin 3 => if k = i then -x k else x k) : E3)‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only; by_cases hk : k = i <;> simp [hk]
          exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
            (le_of_sq_le_sq hsq.symm.le (norm_nonneg _)) }
    have hmp : MeasurePreserving R_i volume volume := R_i.measurePreserving
    have heq : ∫ x in sphBall 1, x i * x j = -∫ x in sphBall 1, x i * x j := by
      conv_lhs =>
        rw [← integral_indicator hball_meas,
          ← hmp.integral_comp R_i.toHomeomorph.toMeasurableEquiv.measurableEmbedding
            ((sphBall 1).indicator fun x : E3 => x i * x j)]
      rw [← integral_indicator hball_meas, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hmem : R_i x ∈ sphBall 1 ↔ x ∈ sphBall 1 := by
        change ‖R_i x‖ < 1 ↔ ‖x‖ < 1; rw [R_i.norm_map]
      by_cases hx : x ∈ sphBall 1
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
        simp [R_i, hij.symm]
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, neg_zero]
    linarith
  have hdiag_eq : ∀ i j : Fin 3, ∫ x in sphBall 1, x i ^ 2 = ∫ x in sphBall 1, x j ^ 2 := by
    intro i j
    let S_ij : E3 ≃ₗᵢ[ℝ] E3 :=
      { toFun := fun x => WithLp.toLp 2 (fun k : Fin 3 => x (Equiv.swap i j k))
        invFun := fun x => WithLp.toLp 2 (fun k : Fin 3 => x (Equiv.swap i j k))
        map_add' := fun x y => by ext k; simp
        map_smul' := fun c x => by ext k; simp
        left_inv := fun x => by ext k; simp
        right_inv := fun x => by ext k; simp
        norm_map' := fun x => by
          have hsq : ‖(WithLp.toLp 2 (fun k : Fin 3 => x (Equiv.swap i j k)) : E3)‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Equiv.sum_comp (Equiv.swap i j) fun k => ‖x k‖ ^ 2
          exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
            (le_of_sq_le_sq hsq.symm.le (norm_nonneg _)) }
    have hmp : MeasurePreserving S_ij volume volume := S_ij.measurePreserving
    conv_lhs =>
      rw [← integral_indicator hball_meas,
        ← hmp.integral_comp S_ij.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          ((sphBall 1).indicator fun x : E3 => x i ^ 2)]
    rw [← integral_indicator hball_meas]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hmem : S_ij x ∈ sphBall 1 ↔ x ∈ sphBall 1 := by
      change ‖S_ij x‖ < 1 ↔ ‖x‖ < 1; rw [S_ij.norm_map]
    by_cases hx : x ∈ sphBall 1
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      simp [S_ij]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  have hsum_diag : (∫ x in sphBall 1, x 0 ^ 2) + (∫ x in sphBall 1, x 1 ^ 2) +
      (∫ x in sphBall 1, x 2 ^ 2) = (4 / 5 : ℝ) * Real.pi := by
    have hfn : (fun x : E3 => ‖x‖ ^ 2) = fun x => (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : IntegrableOn (fun x : E3 => x 0 ^ 2) (sphBall 1) volume := by
      simpa [sq] using hcoord_int 0 0
    have h1 : IntegrableOn (fun x : E3 => x 1 ^ 2) (sphBall 1) volume := by
      simpa [sq] using hcoord_int 1 1
    have h2 : IntegrableOn (fun x : E3 => x 2 ^ 2) (sphBall 1) volume := by
      simpa [sq] using hcoord_int 2 2
    have h01 : IntegrableOn (fun x : E3 => x 0 ^ 2 + x 1 ^ 2) (sphBall 1) volume := h0.add h1
    have hsum_eq : ∫ x in sphBall 1, ‖x‖ ^ 2 =
        (∫ x in sphBall 1, x 0 ^ 2) + (∫ x in sphBall 1, x 1 ^ 2) + (∫ x in sphBall 1, x 2 ^ 2) := by
      rw [hfn, integral_add h01 h2, integral_add h0 h1]
    rw [← hsum_eq]
    have hint_n : Integrable ((sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 2)) volume := by
      rw [integrable_indicator_iff hball_meas]
      exact (h01.add h2).congr (ae_of_all _ fun x => (congrFun hfn x).symm)
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint_n]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 2) (r • uS.val) ∂μS =
          (Set.Ioo (0 : ℝ) 1).indicator (fun s => s ^ 4 * (4 * Real.pi)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 2) (r • uS.val) = r ^ 2 := fun uS => by
          rw [Set.indicator_of_mem (by change ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt), hnorm uS]
        simp_rw [hcongr, integral_const, smul_eq_mul]
        rw [show μS.real Set.univ = 4 * Real.pi from toSphere_real_univ_E3]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun (hm : r ∈ Set.Ioo (0 : ℝ) 1) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 2) (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num; ring
  have hdiag_val : ∀ i : Fin 3, ∫ x in sphBall 1, x i ^ 2 = (4 / 15 : ℝ) * Real.pi := fun i => by
    have h01 := hdiag_eq 0 1
    have h02 := hdiag_eq 0 2
    have hi0 := hdiag_eq i 0
    linarith
  -- Expand `(inner ℝ v x)² = ∑ v_i v_j x_i x_j`
  have hexpand : ∫ x in sphBall 1, (inner ℝ v x) ^ 2 = (4 / 15 : ℝ) * Real.pi * ‖v‖ ^ 2 := by
    have hfn : (fun x : E3 => (inner ℝ v x) ^ 2) = fun x =>
        (v 0 ^ 2 * x 0 ^ 2 + v 1 ^ 2 * x 1 ^ 2 + v 2 ^ 2 * x 2 ^ 2) +
        ((2 * v 0 * v 1) * (x 0 * x 1) + (2 * v 0 * v 2) * (x 0 * x 2) + (2 * v 1 * v 2) * (x 1 * x 2)) := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      ring
    have hd0 : IntegrableOn (fun x : E3 => v 0 ^ 2 * x 0 ^ 2) (sphBall 1) volume :=
      ((hcoord_int 0 0).const_mul (v 0 ^ 2)).congr (ae_of_all _ fun x => by ring)
    have hd1 : IntegrableOn (fun x : E3 => v 1 ^ 2 * x 1 ^ 2) (sphBall 1) volume :=
      ((hcoord_int 1 1).const_mul (v 1 ^ 2)).congr (ae_of_all _ fun x => by ring)
    have hd2 : IntegrableOn (fun x : E3 => v 2 ^ 2 * x 2 ^ 2) (sphBall 1) volume :=
      ((hcoord_int 2 2).const_mul (v 2 ^ 2)).congr (ae_of_all _ fun x => by ring)
    have ho01 : IntegrableOn (fun x : E3 => (2 * v 0 * v 1) * (x 0 * x 1)) (sphBall 1) volume :=
      (hcoord_int 0 1).const_mul _
    have ho02 : IntegrableOn (fun x : E3 => (2 * v 0 * v 2) * (x 0 * x 2)) (sphBall 1) volume :=
      (hcoord_int 0 2).const_mul _
    have ho12 : IntegrableOn (fun x : E3 => (2 * v 1 * v 2) * (x 1 * x 2)) (sphBall 1) volume :=
      (hcoord_int 1 2).const_mul _
    have hd01 : IntegrableOn (fun x : E3 => v 0 ^ 2 * x 0 ^ 2 + v 1 ^ 2 * x 1 ^ 2) (sphBall 1) volume := hd0.add hd1
    have hd012 : IntegrableOn (fun x : E3 => v 0 ^ 2 * x 0 ^ 2 + v 1 ^ 2 * x 1 ^ 2 + v 2 ^ 2 * x 2 ^ 2)
        (sphBall 1) volume := hd01.add hd2
    have ho012a : IntegrableOn (fun x : E3 => (2 * v 0 * v 1) * (x 0 * x 1) + (2 * v 0 * v 2) * (x 0 * x 2))
        (sphBall 1) volume := ho01.add ho02
    have ho012 : IntegrableOn (fun x : E3 => (2 * v 0 * v 1) * (x 0 * x 1) + (2 * v 0 * v 2) * (x 0 * x 2) +
        (2 * v 1 * v 2) * (x 1 * x 2)) (sphBall 1) volume := ho012a.add ho12
    rw [hfn, integral_add hd012 ho012, integral_add hd01 hd2, integral_add hd0 hd1,
      integral_add ho012a ho12, integral_add ho01 ho02,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hdiag_val 0, hdiag_val 1, hdiag_val 2,
      hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 2 (by decide)]
    have hvsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hvsq]; ring
  linarith

/-- `1 / ‖x‖^6` is integrable on the exterior `{x : E3 | R < ‖x‖}` for every `R > 0`. -/
private lemma integrable_ext_inv_pow6 {R : ℝ} (hR : 0 < R) :
    Integrable ({x : E3 | R < ‖x‖}.indicator fun x : E3 => 1 / ‖x‖ ^ 6) volume := by
  have hext_meas : MeasurableSet {x : E3 | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas : AEStronglyMeasurable ({x : E3 | R < ‖x‖}.indicator fun x : E3 => 1 / ‖x‖ ^ 6) volume :=
    ((measurable_const.div (continuous_norm.measurable.pow_const 6)).indicator hext_meas).aestronglyMeasurable
  have hlint : ∫⁻ x : E3, ‖({x : E3 | R < ‖x‖}.indicator fun y : E3 => 1 / ‖y‖ ^ 6) x‖ₑ < ⊤ := by
    have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    have heq_f : ∀ x : E3, ‖({x : E3 | R < ‖x‖}.indicator fun y : E3 => 1 / ‖y‖ ^ 6) x‖ₑ =
        ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖) := fun x => by
      by_cases hx : R < ‖x‖
      · rw [Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hx,
          Set.indicator_of_mem (s := Set.Ioi R) hx,
          Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 1 / ‖x‖ ^ 6)]
      · rw [Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hx,
          Set.indicator_of_notMem (s := Set.Ioi R) hx]; simp
    simp_rw [heq_f]
    have hcompl_eq : ∫⁻ x : E3, ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖) =
        ∫⁻ x : ({(0 : E3)}ᶜ : Set E3), ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) ‖x.val‖)
          ∂((volume : Measure E3).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E3)).compl
          (fun x : E3 => ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖)),
        restrict_compl_singleton]
    rw [hcompl_eq]
    have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
    have hcomp := hmp.lintegral_comp_emb hemb (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) p.2.val))
    have hcongr : ∀ x : ({(0 : E3)}ᶜ : Set E3),
        ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) ‖x.val‖) =
          ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) (homeomorphUnitSphereProd E3 x).2.val) :=
      fun x => by simp [homeomorphUnitSphereProd]
    simp_rw [hcongr]
    have hmeas_prod : Measurable (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal ((Set.Ioi R).indicator (fun r : ℝ => 1 / r ^ 6) p.2.val)) :=
      (((measurable_const.div (measurable_id.pow_const 6)).indicator measurableSet_Ioi).comp
        (measurable_subtypeVal.comp measurable_snd)).ennreal_ofReal
    rw [hcomp, lintegral_prod _ hmeas_prod.aemeasurable]
    simp only [Measure.volumeIoiPow, hdim, Nat.reduceSub]
    have hS_fin : (volume : Measure E3).toSphere Set.univ < ⊤ := by
      rw [Measure.toSphere_apply_univ, hdim]; exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
    have hrad_int : IntegrableOn (fun r : ℝ => r ^ (-4 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR
    have hrad_lt : ∫⁻ r : Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => 1 / s ^ 6) r.val)
          ∂(volume.comap Subtype.val).withDensity (fun r => ENNReal.ofReal (r.val ^ 2)) < ⊤ := by
      have hm1 : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) :=
        (measurable_subtypeVal.pow_const 2).ennreal_ofReal
      have hm2 : Measurable (fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => 1 / s ^ 6) r.val)) :=
        (((measurable_const.div (measurable_id.pow_const 6)).indicator measurableSet_Ioi).comp
          measurable_subtypeVal).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hm1.aemeasurable hm2.aemeasurable]
      have hmul_eq : ∀ r : Set.Ioi (0 : ℝ),
          ((fun s : Set.Ioi (0 : ℝ) => ENNReal.ofReal (s.val ^ 2)) *
            fun s : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((Set.Ioi R).indicator (fun t : ℝ => 1 / t ^ 6) s.val)) r =
            ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) r.val) := fun r => by
        dsimp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        by_cases hr : R < r.val
        · rw [Set.indicator_of_mem (s := Set.Ioi R) hr, Set.indicator_of_mem (s := Set.Ioi R) hr]
          have hr_pos : 0 < r.val := lt_trans hR hr
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
          field_simp [hr_pos.ne']
        · rw [Set.indicator_of_notMem (s := Set.Ioi R) hr, Set.indicator_of_notMem (s := Set.Ioi R) hr, mul_zero]
      rw [lintegral_congr hmul_eq,
        lintegral_subtype_comap measurableSet_Ioi
          (fun x : ℝ => ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x))]
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hrad_int).2
      have h2 : ∫⁻ x : ℝ in Set.Ioi 0, ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x) ≤
          ∫⁻ x : ℝ, ‖(Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x‖ₑ := by
        calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x) :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x : ℝ, ‖(Set.Ioi R).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x‖ₑ := by
              refine lintegral_congr fun x => ?_
              by_cases hx : R < x
              · rw [Set.indicator_of_mem (s := Set.Ioi R) hx,
                  Real.eNorm_eq_ofReal (Real.rpow_nonneg (lt_trans hR hx).le _)]
              · rw [Set.indicator_of_notMem (s := Set.Ioi R) hx]; simp
      exact lt_of_le_of_lt h2 h1
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hrad_lt hS_fin
  exact ⟨hmeas, hlint⟩

/-- Exterior dipole cross-term identity from weak `∇ · B = 0` on `ℝ³`:
`∫_{r > R} ⟪B, D_ext⟫ dV = (1 / 2) ∫_{B_R} ⟪B, B(0)⟫ dV`. -/
private lemma dipole_cross_identity {R : ℝ} (hR : 0 < R) {B : E3 → E3}
    (hB_L2 : MemLp B 2 volume)
    (hdivB_weak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (B x) (grad3 φ x) = 0) :
    let B₀ : E3 := B 0
    let D : E3 → E3 := fun x => (R ^ 3 / (2 * ‖x‖ ^ 3)) • ((3 * inner ℝ B₀ x / ‖x‖ ^ 2) • x - B₀)
    IntegrableOn (fun x => inner ℝ (B x) (D x)) {x : E3 | R < ‖x‖} volume ∧
    ∫ x in {x : E3 | R < ‖x‖}, inner ℝ (B x) (D x) =
      (1 / 2 : ℝ) * ∫ x in sphBall R, inner ℝ (B x) B₀ := by
  dsimp only
  let B₀ : E3 := B 0
  let D : E3 → E3 := fun x => (R ^ 3 / (2 * ‖x‖ ^ 3)) • ((3 * inner ℝ B₀ x / ‖x‖ ^ 2) • x - B₀)
  have hext_meas : MeasurableSet {x : E3 | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hball_meas : MeasurableSet (sphBall R) := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hzeroR : volume {x : E3 | ‖x‖ = R} = 0 := by
    have hsp : {x : E3 | ‖x‖ = R} = Metric.sphere (0 : E3) R := by ext x; simp
    rw [hsp]; exact Measure.addHaar_sphere volume 0 R
  have hinv6_int : Integrable ({x : E3 | R < ‖x‖}.indicator fun x : E3 => 1 / ‖x‖ ^ 6) volume :=
    integrable_ext_inv_pow6 hR
  have hD_sq_int : Integrable ({x : E3 | R < ‖x‖}.indicator fun x => ‖D x‖ ^ 2) volume := by
    have hD_meas : Measurable D := by
      dsimp only [D]
      have h1 : Measurable (fun x : E3 => R ^ 3 / (2 * ‖x‖ ^ 3)) :=
        measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 3))
      have h2 : Measurable (fun x : E3 => 3 * inner ℝ B₀ x / ‖x‖ ^ 2) :=
        (measurable_const.mul (innerSL ℝ B₀).continuous.measurable).div
          (continuous_norm.measurable.pow_const 2)
      exact h1.smul ((h2.smul measurable_id).sub measurable_const)
    refine (hinv6_int.const_mul (R ^ 6 * ‖B₀‖ ^ 2)).mono'
      ((hD_meas.norm.pow_const 2).indicator hext_meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : R < ‖x‖
    · rw [Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hx, Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hx,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx
      have hD_norm : ‖D x‖ ^ 2 = (R ^ 6 / (4 * ‖x‖ ^ 6)) * (3 * (inner ℝ B₀ (eR x)) ^ 2 + ‖B₀‖ ^ 2) := by
        dsimp only [D]
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), norm_sub_sq_real,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real]
        have hinner : inner ℝ B₀ (eR x) = inner ℝ B₀ x / ‖x‖ := by unfold eR; rw [inner_smul_right]; ring
        rw [hinner, real_inner_comm x B₀]; field_simp [hx_pos.ne']; ring
      rw [hD_norm]
      have hcs : (inner ℝ B₀ (eR x)) ^ 2 ≤ ‖B₀‖ ^ 2 := by
        have h1 : |inner ℝ B₀ (eR x)| ≤ ‖B₀‖ := by
          simpa [norm_eR hx_pos, mul_one] using abs_real_inner_le_norm B₀ (eR x)
        nlinarith [sq_abs (inner ℝ B₀ (eR x)), abs_nonneg (inner ℝ B₀ (eR x)), norm_nonneg B₀]
      calc (R ^ 6 / (4 * ‖x‖ ^ 6)) * (3 * (inner ℝ B₀ (eR x)) ^ 2 + ‖B₀‖ ^ 2)
          ≤ (R ^ 6 / (4 * ‖x‖ ^ 6)) * (4 * ‖B₀‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = R ^ 6 * ‖B₀‖ ^ 2 * (1 / ‖x‖ ^ 6) := by ring
    · rw [Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hx,
        Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hx]; simp
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := unitBump_deriv_bound
  let ε : ℕ → ℝ := fun n => R / (4 * ((n : ℝ) + 1))
  let M : ℕ → ℝ := fun n => 4 * R * ((n : ℝ) + 1)
  let f : ℕ → ℝ → ℝ := fun n r =>
    if r ≤ R then (1 / 2 : ℝ)
    else (1 / 2 : ℝ) * unitBump ((r - R) / ε n) + (R ^ 3 / (2 * r ^ 3)) * (1 - unitBump ((r - R) / ε n))
  let χ : ℕ → ℝ → ℝ := fun n r => unitBump (r / M n)
  let φ : ℕ → E3 → ℝ := fun n x => χ n ‖x‖ * f n ‖x‖ * inner ℝ B₀ x
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hM_pos : ∀ n, 0 < M n := fun n => by dsimp only [M]; positivity
  have hε_le : ∀ n, ε n ≤ R / 4 := fun n => by
    dsimp only [ε]
    have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left hR.le (by norm_num) h1
  have hf_in : ∀ n r, r ≤ R + ε n → f n r = 1 / 2 := fun n r hr => by
    dsimp only [f]
    split_ifs with hle
    · rfl
    · have habs : |(r - R) / ε n| ≤ 1 := by
        rw [abs_of_pos (div_pos (by linarith) (hε_pos n)), div_le_one (hε_pos n)]; linarith
      rw [unitBump_one_of_abs_le habs]; ring
  have hf_out : ∀ n r, R + 2 * ε n ≤ r → f n r = R ^ 3 / (2 * r ^ 3) := fun n r hr => by
    dsimp only [f]
    have hgt : ¬ r ≤ R := not_le.mpr (by linarith [hε_pos n])
    simp only [hgt, ↓reduceIte]
    have habs : 2 ≤ |(r - R) / ε n| := by
      rw [abs_of_pos (div_pos (by linarith [hε_pos n]) (hε_pos n)), le_div_iff₀ (hε_pos n)]; linarith
    rw [unitBump_zero_of_abs_ge habs]; ring
  have hχ_one_in : ∀ n r, |r| ≤ M n → χ n r = 1 := fun n r hr => by
    dsimp only [χ]; apply unitBump_one_of_abs_le
    rw [abs_div, abs_of_pos (hM_pos n), div_le_one (hM_pos n)]; exact hr
  have hχ_zero_out : ∀ n r, 2 * M n ≤ |r| → χ n r = 0 := fun n r hr => by
    dsimp only [χ]; apply unitBump_zero_of_abs_ge
    rw [abs_div, abs_of_pos (hM_pos n), le_div_iff₀ (hM_pos n)]; exact hr
  have hφ_smooth : ∀ n, ContDiff ℝ ∞ (φ n) := fun n => by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < R + ε n
    · have hloc : φ n =ᶠ[𝓝 x] fun y => (1 / 2 : ℝ) * inner ℝ B₀ y := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have hM_big : |‖y‖| ≤ M n := by
          rw [abs_of_nonneg (norm_nonneg y)]
          have hM4 : 4 * R ≤ M n := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [hε_le n]
        simp [φ, hf_in n ‖y‖ hy.le, hχ_one_in n ‖y‖ hM_big]
      exact (contDiff_const.mul (innerSL ℝ B₀).contDiff).contDiffAt.congr_of_eventuallyEq hloc
    · have hx_pos : 0 < ‖x‖ := by linarith [hε_pos n, hR]
      have hx_gt : R < ‖x‖ := by linarith [hε_pos n]
      have hnorm_cd : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x :=
        contDiffAt_id.norm ℝ (norm_pos_iff.mp hx_pos)
      have hf_cd : ContDiffAt ℝ ∞ (f n) ‖x‖ := by
        have hloc : f n =ᶠ[𝓝 ‖x‖] fun r =>
            (1 / 2 : ℝ) * unitBump ((r - R) / ε n) + (R ^ 3 / (2 * r ^ 3)) * (1 - unitBump ((r - R) / ε n)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx_gt] with r hr
          dsimp only [f]; simp [not_le.mpr hr]
        have hbu : ContDiffAt ℝ ∞ (fun r : ℝ => (unitBump : ℝ → ℝ) ((r - R) / ε n)) ‖x‖ :=
          ((unitBump.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const (ε n))).contDiffAt
        have hinv : ContDiffAt ℝ ∞ (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) ‖x‖ :=
          contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by positivity)
        exact ((contDiffAt_const.mul hbu).add (hinv.mul (contDiffAt_const.sub hbu))).congr_of_eventuallyEq hloc
      have hχ_cd : ContDiffAt ℝ ∞ (χ n) ‖x‖ :=
        ((unitBump.contDiff (n := ⊤)).comp (contDiff_id.div_const (M n))).contDiffAt
      exact (((hχ_cd.comp x hnorm_cd).mul (hf_cd.comp x hnorm_cd)).mul (innerSL ℝ B₀).contDiff.contDiffAt)
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := fun n => by
    refine (isCompact_closedBall (0 : E3) (2 * M n)).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    have hχ0 := hχ_zero_out n ‖x‖ (by rw [abs_of_nonneg (norm_nonneg x)]; linarith)
    exact hx (by simp [φ, hχ0])
  -- Uniform `L²` dominator for `‖grad3 (φ n) x‖`: constant on `B_{2R}`, `C / ‖x‖³` on `{r > 2R}`!
  let C_in : ℝ := (1 + 2 * (3 + 14 * M₀)) * ‖B₀‖
  let C_out : ℝ := 2 * (4 + M₀) * R ^ 3 * ‖B₀‖
  have hCin_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
  have hCout_nn : 0 ≤ C_out := by dsimp only [C_out]; positivity
  let domG : E3 → ℝ := fun x => if ‖x‖ ≤ 2 * R then C_in else C_out / ‖x‖ ^ 3
  have hgrad_dom : ∀ n (x : E3), ‖grad3 (φ n) x‖ ≤ domG x := by
    intro n x
    by_cases hx1 : ‖x‖ < R + ε n
    · have hloc : φ n =ᶠ[𝓝 x] fun y => (1 / 2 : ℝ) * inner ℝ B₀ y := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx1] with y hy
        have hM_big : |‖y‖| ≤ M n := by
          rw [abs_of_nonneg (norm_nonneg y)]
          have hM4 : 4 * R ≤ M n := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [hε_le n]
        simp [φ, hf_in n ‖y‖ hy.le, hχ_one_in n ‖y‖ hM_big]
      have hfd : fderiv ℝ (φ n) x = (1 / 2 : ℝ) • innerSL ℝ B₀ := by
        rw [hloc.fderiv_eq]; exact ((1 / 2 : ℝ) • innerSL ℝ B₀).fderiv
      have h1 := norm_grad3_le (φ := φ n) x
      rw [hfd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      have h1' : ‖grad3 (φ n) x‖ ≤ ‖B₀‖ := by linarith [norm_innerSL_le B₀]
      have hx2R : ‖x‖ ≤ 2 * R := by linarith [hε_le n]
      dsimp only [domG]; simp only [hx2R, ↓reduceIte]; dsimp only [C_in]
      nlinarith [norm_nonneg B₀]
    · have hx_ge : R + ε n ≤ ‖x‖ := le_of_not_gt hx1
      have hx_gt : R < ‖x‖ := by linarith [hε_pos n]
      have hx_pos : 0 < ‖x‖ := lt_trans hR hx_gt
      let h_rad : ℝ → ℝ := fun r => χ n r * f n r
      have hh_diff : DifferentiableAt ℝ h_rad ‖x‖ := by
        have hχ_d : DifferentiableAt ℝ (χ n) ‖x‖ :=
          ((unitBump.contDiff (n := ⊤)).comp (contDiff_id.div_const (M n))).differentiable (by simp) ‖x‖
        have hf_d : DifferentiableAt ℝ (f n) ‖x‖ := by
          have hloc : f n =ᶠ[𝓝 ‖x‖] fun r =>
              (1 / 2 : ℝ) * unitBump ((r - R) / ε n) + (R ^ 3 / (2 * r ^ 3)) * (1 - unitBump ((r - R) / ε n)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx_gt] with r hr
            dsimp only [f]; simp [not_le.mpr hr]
          have hbu : DifferentiableAt ℝ (fun r : ℝ => (unitBump : ℝ → ℝ) ((r - R) / ε n)) ‖x‖ :=
            ((unitBump.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const (ε n))).differentiable (by simp) ‖x‖
          have hinv : DifferentiableAt ℝ (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) ‖x‖ :=
            (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by positivity) :
              ContDiffAt ℝ 1 (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) ‖x‖).differentiableAt (by simp)
          exact ((hbu.const_mul _).add (hinv.mul (hbu.const_sub 1))).congr_of_eventuallyEq hloc
        exact hχ_d.mul hf_d
      have hfd_φ : HasFDerivAt (φ n)
          (h_rad ‖x‖ • innerSL ℝ B₀ + (inner ℝ B₀ x * deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
        have h1 : HasFDerivAt (fun y : E3 => h_rad ‖y‖)
            ((deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
          have ha := hh_diff.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_E3 hx_pos)
          have hL : deriv h_rad ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x) = (deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x := by
            ext w; simp; ring
          rw [hL] at ha; exact ha
        have h2 := h1.mul (innerSL ℝ B₀).hasFDerivAt
        have hfn : ((fun y : E3 => h_rad ‖y‖) * ⇑(innerSL ℝ B₀)) = φ n := by ext y; simp [φ, h_rad]
        rw [hfn] at h2
        have hL : h_rad ‖x‖ • innerSL ℝ B₀ + (innerSL ℝ B₀ x) • ((deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x) =
            h_rad ‖x‖ • innerSL ℝ B₀ + (inner ℝ B₀ x * deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x := by
          ext w; simp; ring
        rw [hL] at h2; exact h2
      have hnorm_fd : ‖fderiv ℝ (φ n) x‖ ≤ (|h_rad ‖x‖| + ‖x‖ * |deriv h_rad ‖x‖|) * ‖B₀‖ := by
        rw [hfd_φ.fderiv]
        have h1 : ‖h_rad ‖x‖ • innerSL ℝ B₀‖ ≤ |h_rad ‖x‖| * ‖B₀‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_innerSL_le B₀) (abs_nonneg _)
        have h2 : ‖(inner ℝ B₀ x * deriv h_rad ‖x‖ / ‖x‖) • innerSL ℝ x‖ ≤ ‖x‖ * |deriv h_rad ‖x‖| * ‖B₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx_pos]
          have hcs : |inner ℝ B₀ x| ≤ ‖B₀‖ * ‖x‖ := abs_real_inner_le_norm B₀ x
          calc |inner ℝ B₀ x| * |deriv h_rad ‖x‖| / ‖x‖ * ‖innerSL ℝ x‖
              ≤ |inner ℝ B₀ x| * |deriv h_rad ‖x‖| / ‖x‖ * ‖x‖ :=
                mul_le_mul_of_nonneg_left (norm_innerSL_le x) (by positivity)
            _ = |inner ℝ B₀ x| * |deriv h_rad ‖x‖| := by field_simp [hx_pos.ne']
            _ ≤ (‖B₀‖ * ‖x‖) * |deriv h_rad ‖x‖| := mul_le_mul_of_nonneg_right hcs (abs_nonneg _)
            _ = ‖x‖ * |deriv h_rad ‖x‖| * ‖B₀‖ := by ring
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ |h_rad ‖x‖| * ‖B₀‖ + ‖x‖ * |deriv h_rad ‖x‖| * ‖B₀‖ := by linarith
          _ = (|h_rad ‖x‖| + ‖x‖ * |deriv h_rad ‖x‖|) * ‖B₀‖ := by ring
      have hg_bd := (norm_grad3_le (φ := φ n) x).trans (mul_le_mul_of_nonneg_left hnorm_fd zero_le_two)
      by_cases hx2R : ‖x‖ ≤ 2 * R
      · -- Inner region `R + ε n ≤ ‖x‖ ≤ 2 R`: `χ n = 1` near `‖x‖`!
        have hM_big : 2 * R < M n := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hloc_h : h_rad =ᶠ[𝓝 ‖x‖] f n := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (lt_of_le_of_lt hx2R hM_big),
            isOpen_Ioi.mem_nhds hx_pos] with r hr hr_pos
          dsimp only [h_rad]
          rw [hχ_one_in n r (by rw [abs_of_pos hr_pos]; exact hr.le), one_mul]
        have hval : |h_rad ‖x‖| ≤ 1 / 2 := by
          rw [hloc_h.eq_of_nhds]
          dsimp only [f]; simp only [not_le.mpr hx_gt, ↓reduceIte]
          have h1 : 0 ≤ R ^ 3 / (2 * ‖x‖ ^ 3) := by positivity
          have h2 : R ^ 3 / (2 * ‖x‖ ^ 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : R ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ hR.le hx_gt.le 3
            linarith
          have hb0 : 0 ≤ (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) := unitBump.nonneg
          have hb1 : (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) ≤ 1 := unitBump.le_one
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        have hder : ‖x‖ * |deriv h_rad ‖x‖| ≤ 3 + 14 * M₀ := by
          rw [hloc_h.deriv_eq]
          by_cases hbig : R + 2 * ε n < ‖x‖
          · have hloc_f : f n =ᶠ[𝓝 ‖x‖] fun r => R ^ 3 / (2 * r ^ 3) := by
              filter_upwards [isOpen_Ioi.mem_nhds hbig] with r hr; exact hf_out n r hr.le
            rw [hloc_f.deriv_eq]
            have hd : HasDerivAt (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) ‖x‖ := by
              have h1 := (hasDerivAt_inv_cube hx_pos).const_mul (R ^ 3 / 2)
              have hfn : (fun r : ℝ => R ^ 3 / 2 * (1 / r ^ 3)) = fun r => R ^ 3 / (2 * r ^ 3) := by
                ext r; ring
              rw [hfn] at h1; convert h1 using 1; ring
            rw [hd.deriv, abs_neg, abs_of_pos (by positivity)]
            have h3 : R ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ hR.le hx_gt.le 3
            have hstep : ‖x‖ * (3 * R ^ 3 / (2 * ‖x‖ ^ 4)) = (3 / 2 : ℝ) * (R ^ 3 / ‖x‖ ^ 3) := by
              field_simp [hx_pos.ne']
            rw [hstep]
            have hq : R ^ 3 / ‖x‖ ^ 3 ≤ 1 := (div_le_one (pow_pos hx_pos 3)).mpr h3
            nlinarith
          · have hx_le2 : ‖x‖ ≤ R + 2 * ε n := le_of_not_gt hbig
            have hloc_f : f n =ᶠ[𝓝 ‖x‖] fun r =>
                (1 / 2 : ℝ) * unitBump ((r - R) / ε n) + (R ^ 3 / (2 * r ^ 3)) * (1 - unitBump ((r - R) / ε n)) := by
              filter_upwards [isOpen_Ioi.mem_nhds hx_gt] with r hr
              dsimp only [f]; simp [not_le.mpr hr]
            rw [hloc_f.deriv_eq]
            have h1 : HasDerivAt (fun r : ℝ => (unitBump : ℝ → ℝ) ((r - R) / ε n))
                (deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) / ε n) ‖x‖ := by
              have ha : HasDerivAt (fun t : ℝ => (t - R) / ε n) (1 / ε n) ‖x‖ := by
                convert ((hasDerivAt_id' ‖x‖).sub_const R).div_const (ε n) using 1
              have hb := ((unitBump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp ‖x‖ ha
              simpa only [Function.comp_def, mul_one_div] using hb
            have h2 : HasDerivAt (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) ‖x‖ := by
              have ha := (hasDerivAt_inv_cube hx_pos).const_mul (R ^ 3 / 2)
              have hfn : (fun r : ℝ => R ^ 3 / 2 * (1 / r ^ 3)) = fun r => R ^ 3 / (2 * r ^ 3) := by
                ext r; ring
              rw [hfn] at ha; convert ha using 1; ring
            have htot := (h1.const_mul (1 / 2 : ℝ)).add (h2.mul (h1.const_sub 1))
            have hder_eq : deriv (fun r => (1 / 2 : ℝ) * unitBump ((r - R) / ε n) +
                (R ^ 3 / (2 * r ^ 3)) * (1 - unitBump ((r - R) / ε n))) ‖x‖ =
                (deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) / ε n) * (1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3)) +
                (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) * (1 - unitBump ((‖x‖ - R) / ε n)) := by
              change deriv ((fun y => (1 / 2 : ℝ) * unitBump ((y - R) / ε n)) +
                (fun r => R ^ 3 / (2 * r ^ 3)) * fun y => 1 - unitBump ((y - R) / ε n)) ‖x‖ = _
              rw [htot.deriv]; ring
            rw [hder_eq]
            have hdiff : |1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3)| ≤ 7 * ε n / R := by
              have hle : R ^ 3 / (2 * ‖x‖ ^ 3) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith [pow_le_pow_left₀ hR.le hx_gt.le 3]
              rw [abs_of_nonneg (by linarith)]
              have heq : 1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3) =
                  (‖x‖ - R) * (‖x‖ ^ 2 + ‖x‖ * R + R ^ 2) / (2 * ‖x‖ ^ 3) := by
                field_simp [hx_pos.ne']; ring
              rw [heq]
              have hnum : (‖x‖ - R) * (‖x‖ ^ 2 + ‖x‖ * R + R ^ 2) ≤ (2 * ε n) * (7 * R ^ 2) :=
                mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
              have hden : 2 * R ^ 3 ≤ 2 * ‖x‖ ^ 3 := by linarith [pow_le_pow_left₀ hR.le hx_gt.le 3]
              calc _ ≤ (2 * ε n) * (7 * R ^ 2) / (2 * ‖x‖ ^ 3) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                _ ≤ (2 * ε n) * (7 * R ^ 2) / (2 * R ^ 3) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
                _ = 7 * ε n / R := by field_simp [hR.ne']
            have hA : ‖x‖ * |(deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) / ε n) * (1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3))| ≤
                14 * M₀ := by
              rw [abs_mul, abs_div, abs_of_pos (hε_pos n)]
              have hinner : |deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n)| / ε n * |1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3)| ≤
                  (M₀ / ε n) * (7 * ε n / R) :=
                mul_le_mul (div_le_div_of_nonneg_right (hM₀ _) (hε_pos n).le) hdiff
                  (abs_nonneg _) (div_nonneg hM₀_nn (hε_pos n).le)
              have hstep := mul_le_mul hx2R hinner
                (mul_nonneg (div_nonneg (abs_nonneg _) (hε_pos n).le) (abs_nonneg _)) (by linarith)
              have heq : (2 * R) * ((M₀ / ε n) * (7 * ε n / R)) = 14 * M₀ := by
                field_simp [(hε_pos n).ne', hR.ne']; ring
              linarith
            have hB : ‖x‖ * |(-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) * (1 - unitBump ((‖x‖ - R) / ε n))| ≤ 3 := by
              rw [abs_mul, abs_neg, abs_of_pos (by positivity),
                abs_of_nonneg (by linarith [unitBump.le_one (x := (‖x‖ - R) / ε n)])]
              have hle1 : 1 - (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) ≤ 1 := by linarith [unitBump.nonneg (x := (‖x‖ - R) / ε n)]
              have hq : R ^ 3 / ‖x‖ ^ 3 ≤ 1 := (div_le_one (pow_pos hx_pos 3)).mpr (pow_le_pow_left₀ hR.le hx_gt.le 3)
              calc ‖x‖ * (3 * R ^ 3 / (2 * ‖x‖ ^ 4) * (1 - (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n)))
                  ≤ ‖x‖ * (3 * R ^ 3 / (2 * ‖x‖ ^ 4) * 1) := by gcongr
                _ = (3 / 2 : ℝ) * (R ^ 3 / ‖x‖ ^ 3) := by field_simp [hx_pos.ne']
                _ ≤ 3 := by linarith
            have htri := abs_add_le
              ((deriv (unitBump : ℝ → ℝ) ((‖x‖ - R) / ε n) / ε n) * (1 / 2 - R ^ 3 / (2 * ‖x‖ ^ 3)))
              ((-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) * (1 - unitBump ((‖x‖ - R) / ε n)))
            have hmul := mul_le_mul_of_nonneg_left htri hx_pos.le
            linarith
        dsimp only [domG]; simp only [hx2R, ↓reduceIte]; dsimp only [C_in]
        nlinarith [norm_nonneg B₀]
      · -- Outer region `2 * R < ‖x‖`: `f n r = R³ / (2 r³)` near `‖x‖`!
        have hx_gt2R : 2 * R < ‖x‖ := lt_of_not_ge hx2R
        have hloc_h : h_rad =ᶠ[𝓝 ‖x‖] fun r => χ n r * (R ^ 3 / (2 * r ^ 3)) := by
          have hgt_e : R + 2 * ε n < ‖x‖ := by linarith [hε_le n]
          filter_upwards [isOpen_Ioi.mem_nhds hgt_e] with r hr
          dsimp only [h_rad]; rw [hf_out n r hr.le]
        have hval : |h_rad ‖x‖| ≤ R ^ 3 / (2 * ‖x‖ ^ 3) := by
          rw [hloc_h.eq_of_nhds, abs_mul, abs_of_nonneg unitBump.nonneg, abs_of_pos (by positivity)]
          calc χ n ‖x‖ * (R ^ 3 / (2 * ‖x‖ ^ 3)) ≤ 1 * (R ^ 3 / (2 * ‖x‖ ^ 3)) :=
                mul_le_mul_of_nonneg_right unitBump.le_one (by positivity)
            _ = R ^ 3 / (2 * ‖x‖ ^ 3) := one_mul _
        have hder : ‖x‖ * |deriv h_rad ‖x‖| ≤ (3 / 2 + M₀) * R ^ 3 / ‖x‖ ^ 3 := by
          rw [hloc_h.deriv_eq]
          have h1 : HasDerivAt (χ n) (deriv (unitBump : ℝ → ℝ) (‖x‖ / M n) / M n) ‖x‖ := by
            have ha : HasDerivAt (fun t : ℝ => t / M n) (1 / M n) ‖x‖ := by
              simpa using (hasDerivAt_id' ‖x‖).div_const (M n)
            have hb := ((unitBump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp ‖x‖ ha
            simpa only [Function.comp_def, mul_one_div] using hb
          have h2 : HasDerivAt (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) ‖x‖ := by
            have ha := (hasDerivAt_inv_cube hx_pos).const_mul (R ^ 3 / 2)
            have hfn : (fun r : ℝ => R ^ 3 / 2 * (1 / r ^ 3)) = fun r => R ^ 3 / (2 * r ^ 3) := by
              ext r; ring
            rw [hfn] at ha; convert ha using 1; ring
          change ‖x‖ * |deriv (χ n * fun r => R ^ 3 / (2 * r ^ 3)) ‖x‖| ≤ _
          rw [(h1.mul h2).deriv]
          have hA : ‖x‖ * |(deriv (unitBump : ℝ → ℝ) (‖x‖ / M n) / M n) * (R ^ 3 / (2 * ‖x‖ ^ 3))| ≤
              M₀ * R ^ 3 / ‖x‖ ^ 3 := by
            by_cases hbig : 2 * M n < ‖x‖
            · have hloc_b : (unitBump : ℝ → ℝ) =ᶠ[𝓝 (‖x‖ / M n)] fun _ => (0 : ℝ) := by
                have hgt2 : 2 < |‖x‖ / M n| := by
                  rw [abs_of_pos (div_pos hx_pos (hM_pos n)), lt_div_iff₀ (hM_pos n)]; linarith
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2] with t ht
                exact unitBump_zero_of_abs_ge ht.le
              rw [hloc_b.deriv_eq, deriv_const]; simp; positivity
            · have hx_le2M : ‖x‖ ≤ 2 * M n := le_of_not_gt hbig
              rw [abs_mul, abs_div, abs_of_pos (hM_pos n), abs_of_pos (by positivity : (0 : ℝ) < R ^ 3 / (2 * ‖x‖ ^ 3))]
              have hinner : |deriv (unitBump : ℝ → ℝ) (‖x‖ / M n)| / M n * (R ^ 3 / (2 * ‖x‖ ^ 3)) ≤
                  (M₀ / M n) * (R ^ 3 / (2 * ‖x‖ ^ 3)) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM₀ _) (hM_pos n).le) (by positivity)
              have hstep := mul_le_mul hx_le2M hinner
                (mul_nonneg (div_nonneg (abs_nonneg _) (hM_pos n).le) (by positivity))
                (by linarith [hM_pos n])
              have heq : (2 * M n) * ((M₀ / M n) * (R ^ 3 / (2 * ‖x‖ ^ 3))) = M₀ * R ^ 3 / ‖x‖ ^ 3 := by
                field_simp [(hM_pos n).ne', hx_pos.ne']
              linarith
          have hB : ‖x‖ * |χ n ‖x‖ * (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4)))| ≤ (3 / 2 : ℝ) * R ^ 3 / ‖x‖ ^ 3 := by
            rw [abs_mul, abs_of_nonneg unitBump.nonneg, abs_neg, abs_of_pos (by positivity)]
            calc ‖x‖ * (χ n ‖x‖ * (3 * R ^ 3 / (2 * ‖x‖ ^ 4)))
                ≤ ‖x‖ * (1 * (3 * R ^ 3 / (2 * ‖x‖ ^ 4))) := by gcongr; exact unitBump.le_one
              _ = (3 / 2 : ℝ) * R ^ 3 / ‖x‖ ^ 3 := by field_simp [hx_pos.ne']
          have htri := abs_add_le
            ((deriv (unitBump : ℝ → ℝ) (‖x‖ / M n) / M n) * (R ^ 3 / (2 * ‖x‖ ^ 3)))
            (χ n ‖x‖ * (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))))
          have hmul := mul_le_mul_of_nonneg_left htri hx_pos.le
          have hsum : M₀ * R ^ 3 / ‖x‖ ^ 3 + (3 / 2 : ℝ) * R ^ 3 / ‖x‖ ^ 3 = (3 / 2 + M₀) * R ^ 3 / ‖x‖ ^ 3 := by ring
          linarith
        dsimp only [domG]; simp only [hx2R, ↓reduceIte]; dsimp only [C_out]
        have hstep : 2 * ((|h_rad ‖x‖| + ‖x‖ * |deriv h_rad ‖x‖|) * ‖B₀‖) ≤
            2 * ((R ^ 3 / (2 * ‖x‖ ^ 3) + (3 / 2 + M₀) * R ^ 3 / ‖x‖ ^ 3) * ‖B₀‖) := by
          gcongr
        have hstep2 : 2 * ((R ^ 3 / (2 * ‖x‖ ^ 3) + (3 / 2 + M₀) * R ^ 3 / ‖x‖ ^ 3) * ‖B₀‖) ≤
            2 * (4 + M₀) * R ^ 3 * ‖B₀‖ / ‖x‖ ^ 3 := by
          have heq1 : 2 * ((R ^ 3 / (2 * ‖x‖ ^ 3) + (3 / 2 + M₀) * R ^ 3 / ‖x‖ ^ 3) * ‖B₀‖) =
              (4 + 2 * M₀) * R ^ 3 * ‖B₀‖ / ‖x‖ ^ 3 := by ring
          have heq2 : 2 * (4 + M₀) * R ^ 3 * ‖B₀‖ / ‖x‖ ^ 3 =
              (8 + 2 * M₀) * R ^ 3 * ‖B₀‖ / ‖x‖ ^ 3 := by ring
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_right (by nlinarith [pow_pos hR 3, norm_nonneg B₀]) (by positivity)
        exact hg_bd.trans (hstep.trans hstep2)
  -- `domG²` is integrable, so `(1/2)(‖B‖² + domG²)` is an `L¹` dominator for `inner ℝ (B x) (grad3 (φ n) x)`!
  have hdomG_sq_int : Integrable (fun x => domG x ^ 2) volume := by
    have hsplit : (fun x : E3 => domG x ^ 2) =
        fun x => (Metric.closedBall (0 : E3) (2 * R)).indicator (fun _ => C_in ^ 2) x +
          ({x : E3 | 2 * R < ‖x‖}).indicator (fun y => C_out ^ 2 * (1 / ‖y‖ ^ 6)) x := by
      ext x
      by_cases hx : ‖x‖ ≤ 2 * R
      · have hmem : x ∈ Metric.closedBall (0 : E3) (2 * R) := by simpa [mem_closedBall_zero_iff] using hx
        have hnot2 : x ∉ {x : E3 | 2 * R < ‖x‖} := not_lt.mpr hx
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot2]
        simp [domG, hx]
      · have hgt : 2 * R < ‖x‖ := lt_of_not_ge hx
        have hnot : x ∉ Metric.closedBall (0 : E3) (2 * R) := by simpa [mem_closedBall_zero_iff] using hx
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem (s := {x : E3 | 2 * R < ‖x‖}) hgt]
        simp only [domG, hx, ↓reduceIte, zero_add, div_pow]; ring
    rw [hsplit]
    have h1 : Integrable ((Metric.closedBall (0 : E3) (2 * R)).indicator (fun _ => C_in ^ 2)) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    have h2 : Integrable (({x : E3 | 2 * R < ‖x‖}).indicator (fun y : E3 => C_out ^ 2 * (1 / ‖y‖ ^ 6))) volume := by
      have hsub : {x : E3 | 2 * R < ‖x‖} ⊆ {x : E3 | R < ‖x‖} := fun x hx => by
        have hx' : 2 * R < ‖x‖ := hx; change R < ‖x‖; linarith
      have hmeas2 : MeasurableSet {x : E3 | 2 * R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
      rw [integrable_indicator_iff hmeas2]
      exact (((integrable_indicator_iff hext_meas).mp hinv6_int).mono_set hsub).const_mul (C_out ^ 2)
    exact h1.add h2
  let H_dom : E3 → ℝ := fun x => (1 / 2 : ℝ) * (‖B x‖ ^ 2 + domG x ^ 2)
  have hH_int : Integrable H_dom volume :=
    ((integrable_norm_sq_of_memLp hB_L2).add hdomG_sq_int).const_mul (1 / 2 : ℝ)
  let F_div : ℕ → E3 → ℝ := fun n x => inner ℝ (B x) (grad3 (φ n) x)
  let G_div : E3 → ℝ := fun x =>
    (sphBall R).indicator (fun y => (1 / 2 : ℝ) * inner ℝ (B y) B₀) x -
      ({x : E3 | R < ‖x‖}).indicator (fun y => inner ℝ (B y) (D y)) x
  have hFdiv_meas : ∀ n, AEStronglyMeasurable (F_div n) volume := fun n => by
    have hgc : Continuous (grad3 (φ n)) := by
      have hfd_c : Continuous (fderiv ℝ (φ n)) := (hφ_smooth n).continuous_fderiv (by simp)
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp hfd_c
    exact continuous_inner.comp_aestronglyMeasurable (hB_L2.aestronglyMeasurable.prodMk hgc.aestronglyMeasurable)
  have hFdiv_bound : ∀ n, ∀ᵐ x ∂volume, ‖F_div n x‖ ≤ H_dom x := fun n => ae_of_all _ fun x => by
    dsimp only [F_div, H_dom]
    rw [Real.norm_eq_abs]
    have hcs : |inner ℝ (B x) (grad3 (φ n) x)| ≤ ‖B x‖ * ‖grad3 (φ n) x‖ := abs_real_inner_le_norm _ _
    have h1 := hgrad_dom n x
    have h2 : ‖B x‖ * ‖grad3 (φ n) x‖ ≤ ‖B x‖ * domG x := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    nlinarith [sq_nonneg (‖B x‖ - domG x)]
  have hFdiv_lim : ∀ᵐ x ∂volume, Tendsto (fun n => F_div n x) atTop (𝓝 (G_div x)) := by
    have hne : ∀ᵐ x ∂(volume : Measure E3), ‖x‖ ≠ R := by rw [ae_iff]; simpa using hzeroR
    filter_upwards [hne] with x hneR
    rcases lt_or_gt_of_ne hneR with hlt | hgt
    · have hG : G_div x = (1 / 2 : ℝ) * inner ℝ (B x) B₀ := by
        dsimp only [G_div]
        rw [Set.indicator_of_mem (show x ∈ sphBall R from hlt),
          Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) (not_lt.mpr hlt.le), sub_zero]
      have hF : ∀ n, F_div n x = (1 / 2 : ℝ) * inner ℝ (B x) B₀ := fun n => by
        have hloc : φ n =ᶠ[𝓝 x] ⇑((1 / 2 : ℝ) • innerSL ℝ B₀) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖x‖ < R + ε n by linarith [hε_pos n])] with y hy
          have hM_big : |‖y‖| ≤ M n := by
            rw [abs_of_nonneg (norm_nonneg y)]
            have hM4 : 4 * R ≤ M n := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [hε_le n]
          simp [φ, hf_in n ‖y‖ hy.le, hχ_one_in n ‖y‖ hM_big]
        dsimp only [F_div]
        rw [inner_grad3_eq_fderiv, hloc.fderiv_eq, ((1 / 2 : ℝ) • innerSL ℝ B₀).fderiv]
        simp [real_inner_comm]
      simp [hF, hG]
    · have hG : G_div x = -inner ℝ (B x) (D x) := by
        dsimp only [G_div]
        rw [Set.indicator_of_notMem (show x ∉ sphBall R from not_lt.mpr hgt.le),
          Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hgt, zero_sub]
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R / (2 * (‖x‖ - R)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (‖x‖ / (4 * R))
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have hlow : R + 2 * ε n < ‖x‖ := by
        dsimp only [ε]
        have h1 : R / (2 * (‖x‖ - R)) < (n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (‖x‖ - R))).mp h1
        have h3 : 2 * (R / (4 * ((n : ℝ) + 1))) = R / (2 * ((n : ℝ) + 1)) := by
          field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        rw [h3]
        have h4 : R / (2 * ((n : ℝ) + 1)) < ‖x‖ - R := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      have hhigh : ‖x‖ < M n := by
        dsimp only [M]
        have h1 : ‖x‖ / (4 * R) < (n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mp h1
        linarith
      have hloc : φ n =ᶠ[𝓝 x] ((fun y : E3 => R ^ 3 / (2 * ‖y‖ ^ 3)) * ⇑(innerSL ℝ B₀)) := by
        have hopen : IsOpen {y : E3 | R + 2 * ε n < ‖y‖ ∧ ‖y‖ < M n} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hlow, hhigh⟩] with y ⟨hy1, hy2⟩
        simp [φ, hf_out n ‖y‖ hy1.le, hχ_one_in n ‖y‖ (by rw [abs_of_nonneg (norm_nonneg y)]; exact hy2.le)]
      have hx_pos : 0 < ‖x‖ := lt_trans hR hgt
      have hfd_psi : HasFDerivAt ((fun y : E3 => R ^ 3 / (2 * ‖y‖ ^ 3)) * ⇑(innerSL ℝ B₀))
          ((R ^ 3 / (2 * ‖x‖ ^ 3)) • innerSL ℝ B₀ +
            (-(3 * R ^ 3 * inner ℝ B₀ x / (2 * ‖x‖ ^ 5))) • innerSL ℝ x) x := by
        have h1 : HasDerivAt (fun r : ℝ => R ^ 3 / (2 * r ^ 3)) (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) ‖x‖ := by
          have ha := (hasDerivAt_inv_cube hx_pos).const_mul (R ^ 3 / 2)
          have hfn : (fun r : ℝ => R ^ 3 / 2 * (1 / r ^ 3)) = fun r => R ^ 3 / (2 * r ^ 3) := by
            ext r; ring
          rw [hfn] at ha; convert ha using 1; ring
        have h2 : HasFDerivAt (fun y : E3 => R ^ 3 / (2 * ‖y‖ ^ 3))
            ((-(3 * R ^ 3 / (2 * ‖x‖ ^ 5))) • innerSL ℝ x) x := by
          have ha := h1.comp_hasFDerivAt x (hasFDerivAt_norm_E3 hx_pos)
          have hL : (-(3 * R ^ 3 / (2 * ‖x‖ ^ 4))) • ((1 / ‖x‖) • innerSL ℝ x) =
              (-(3 * R ^ 3 / (2 * ‖x‖ ^ 5))) • innerSL ℝ x := by
            ext w; simp; field_simp [hx_pos.ne']
          rw [hL] at ha; exact ha
        have h3 := h2.mul (innerSL ℝ B₀).hasFDerivAt
        have hL : (R ^ 3 / (2 * ‖x‖ ^ 3)) • innerSL ℝ B₀ +
            (innerSL ℝ B₀ x) • ((-(3 * R ^ 3 / (2 * ‖x‖ ^ 5))) • innerSL ℝ x) =
            (R ^ 3 / (2 * ‖x‖ ^ 3)) • innerSL ℝ B₀ +
            (-(3 * R ^ 3 * inner ℝ B₀ x / (2 * ‖x‖ ^ 5))) • innerSL ℝ x := by
          ext w; simp; ring
        rw [hL] at h3; exact h3
      dsimp only [F_div]
      rw [inner_grad3_eq_fderiv, hloc.fderiv_eq, hfd_psi.fderiv, hG]
      dsimp only [D]
      simp [inner_smul_right, inner_sub_right]
      rw [real_inner_comm B₀ (B x), real_inner_comm x (B x)]
      field_simp [hx_pos.ne']; ring
  have htend_div := MeasureTheory.tendsto_integral_of_dominated_convergence H_dom hFdiv_meas
    hH_int hFdiv_bound hFdiv_lim
  have hFdiv_zero : ∀ n, ∫ x, F_div n x = 0 := fun n => hdivB_weak (φ n) (hφ_smooth n) (hφ_supp n)
  have hGdiv_zero : ∫ x, G_div x = 0 :=
    (by simpa [hFdiv_zero] using htend_div : (0 : ℝ) = ∫ x, G_div x).symm
  -- Extract `∫_{r > R} ⟪B, D⟫ = (1/2) ∫_{B_R} ⟪B, B₀⟫ = (2π/3) R³ ‖B₀‖²`!
  have hball_fin : volume (sphBall R) < ⊤ := by
    rw [show sphBall R = Metric.ball (0 : E3) R by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  have hB_in_int : Integrable ((sphBall R).indicator fun y => (1 / 2 : ℝ) * inner ℝ (B y) B₀) volume := by
    rw [integrable_indicator_iff hball_meas]
    refine (((integrable_norm_sq_of_memLp hB_L2).integrableOn.add
      (integrableOn_const (C := ‖B₀‖ ^ 2) (hs := hball_fin.ne))).const_mul (1 / 4 : ℝ)).mono'
      ((aestronglyMeasurable_const.mul
        (continuous_inner.comp_aestronglyMeasurable (hB_L2.aestronglyMeasurable.prodMk aestronglyMeasurable_const))).restrict)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs : |inner ℝ (B y) B₀| ≤ ‖B y‖ * ‖B₀‖ := abs_real_inner_le_norm _ _
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖B y‖ - ‖B₀‖)]
  have hBD_int : Integrable (({x : E3 | R < ‖x‖}).indicator fun y => inner ℝ (B y) (D y)) volume := by
    have hD_meas : Measurable D := by
      dsimp only [D]
      have h1 : Measurable (fun x : E3 => R ^ 3 / (2 * ‖x‖ ^ 3)) :=
        measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 3))
      have h2 : Measurable (fun x : E3 => 3 * inner ℝ B₀ x / ‖x‖ ^ 2) :=
        (measurable_const.mul (innerSL ℝ B₀).continuous.measurable).div
          (continuous_norm.measurable.pow_const 2)
      exact h1.smul ((h2.smul measurable_id).sub measurable_const)
    refine (((integrable_norm_sq_of_memLp hB_L2).add hD_sq_int).const_mul (1 / 2 : ℝ)).mono'
      ((continuous_inner.comp_aestronglyMeasurable
        (hB_L2.aestronglyMeasurable.prodMk hD_meas.aestronglyMeasurable)).indicator hext_meas)
      (ae_of_all _ fun y => ?_)
    dsimp only [Pi.add_apply]
    by_cases hy : R < ‖y‖
    · rw [Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hy, Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hy, Real.norm_eq_abs]
      have hcs : |inner ℝ (B y) (D y)| ≤ ‖B y‖ * ‖D y‖ := abs_real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖B y‖ - ‖D y‖)]
    · rw [Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hy, Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hy, norm_zero]
      positivity
  have hcross_eq : ∫ x in {x : E3 | R < ‖x‖}, inner ℝ (B x) (D x) =
      (1 / 2 : ℝ) * ∫ x in sphBall R, inner ℝ (B x) B₀ := by
    dsimp only [G_div] at hGdiv_zero
    rw [integral_sub hB_in_int hBD_int, integral_indicator hball_meas,
      integral_indicator hext_meas, integral_const_mul] at hGdiv_zero
    linarith
  exact ⟨(integrable_indicator_iff hext_meas).mp hBD_int, hcross_eq⟩

/-- **Exterior Dipole Lower Bound (Theorem 4(b), Step 7 without spherical harmonics):**
For any `B ∈ L²(ℝ³)` with weak `∇ · B = 0` on `ℝ³` and `C²` harmonic components on `B_R`,
`(2π / 3) R³ ‖B(0)‖² ≤ ∫_{r > R} ‖B‖² dV`. -/
theorem dipole_exterior_lower_bound {R : ℝ} (hR : 0 < R) {B : E3 → E3}
    (hB_L2 : MemLp B 2 volume)
    (hB_cd : ∀ i : Fin 3, ContDiffOn ℝ 2 (fun x => B x i) (sphBall R))
    (hB_harm : ∀ i : Fin 3, ∀ x ∈ sphBall R, lap3 (fun y => B y i) x = 0)
    (hdivB_weak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (B x) (grad3 φ x) = 0) :
    (2 / 3 : ℝ) * Real.pi * R ^ 3 * ‖B 0‖ ^ 2 ≤ ∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2 := by
  let B₀ : E3 := B 0
  let D : E3 → E3 := fun x => (R ^ 3 / (2 * ‖x‖ ^ 3)) • ((3 * inner ℝ B₀ x / ‖x‖ ^ 2) • x - B₀)
  have hext_meas : MeasurableSet {x : E3 | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hball_fin : volume (sphBall R) < ⊤ := by
    rw [show sphBall R = Metric.ball (0 : E3) R by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  obtain ⟨hBD_int_on, hcross_eq⟩ := dipole_cross_identity hR hB_L2 hdivB_weak
  -- Step 1: `D ∈ L²({r > R})` and `∫_{r > R} ‖D‖² = (2π / 3) R³ ‖B₀‖²`
  have hD_norm_sq : ∀ x : E3, 0 < ‖x‖ →
      ‖D x‖ ^ 2 = (R ^ 6 / (4 * ‖x‖ ^ 6)) * (3 * (inner ℝ B₀ (eR x)) ^ 2 + ‖B₀‖ ^ 2) := fun x hx => by
    dsimp only [D]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), norm_sub_sq_real,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real]
    have hinner : inner ℝ B₀ (eR x) = inner ℝ B₀ x / ‖x‖ := by
      unfold eR; rw [inner_smul_right]; ring
    rw [hinner, real_inner_comm x B₀]; field_simp [hx.ne']; ring
  have hD_sq_int : Integrable ({x : E3 | R < ‖x‖}.indicator fun x => ‖D x‖ ^ 2) volume := by
    have hD_meas : Measurable D := by
      dsimp only [D]
      have h1 : Measurable (fun x : E3 => R ^ 3 / (2 * ‖x‖ ^ 3)) :=
        measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 3))
      have h2 : Measurable (fun x : E3 => 3 * inner ℝ B₀ x / ‖x‖ ^ 2) :=
        (measurable_const.mul (innerSL ℝ B₀).continuous.measurable).div
          (continuous_norm.measurable.pow_const 2)
      exact h1.smul ((h2.smul measurable_id).sub measurable_const)
    refine ((integrable_ext_inv_pow6 hR).const_mul (R ^ 6 * ‖B₀‖ ^ 2)).mono'
      ((hD_meas.norm.pow_const 2).indicator hext_meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : R < ‖x‖
    · rw [Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hx, Set.indicator_of_mem (s := {x : E3 | R < ‖x‖}) hx,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hD_norm_sq x (lt_trans hR hx)]
      have hcs : (inner ℝ B₀ (eR x)) ^ 2 ≤ ‖B₀‖ ^ 2 := by
        have h1 : |inner ℝ B₀ (eR x)| ≤ ‖B₀‖ := by
          simpa [norm_eR (lt_trans hR hx), mul_one] using abs_real_inner_le_norm B₀ (eR x)
        nlinarith [sq_abs (inner ℝ B₀ (eR x)), abs_nonneg (inner ℝ B₀ (eR x)), norm_nonneg B₀]
      calc (R ^ 6 / (4 * ‖x‖ ^ 6)) * (3 * (inner ℝ B₀ (eR x)) ^ 2 + ‖B₀‖ ^ 2)
          ≤ (R ^ 6 / (4 * ‖x‖ ^ 6)) * (4 * ‖B₀‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = R ^ 6 * ‖B₀‖ ^ 2 * (1 / ‖x‖ ^ 6) := by ring
    · rw [Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hx,
        Set.indicator_of_notMem (s := {x : E3 | R < ‖x‖}) hx]; simp
  have hD_int_val : ∫ x in {x : E3 | R < ‖x‖}, ‖D x‖ ^ 2 = (2 / 3 : ℝ) * Real.pi * R ^ 3 * ‖B₀‖ ^ 2 := by
    rw [← integral_indicator hext_meas, integral_eq_integral_toSphere hD_sq_int]
    let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    have hS_val : ∫ uS : Metric.sphere (0 : E3) 1, (3 * (inner ℝ B₀ uS.val) ^ 2 + ‖B₀‖ ^ 2) ∂μS =
        8 * Real.pi * ‖B₀‖ ^ 2 := by
      have : IsFiniteMeasure μS := by
        refine ⟨?_⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
        exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
      have h1 : Integrable (fun uS : Metric.sphere (0 : E3) 1 => 3 * (inner ℝ B₀ uS.val) ^ 2) μS :=
        (continuous_const.mul (((innerSL ℝ B₀).continuous.comp continuous_subtypeVal).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add h1 (integrable_const _), integral_const_mul, integral_toSphere_inner_sq B₀,
        integral_const, smul_eq_mul, show μS.real Set.univ = 4 * Real.pi from toSphere_real_univ_E3]
      ring
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, ({x : E3 | R < ‖x‖}.indicator (fun x => ‖D x‖ ^ 2)) (r • uS.val) ∂μS =
          (Set.Ioi R).indicator (fun s => (2 * Real.pi * R ^ 6 * ‖B₀‖ ^ 2) * s ^ (-4 : ℝ)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hgt : R < r
      · rw [Set.indicator_of_mem hgt]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            ({x : E3 | R < ‖x‖}.indicator (fun x => ‖D x‖ ^ 2)) (r • uS.val) =
              (R ^ 6 / (4 * r ^ 6)) * (3 * (inner ℝ B₀ uS.val) ^ 2 + ‖B₀‖ ^ 2) := fun uS => by
          rw [Set.indicator_of_mem (by change R < ‖r • uS.val‖; rw [hnorm uS]; exact hgt),
            hD_norm_sq (r • uS.val) (by rw [hnorm uS]; exact hr_pos), hnorm uS]
          have heR : eR (r • uS.val) = uS.val := by
            unfold eR; rw [hnorm uS, smul_smul, one_div_mul_cancel hr_pos.ne', one_smul]
          rw [heR]
        simp_rw [hcongr, integral_const_mul, hS_val]
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
        field_simp [hr_pos.ne']; ring
      · rw [Set.indicator_of_notMem hgt]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            ({x : E3 | R < ‖x‖}.indicator (fun x => ‖D x‖ ^ 2)) (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ R < ‖r • uS.val‖; rw [hnorm uS]; exact hgt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr fun r hr => lt_trans hR hr,
      integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR]
    have h1 : (-4 : ℝ) + 1 = -3 := by norm_num
    have h2 : R ^ (-3 : ℝ) = (R ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [h1, h2]; field_simp [hR.ne']
  -- Step 3: Evaluate `∫_{B_R} ⟪B, B₀⟫ = (4π/3) R³ ‖B₀‖²` via `meanValue_ball_of_harmonic`!
  have hcomp_int1 : ∀ i : Fin 3, IntegrableOn (fun x => B x i) (sphBall R) volume := fun i => by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).add
      (integrable_norm_sq_of_memLp hB_L2).integrableOn).mono'
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hB_L2.aestronglyMeasurable).restrict (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    have h1 : |B x i| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) i
    nlinarith [sq_nonneg (|B x i| - 1), abs_nonneg (B x i), norm_nonneg (B x), sq_abs (B x i)]
  have hball_inner : ∫ x in sphBall R, inner ℝ (B x) B₀ = (4 / 3 : ℝ) * Real.pi * R ^ 3 * ‖B₀‖ ^ 2 := by
    have hVb_pos : 0 < volume.real (sphBall R) := by rw [volume_real_sphBall hR.le]; positivity
    have hcomp_val : ∀ i : Fin 3, ∫ x in sphBall R, B x i = volume.real (sphBall R) * B₀ i := fun i => by
      have hmv := meanValue_ball_of_harmonic hR (hB_cd i) (hcomp_int1 i) (hB_harm i)
      have h1 := congrArg (fun t => volume.real (sphBall R) * t) hmv
      dsimp only at h1
      rw [← mul_assoc, mul_one_div_cancel hVb_pos.ne', one_mul] at h1
      exact h1.symm
    have hfn : (fun x : E3 => inner ℝ (B x) B₀) =
        fun x => (B₀ 0 * B x 0 + B₀ 1 * B x 1) + B₀ 2 * B x 2 := by
      ext x; simp [PiLp.inner_apply, Fin.sum_univ_three]
    have h01 : IntegrableOn (fun x => B₀ 0 * B x 0 + B₀ 1 * B x 1) (sphBall R) volume :=
      ((hcomp_int1 0).const_mul _).add ((hcomp_int1 1).const_mul _)
    rw [hfn, integral_add h01 ((hcomp_int1 2).const_mul _),
      integral_add ((hcomp_int1 0).const_mul _) ((hcomp_int1 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hcomp_val 0, hcomp_val 1, hcomp_val 2, volume_real_sphBall hR.le]
    have hB0sq : ‖B₀‖ ^ 2 = B₀ 0 ^ 2 + B₀ 1 ^ 2 + B₀ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hB0sq]; ring
  -- Step 4: `0 ≤ ∫_{r > R} ‖B - D‖² = ∫ ‖B‖² - 2 ∫ ⟪B, D⟫ + ∫ ‖D‖² = ∫ ‖B‖² - (2π/3) R³ ‖B₀‖²`!
  have hnn : 0 ≤ ∫ x in {x : E3 | R < ‖x‖}, ‖B x - D x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x : E3 => ‖B x - D x‖ ^ 2) = fun x => ‖B x‖ ^ 2 - 2 * inner ℝ (B x) (D x) + ‖D x‖ ^ 2 := by
    ext x; rw [norm_sub_sq_real]
  have hB2_int : IntegrableOn (fun x => ‖B x‖ ^ 2) {x : E3 | R < ‖x‖} volume :=
    (integrable_norm_sq_of_memLp hB_L2).integrableOn
  have hD2_int : IntegrableOn (fun x => ‖D x‖ ^ 2) {x : E3 | R < ‖x‖} volume :=
    (integrable_indicator_iff hext_meas).mp hD_sq_int
  have hsub : IntegrableOn (fun x => ‖B x‖ ^ 2 - 2 * inner ℝ (B x) (D x)) {x : E3 | R < ‖x‖} volume :=
    hB2_int.sub (hBD_int_on.const_mul 2)
  rw [hexp, integral_add hsub hD2_int,
    integral_sub hB2_int (hBD_int_on.const_mul 2), integral_const_mul,
    hcross_eq, hball_inner, hD_int_val] at hnn
  linarith

/-! ## 4. Unconditional Theorem 4(b) Dipole Floor and `4 σ_Y ln(R_out / R)` Ceiling -/

/-- **Theorem 4(b) Unconditional Dipole Floor (Steps 6–7):**
Combines `pohozaev_exterior_identity`, `meanValue_sq_of_harmonic_vec`, and
`dipole_exterior_lower_bound` to discharge the dipole floor hypothesis of Theorem 4(b) directly
from Maxwell's equations (`∇ · B = 0` on `ℝ³`, `C²` harmonic in `B_R`, current-free outside `B_R`). -/
theorem thm_4b_dipole_floor {μ₀ R : ℝ} (hμ : 0 < μ₀) (hR : 0 < R) {B : E3 → E3}
    (hB_L2 : MemLp B 2 volume)
    (hB_cd : ∀ i : Fin 3, ContDiffOn ℝ 2 (fun x => B x i) (sphBall R))
    (hB_harm : ∀ i : Fin 3, ∀ x ∈ sphBall R, lap3 (fun y => B y i) x = 0)
    (hdivB_weak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (B x) (grad3 φ x) = 0)
    (hTM_ext : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : E3 | R < ‖x‖} →
      ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad φ x) = 0) :
    2 * Real.pi * (‖B 0‖ ^ 2 / (2 * μ₀)) ≤
      (1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
      (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) := by
  rw [pohozaev_exterior_identity hμ hR hB_L2 hTM_ext]
  have hMV := meanValue_sq_of_harmonic_vec hR hB_L2 hB_cd hB_harm
  rw [volume_real_sphBall hR.le] at hMV
  have hin : (4 / 3 : ℝ) * Real.pi * R ^ 3 * ‖B 0‖ ^ 2 ≤ ∫ x in sphBall R, ‖B x‖ ^ 2 := by
    have hVb : 0 < (4 / 3 : ℝ) * Real.pi * R ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hMV hVb.le
    rwa [← mul_assoc, mul_one_div_cancel hVb.ne', one_mul] at hmul
  have hout := dipole_exterior_lower_bound hR hB_L2 hB_cd hB_harm hdivB_weak
  rw [integral_div, integral_div]
  have hsum : 2 * Real.pi * R ^ 3 * ‖B 0‖ ^ 2 ≤
      (∫ x in sphBall R, ‖B x‖ ^ 2) + (∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2) := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * μ₀ * R ^ 3))
  have hL : (1 / (2 * μ₀ * R ^ 3)) * (2 * Real.pi * R ^ 3 * ‖B 0‖ ^ 2) =
      2 * Real.pi * (‖B 0‖ ^ 2 / (2 * μ₀)) := by field_simp [hμ.ne', hR.ne']
  have hR' : (1 / (2 * μ₀ * R ^ 3)) *
      ((∫ x in sphBall R, ‖B x‖ ^ 2) + (∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2)) =
      (1 / R ^ 3) * ((∫ x in sphBall R, ‖B x‖ ^ 2) / (2 * μ₀)) +
      (1 / R ^ 3) * ((∫ x in {x : E3 | R < ‖x‖}, ‖B x‖ ^ 2) / (2 * μ₀)) := by
    field_simp [hμ.ne', hR.ne']
  linarith

end MagnetStrength
