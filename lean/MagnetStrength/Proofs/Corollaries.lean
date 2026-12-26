-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Cylindrical
public import MagnetStrength.Proofs.PhaseTransition
public import MagnetStrength.Proofs.Bessel

/-!
# Corollaries 1(a)–(b) and Theorem 1(b) Assembly

Proves:
1. Corollary 1(a) (Eq. 3.10): axisymmetric pure-toroidal Tresca and von Mises ceilings,
   including a self-contained Lemma-1 proof that `B_φ = 0` a.e. inside the support-free
   central bore `{ρ < R₀}` (via a piecewise-linear radial test field `ρ ψ_ε(ρ) e_ρ`).
2. Corollary 1(b), Eq. (3.11): finite-solenoid `λ ≥ 0` inequality directly from Theorem 2,
   plus numerical enclosure `1.8742 < alphaStar < 1.8743`.
3. Theorem 1(b), Eq. (3.6): pointwise central-field ceiling combining Theorem 1(a) (Eq. 3.3)
   and the Bessel central-field inequality (Eq. 3.4) under the classical cylindrical harmonic
   Fourier–Bessel representation (Evans 2010 / Stein–Shakarchi 2003 / Watson 1944).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

namespace MagnetStrength

/-! ## Numerical Enclosure `1.8742 < alphaStar < 1.8743` -/

/-- Rational-argument upper/lower bounds on `Real.log` via the alternating `atanh` series
`log ((1+t)/(1-t)) = 2 ∑_{k≥0} t^{2k+1} / (2k+1)` (or directly via `exp` Taylor polynomials!). -/
private lemma exp_lt_of_taylor {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 30000 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 8) (by norm_num)
  rw [abs_le] at h
  have hsum : ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg hx0] at h
  have hrem : x ^ 8 * ((8 + 1 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤ x ^ 8 / 30000 := by
    have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac]
    have hx8 : 0 ≤ x ^ 8 := pow_nonneg hx0 8
    nlinarith
  linarith [h.2]

private lemma taylor_lt_exp {x : ℝ} (hx0 : 0 < x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 < Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx0.le 9
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hpos : 0 < x ^ 8 / 40320 := by positivity
  linarith

/-- **Numerical enclosure of the critical solenoid aspect ratio:** `1.8742 < α_* < 1.8743`. -/
theorem alphaStar_bounds : (1.8742 : ℝ) < alphaStar ∧ alphaStar < 1.8743 := by
  -- `1.8742² - 1 = 2.51262564`, `/4 = 0.62815641`; `exp(0.62815641) < 1.8742` -> `phaseDefect 1.8742 < 0`
  -- `1.8743² - 1 = 2.51300049`, `/4 = 0.6282501225`; `1.8743 < exp(0.6282501225)` -> `0 < phaseDefect 1.8743`
  have hlo : (1.8742 : ℝ) ^ 2 - 1 < 4 * Real.log (1.8742 : ℝ) := by
    have h1 : ((1.8742 : ℝ) ^ 2 - 1) / 4 < Real.log (1.8742 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1.8742)]
      have ht := exp_lt_of_taylor (x := ((1.8742 : ℝ) ^ 2 - 1) / 4) (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) + ((1.8742 : ℝ) ^ 2 - 1) / 4 + (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 2 / 2 +
        (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 3 / 6 + (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 4 / 24 +
        (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 5 / 120 + (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 6 / 720 +
        (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 7 / 5040 + (((1.8742 : ℝ) ^ 2 - 1) / 4) ^ 8 / 30000 < 1.8742 by norm_num]
    linarith
  have hhi : 4 * Real.log (1.8743 : ℝ) < (1.8743 : ℝ) ^ 2 - 1 := by
    have h1 : Real.log (1.8743 : ℝ) < ((1.8743 : ℝ) ^ 2 - 1) / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1.8743)]
      have ht := taylor_lt_exp (x := ((1.8743 : ℝ) ^ 2 - 1) / 4) (by norm_num)
      linarith [show (1.8743 : ℝ) < 1 + ((1.8743 : ℝ) ^ 2 - 1) / 4 + (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 2 / 2 +
        (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 3 / 6 + (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 4 / 24 +
        (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 5 / 120 + (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 6 / 720 +
        (((1.8743 : ℝ) ^ 2 - 1) / 4) ^ 7 / 5040 by norm_num]
    linarith
  constructor
  · by_contra hle
    have hge : alphaStar ≤ 1.8742 := le_of_not_gt hle
    have hsign := (phaseDefect_sign (by norm_num : (1 : ℝ) < 1.8742)).2 hge
    linarith
  · by_contra hge
    have hle : 1.8743 ≤ alphaStar := le_of_not_gt hge
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hsign := (phaseDefect_sign (by norm_num : (1 : ℝ) < 1.8743)).1 hlt
      linarith
    · have := alphaStar_eq; rw [← heq] at this; linarith

/-! ## Corollary 1(a): Axisymmetric Pure-Toroidal Magnets (Eq. 3.10) -/

private lemma continuous_cylRho : Continuous cylRho :=
  Real.continuous_sqrt.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))

/-- Projection onto the horizontal `xy`-plane `(x₀, x₁, 0)` as a continuous linear map. -/
private def projXY : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then 0 else x i)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private lemma norm_projXY (x : E3) : ‖projXY x‖ = cylRho x := by
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : ‖projXY x‖ ^ 2 = cylRho x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hρ2]
    simp [projXY, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (projXY x), cylRho_nonneg x]

private lemma norm_projXY_le (x : E3) : ‖projXY x‖ ≤ ‖x‖ := by
  have hsq : ‖projXY x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [projXY, Fin.sum_univ_three]
    linarith [sq_nonneg (x 2)]
  nlinarith [norm_nonneg (projXY x), norm_nonneg x]

/-- Globally Lipschitz bore-supported radial test field `vBore R₀ x = max(0, R₀ - ρ) (x₀, x₁, 0)`. -/
private def vBore (R₀ : ℝ) (x : E3) : E3 :=
  max 0 (R₀ - cylRho x) • projXY x

private lemma lipschitzWith_vBore {R₀ : ℝ} (hR₀ : 0 < R₀) :
    LipschitzWith ⟨2 * R₀, by positivity⟩ (vBore R₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change ‖vBore R₀ x - vBore R₀ y‖ ≤ (2 * R₀) * ‖x - y‖
  have hlip_rho : ∀ a b : E3, |cylRho a - cylRho b| ≤ ‖a - b‖ := fun a b => by
    rw [← norm_projXY a, ← norm_projXY b]
    calc |‖projXY a‖ - ‖projXY b‖| ≤ ‖projXY a - projXY b‖ := abs_norm_sub_norm_le _ _
      _ = ‖projXY (a - b)‖ := by rw [map_sub]
      _ ≤ ‖a - b‖ := norm_projXY_le (a - b)
  have hlip_g : ∀ a b : E3, |max (0 : ℝ) (R₀ - cylRho a) - max 0 (R₀ - cylRho b)| ≤ ‖a - b‖ :=
    fun a b => by
      have h1 : |max (0 : ℝ) (R₀ - cylRho a) - max 0 (R₀ - cylRho b)| ≤
          |(R₀ - cylRho a) - (R₀ - cylRho b)| := by
        rw [max_comm 0 (R₀ - cylRho a), max_comm 0 (R₀ - cylRho b)]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |(R₀ - cylRho a) - (R₀ - cylRho b)| = |cylRho a - cylRho b| := by
        rw [show (R₀ - cylRho a) - (R₀ - cylRho b) = -(cylRho a - cylRho b) by ring, abs_neg]
      exact h1.trans (h2.symm ▸ hlip_rho a b)
  have hg_le : ∀ z : E3, max (0 : ℝ) (R₀ - cylRho z) ≤ R₀ := fun z =>
    max_le hR₀.le (by linarith [cylRho_nonneg z])
  have hmain : ∀ a b : E3, cylRho a ≤ R₀ → ‖vBore R₀ a - vBore R₀ b‖ ≤ (2 * R₀) * ‖a - b‖ := by
    intro a b ha
    let ga := max (0 : ℝ) (R₀ - cylRho a)
    let gb := max (0 : ℝ) (R₀ - cylRho b)
    have hsplit : vBore R₀ a - vBore R₀ b = (ga - gb) • projXY a + gb • (projXY a - projXY b) := by
      simp only [vBore, ga, gb, sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(ga - gb) • projXY a‖ ≤ R₀ * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_projXY]
      exact (mul_le_mul (hlip_g a b) ha (cylRho_nonneg a) (norm_nonneg _)).trans (by rw [mul_comm])
    have h2 : ‖gb • (projXY a - projXY b)‖ ≤ R₀ * ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), ← map_sub]
      exact mul_le_mul (hg_le b) (norm_projXY_le (a - b)) (norm_nonneg _) hR₀.le
    linarith [norm_add_le ((ga - gb) • projXY a) (gb • (projXY a - projXY b))]
  by_cases hx : cylRho x ≤ R₀
  · exact hmain x y hx
  · by_cases hy : cylRho y ≤ R₀
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hmain y x hy
    · have hgx : max (0 : ℝ) (R₀ - cylRho x) = 0 := max_eq_left (by linarith)
      have hgy : max (0 : ℝ) (R₀ - cylRho y) = 0 := max_eq_left (by linarith)
      simp [vBore, hgx, hgy]; positivity

private lemma isLinearGrowthLip_vBore {R₀ : ℝ} (hR₀ : 0 < R₀) : IsLinearGrowthLip (vBore R₀) := by
  have hLip := lipschitzWith_vBore hR₀
  have hbd : ∀ x : E3, ‖vBore R₀ x‖ ≤ R₀ ^ 2 := fun x => by
    unfold vBore
    by_cases hx : cylRho x ≤ R₀
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), norm_projXY]
      have h1 : max (0 : ℝ) (R₀ - cylRho x) ≤ R₀ := max_le hR₀.le (by linarith [cylRho_nonneg x])
      nlinarith [cylRho_nonneg x, le_max_left (0 : ℝ) (R₀ - cylRho x)]
    · have h0 : max (0 : ℝ) (R₀ - cylRho x) = 0 := max_eq_left (by linarith)
      rw [h0, zero_smul, norm_zero]; positivity
  let C := max (R₀ ^ 2) (2 * R₀)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * R₀) (le_max_right _ _)
  exact ⟨fun _ _ => ⟨⟨2 * R₀, by positivity⟩, hLip.lipschitzOnWith⟩,
    C, 1, hC, zero_lt_one, ae_of_all _ fun x _ =>
      ⟨(hbd x).trans (by nlinarith [norm_nonneg x, le_max_left (R₀ ^ 2) (2 * R₀)]),
       (norm_fderiv_le_of_lipschitzOn (R := ‖x‖ + 1) hLip.lipschitzOnWith (lt_add_one ‖x‖)).trans
         (le_max_right _ _)⟩⟩

private lemma frobInner_maxwell_vBore_pos {μ₀ R₀ : ℝ} (hμ : 0 < μ₀) {x : E3}
    (hρ_pos : 0 < cylRho x) (hρ_lt : cylRho x < R₀)
    {B : E3} (hBρ : vecRho B x = 0) (hBz : B 2 = 0) :
    frobInner (maxwellTensor μ₀ B) (symGrad (vBore R₀) x) =
      (cylRho x / (2 * μ₀)) * vecPhi B x ^ 2 := by
  have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hopen : IsOpen {y : E3 | 0 < cylRho y ∧ cylRho y < R₀} :=
    (isOpen_lt continuous_const continuous_cylRho).inter (isOpen_lt continuous_cylRho continuous_const)
  have hloc : vBore R₀ =ᶠ[𝓝 x] fun y => (R₀ - cylRho y) • projXY y := by
    filter_upwards [hopen.mem_nhds ⟨hρ_pos, hρ_lt⟩] with y hy
    simp [vBore, max_eq_right (by linarith [hy.2] : (0 : ℝ) ≤ R₀ - cylRho y)]
  have hfd_r2 : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have hsum : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2)
        ((2 • x 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (2 • x 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := h0.add h1
    have hL : (2 • x 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 • x 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) =
        (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
      ext w; simp
    rw [hL] at hsum; exact hsum
  have hfd_rho : HasFDerivAt cylRho
      ((1 / cylRho x) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
    have hsqrt := hfd_r2.sqrt (by linarith [sq_pos_of_pos hρ_pos])
    have hL : (1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) •
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) =
        (1 / cylRho x) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) := by
      ext w
      change (1 / (2 * cylRho x)) * ((2 * x 0) * w 0 + (2 * x 1) * w 1) =
        (1 / cylRho x) * (x 0 * w 0 + x 1 * w 1)
      field_simp [hρ_pos.ne']
    rw [hL] at hsqrt; exact hsqrt
  have hfd_g : HasFDerivAt (fun y => (R₀ - cylRho y) • projXY y)
      ((R₀ - cylRho x) • projXY +
        ((-(1 / cylRho x)) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (projXY x)) x := by
    have hsub := (hasFDerivAt_const R₀ x).sub hfd_rho
    have hL : (0 : E3 →L[ℝ] ℝ) - (1 / cylRho x) •
        ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) =
        (-(1 / cylRho x)) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) := by
      ext w; simp; ring
    rw [hL] at hsub
    exact hsub.smul (projXY.hasFDerivAt (x := x))
  have hfd_eq : fderiv ℝ (vBore R₀) x =
      (R₀ - cylRho x) • projXY +
        ((-(1 / cylRho x)) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (projXY x) := by
    rw [hloc.fderiv_eq, hfd_g.fderiv]
  -- From `vecRho B x = 0`, we get `B 0 * x 0 + B 1 * x 1 = 0`!
  have hBorth : B 0 * x 0 + B 1 * x 1 = 0 := by
    unfold vecRho eRho at hBρ
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hBρ
    have : (B 0 * x 0 + B 1 * x 1) / cylRho x = 0 := by
      have h1 : x 0 / cylRho x * B 0 + x 1 / cylRho x * B 1 + 0 * B 2 = 0 := hBρ
      linarith [show x 0 / cylRho x * B 0 + x 1 / cylRho x * B 1 + 0 * B 2 =
        (B 0 * x 0 + B 1 * x 1) / cylRho x by ring]
    exact (div_eq_zero_iff.mp this).resolve_right hρ_pos.ne'
  have hBsq : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hBz]
  have hBφ_sq : vecPhi B x ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
    unfold vecPhi ePhi
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    norm_num
    have h1 : (-x 1 / cylRho x * B 0 + x 0 / cylRho x * B 1) ^ 2 =
        ((-x 1 * B 0 + x 0 * B 1) ^ 2) / cylRho x ^ 2 := by ring
    rw [h1]
    have hlag : (-x 1 * B 0 + x 0 * B 1) ^ 2 + (B 0 * x 0 + B 1 * x 1) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2) * (B 0 ^ 2 + B 1 ^ 2) := by ring
    rw [hBorth, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hlag
    rw [hlag, ← hρ2]
    field_simp [hρ_pos.ne']
  rw [hBφ_sq]
  unfold frobInner maxwellTensor symGrad
  simp only [Matrix.of_apply, hfd_eq, hBsq, hBz, Fin.sum_univ_three]
  simp [projXY, EuclideanSpace.single]
  have hkey : (x 0 * B 0 + x 1 * B 1) ^ 2 = 0 := by
    rw [show x 0 * B 0 + x 1 * B 1 = B 0 * x 0 + B 1 * x 1 by ring, hBorth]; norm_num
  field_simp [hμ.ne', hρ_pos.ne']
  nlinarith [hρ2, hkey]

/-- **Bore-vanishing lemma for Corollary 1(a):**
For any static equilibrium with `Ωs ⊆ {ρ ≥ R₀}` (`R₀ > 0`), `p = 0`, and purely toroidal field
(`B_ρ = B_z = 0` a.e. on `ℝ³`), Lemma 1 tested against `vBore R₀` forces `B_φ = 0` a.e. on the
clear bore `cylBore R₀ = {ρ < R₀}`! -/
theorem toroidal_bore_vanishing {μ₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x})
    (hBρ : ∀ᵐ x ∂volume, vecRho (B x) x = 0)
    (hBz : ∀ᵐ x ∂volume, B x 2 = 0) :
    ∀ᵐ x ∂(volume.restrict (cylBore R₀)), vecPhi (B x) x = 0 := by
  have hcut := h.linearGrowthLip_test (isLinearGrowthLip_vBore hR₀)
  have hμ := h.hμ₀
  have hzeroR : volume {x : E3 | cylRho x = R₀} = 0 := measure_cylSphere_zero hR₀
  have haxis : ∀ᵐ x ∂(volume : Measure E3), 0 < cylRho x := by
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
    exact measure_mono_null (fun x hx => le_antisymm (le_of_not_gt hx) (cylRho_nonneg x)) h0
  have hp0 : ∫ x, (0 : ℝ) * divV (vBore R₀) x = 0 := by simp
  have hf0 : ∫ x, inner ℝ (0 : E3) (vBore R₀ x) = 0 := by simp
  rw [hp0, add_zero, hf0, add_zero] at hcut
  -- On `{R₀ < cylRho x}` (open), `vBore R₀` vanishes locally, so `symGrad (vBore R₀) = 0`
  have hsym_ext : ∀ x : E3, R₀ < cylRho x → symGrad (vBore R₀) x = 0 := fun x hx => by
    have hopen : IsOpen {y : E3 | R₀ < cylRho y} := isOpen_lt continuous_const continuous_cylRho
    have hloc : vBore R₀ =ᶠ[𝓝 x] fun _ => (0 : E3) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [vBore, max_eq_left (by linarith : R₀ - cylRho y ≤ 0)]
    have hfd : fderiv ℝ (vBore R₀) x = 0 := by rw [hloc.fderiv_eq]; exact fderiv_const_apply (0 : E3)
    ext i j; simp [symGrad, hfd]
  have hσ_zero : ∫ x in Ωs, frobInner (σ x) (symGrad (vBore R₀) x) = 0 := by
    have hae : (fun x => frobInner (σ x) (symGrad (vBore R₀) x)) =ᵐ[volume.restrict Ωs]
        fun _ => (0 : ℝ) := by
      have hne : ∀ᵐ x ∂(volume : Measure E3), cylRho x ≠ R₀ := by rw [ae_iff]; simpa using hzeroR
      filter_upwards [ae_restrict_mem h.hΩ_meas, ae_restrict_of_ae hne] with x hxΩ hneR
      rw [hsym_ext x (lt_of_le_of_ne (hbore hxΩ) (Ne.symm hneR))]
      simp [frobInner]
    rw [integral_congr_ae hae, integral_zero]
  rw [hσ_zero] at hcut
  -- Rewrite the global Maxwell integral as a set integral on `cylBore R₀`
  have hbore_meas : MeasurableSet (cylBore R₀) :=
    (isOpen_lt continuous_cylRho continuous_const).measurableSet
  have hTM_eq : ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vBore R₀) x) =
      ∫ x in cylBore R₀, (cylRho x / (2 * μ₀)) * vecPhi (B x) x ^ 2 := by
    rw [← integral_indicator hbore_meas]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure E3), cylRho x ≠ R₀ := by rw [ae_iff]; simpa using hzeroR
    filter_upwards [haxis, hne, hBρ, hBz] with x hx_pos hneR h1 h2
    by_cases hxB : x ∈ cylBore R₀
    · rw [Set.indicator_of_mem hxB]
      exact frobInner_maxwell_vBore_pos hμ hx_pos hxB h1 h2
    · rw [Set.indicator_of_notMem hxB]
      have hgt : R₀ < cylRho x := lt_of_le_of_ne (le_of_not_gt hxB) (Ne.symm hneR)
      rw [hsym_ext x hgt]; simp [frobInner]
  have hint_zero : ∫ x in cylBore R₀, (cylRho x / (2 * μ₀)) * vecPhi (B x) x ^ 2 = 0 := by
    linarith [hcut, hTM_eq]
  -- Integrability of the non-negative integrand on `cylBore R₀`
  have hint : IntegrableOn (fun x => (cylRho x / (2 * μ₀)) * vecPhi (B x) x ^ 2) (cylBore R₀) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hmφ : AEStronglyMeasurable (fun x => vecPhi (B x) x) volume :=
      continuous_inner.comp_aestronglyMeasurable
        (h.hB_L2.aestronglyMeasurable.prodMk measurable_ePhi.aestronglyMeasurable)
    have hm : AEStronglyMeasurable (fun x => (cylRho x / (2 * μ₀)) * vecPhi (B x) x ^ 2)
        (volume.restrict (cylBore R₀)) :=
      (((continuous_cylRho.measurable.div_const (2 * μ₀)).aestronglyMeasurable).mul
        (hmφ.pow 2)).restrict
    refine ((hsq.const_mul (R₀ / (2 * μ₀))).integrableOn).mono' hm ?_
    filter_upwards [ae_restrict_mem hbore_meas] with x hxB
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [cylRho_nonneg x])]
    have hφ_le : vecPhi (B x) x ^ 2 ≤ ‖B x‖ ^ 2 := by
      by_cases hρ0 : cylRho x = 0
      · have h0 : ePhi x = 0 := by ext i; fin_cases i <;> simp [ePhi, hρ0]
        simp [vecPhi, h0]
      · have hρp : 0 < cylRho x := lt_of_le_of_ne (cylRho_nonneg x) (Ne.symm hρ0)
        have hcs : |vecPhi (B x) x| ≤ ‖B x‖ * ‖ePhi x‖ := abs_real_inner_le_norm (B x) (ePhi x)
        rw [norm_ePhi hρp, mul_one] at hcs
        nlinarith [sq_abs (vecPhi (B x) x), abs_nonneg (vecPhi (B x) x), norm_nonneg (B x)]
    have h1 : cylRho x / (2 * μ₀) ≤ R₀ / (2 * μ₀) :=
      div_le_div_of_nonneg_right hxB.le (by positivity)
    exact mul_le_mul h1 hφ_le (sq_nonneg _) (by positivity)
  have hae_prod : (fun x => (cylRho x / (2 * μ₀)) * vecPhi (B x) x ^ 2) =ᵐ[volume.restrict (cylBore R₀)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => by positivity [cylRho_nonneg x]) hint).mp hint_zero
  filter_upwards [ae_restrict_of_ae haxis, hae_prod] with x hx_pos hprod
  have hcoeff : 0 < cylRho x / (2 * μ₀) := by positivity
  have hsq0 : vecPhi (B x) x ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hcoeff.ne'
  exact sq_eq_zero_iff.mp hsq0

/-- **Corollary 1(a) (Tokamak Pure-Toroidal Wedging–Bursting Ceiling, Eq. 3.10):**
For any static equilibrium (H1)–(H3) with hollow central bore `Ωs ⊆ {ρ ≥ R₀}` (`R₀ > 0`),
`p = 0`, purely toroidal field (`B_ρ = B_z = 0` a.e. on `ℝ³`), and every `λ ≥ 0`
(`B_φ = 0` a.e. on `{ρ < R₀}` is proved internally by `toroidal_bore_vanishing`):
1. Under Tresca yield `σY(x)`:
   `∫_{ρ > R₀} (1/ρ² + λ) B_φ² / μ₀ dV ≤ ∫_{Ωs} max(1/ρ² + λ, 2λ) σY(x) dV`.
2. Under von Mises yield `σY(x)`:
   `∫_{ρ > R₀} (1/ρ² + λ) B_φ² / μ₀ dV ≤ ∫_{Ωs} 2 √(λ² + 1/(3 ρ⁴)) σY(x) dV`. -/
theorem cor_1a_toroidal_bound {μ₀ R₀ lam : ℝ} (hR₀ : 0 < R₀) (hlam : 0 ≤ lam)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {σY : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x})
    (hBρ : ∀ᵐ x ∂volume, vecRho (B x) x = 0)
    (hBz : ∀ᵐ x ∂volume, B x 2 = 0)
    (hσY_int_tr : IntegrableOn (fun x => max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY x) Ωs volume)
    (hσY_int_vm : IntegrableOn (fun x => 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY x) Ωs volume) :
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) (σY x)) →
      ∫ x in cylExt R₀, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) ≤
        ∫ x in Ωs, max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY x) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) (σY x)) →
      ∫ x in cylExt R₀, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) ≤
        ∫ x in Ωs, 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY x) := by
  have hBφ_bore : ∀ᵐ x ∂(volume.restrict (cylBore R₀)), vecPhi (B x) x = 0 :=
    toroidal_bore_vanishing hR₀ h hbore hBρ hBz
  have hid := thm_2_unified_identity (lam := lam) hR₀ h hbore
  have hμ := h.hμ₀
  have hbore_zero : ∫ x in cylBore R₀,
      ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2 - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀ = 0 := by
    have hae : (fun x => ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2 -
        lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀) =ᵐ[volume.restrict (cylBore R₀)]
        fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hBρ, ae_restrict_of_ae hBz, hBφ_bore] with x h1 h2 h3
      simp [h1, h2, h3]
    rw [integral_congr_ae hae, integral_zero]
  have hp_zero : ∫ x in cylBore R₀, 2 * (0 : ℝ) / R₀ ^ 2 = 0 := by simp
  have hext_eq : ∫ x in cylExt R₀,
      ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
        + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2
        - 2 * lam * B x 2 ^ 2) / μ₀ =
      ∫ x in cylExt R₀, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hBρ, ae_restrict_of_ae hBz] with x h1 h2
    simp only [h1, h2, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero]
    ring
  rw [hext_eq, hbore_zero, hp_zero, sub_zero, sub_zero] at hid
  -- Prove `stressI σ lam` is integrable on `Ωs` via `norm_integral_le_of_norm_le`!
  have hstress_bound : ∀ (f : E3 → ℝ), IntegrableOn f Ωs volume →
      (∀ᵐ x ∂(volume.restrict Ωs), |stressI σ lam x| ≤ f x) →
      ∫ x in cylExt R₀, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) ≤ ∫ x in Ωs, f x := by
    intro f hf_int hpt
    rw [hid]
    have hnorm_le := norm_integral_le_of_norm_le hf_int (hpt.mono fun x hx => by
      rwa [Real.norm_eq_abs])
    rw [Real.norm_eq_abs] at hnorm_le
    exact (le_abs_self _).trans hnorm_le
  constructor
  · intro hT
    refine hstress_bound _ hσY_int_tr ?_
    filter_upwards [ae_restrict_mem h.hΩ_meas, hT] with x hxΩ hTx
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hR₀ (hbore hxΩ)
    exact (thm_2_pointwise_stress_bounds hlam hρ_pos).1 hTx
  · intro hVM
    refine hstress_bound _ hσY_int_vm ?_
    filter_upwards [ae_restrict_mem h.hΩ_meas, hVM] with x hxΩ hVMx
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hR₀ (hbore hxΩ)
    exact (thm_2_pointwise_stress_bounds hlam hρ_pos).2 hVMx

/-! ## Corollary 1(b), Eq. (3.11): Finite-Solenoid `λ ≥ 0` Inequality -/

/-- Exact 3D cylindrical annular integral of any continuous radial function `f(ρ)`:
`∫_{R_in ≤ ρ ≤ R_out, |z| ≤ L/2} f(ρ) dV = 2π L ∫_{R_in}^{R_out} f(r) r dr`. -/
theorem integral_cylAnnulus_radial {R_in R_out L : ℝ} (hRin : 0 < R_in)
    (hRout : R_in ≤ R_out) (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R_in R_out)) :
    ∫ x in cylAnnulus R_in R_out L, f (cylRho x) =
      2 * Real.pi * L * ∫ r in R_in..R_out, f r * r := by
  let A2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | R_in ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R_out ^ 2}
  let Iz : Set ℝ := Set.Icc (-L / 2) (L / 2)
  have hA2_meas : MeasurableSet A2 :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet.inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hpre : e3ToZCyl ⁻¹' (Iz ×ˢ A2) = cylAnnulus R_in R_out L := by
    ext x
    simp only [mem_preimage, mem_prod, Iz, A2, cylAnnulus, mem_Icc, mem_setOf_eq, e3ToZCyl_apply, abs_le]
    have hρ2 := cylRho_sq x
    have hρ0 := cylRho_nonneg x
    have hRout0 : 0 ≤ R_out := le_trans hRin.le hRout
    constructor
    · rintro ⟨⟨hz1, hz2⟩, h1, h2⟩; refine ⟨?_, ?_, ⟨by linarith, by linarith⟩⟩ <;> nlinarith
    · rintro ⟨h1, h2, hz1, hz2⟩; exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  have h3d : ∫ x in cylAnnulus R_in R_out L, f (cylRho x) =
      ∫ q in Iz ×ˢ A2, f (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) ∂(volume.prod (volume.prod volume)) := by
    rw [← hpre]
    have hcomp := volume_preserving_e3ToZCyl.setIntegral_preimage_emb e3ToZCyl.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => f (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2))) (Iz ×ˢ A2)
    rw [← hcomp]
    refine setIntegral_congr_fun (measurableSet_preimage e3ToZCyl.measurable
      (measurableSet_Icc.prod hA2_meas)) fun x _ => ?_
    simp [e3ToZCyl_apply, cylRho]
  rw [h3d]
  have hprod : ∫ q in Iz ×ˢ A2, f (Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) ∂(volume.prod (volume.prod volume)) =
      (∫ _z in Iz, (1 : ℝ)) * (∫ p in A2, f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) := by
    have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume.prod volume : Measure (ℝ × ℝ)))
      (f := fun _ : ℝ => (1 : ℝ))
      (g := fun p : ℝ × ℝ => f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) Iz A2
    simpa only [one_mul, Measure.volume_eq_prod] using h1
  rw [hprod]
  have hIz : ∫ _z in Iz, (1 : ℝ) = L := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp; ring
  have hA2 : ∫ p in A2, f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = 2 * Real.pi * ∫ r in R_in..R_out, f r * r := by
    rw [← integral_indicator hA2_meas, ← integral_comp_polarCoord_symm]
    have hcongr : ∫ q in polarCoord.target,
        q.1 • A2.indicator (fun p : ℝ × ℝ => f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) (polarCoord.symm q) =
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.Icc R_in R_out).indicator (fun r : ℝ => f r * r) q.1 * (fun _ : ℝ => (1 : ℝ)) q.2 := by
      rw [polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      have hq1_pos : 0 < q.1 := hq.1
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      have hsc : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have h1 := Real.cos_sq_add_sin_sq q.2; nlinarith
      by_cases hmem : q.1 ∈ Set.Icc R_in R_out
      · have hA : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∈ A2 := by
          simp only [A2, mem_setOf_eq, hsc]; exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
        simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hmem, hsc, Real.sqrt_sq hq1_pos.le]
        ring
      · have hnotA : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∉ A2 := by
          simp only [A2, mem_setOf_eq, hsc]
          intro ⟨h1, h2⟩
          exact hmem ⟨by nlinarith [hRin], by nlinarith [le_trans hRin.le hRout]⟩
        simp [Set.indicator_of_notMem hnotA, Set.indicator_of_notMem hmem]
    rw [hcongr]
    have hprod2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := (Set.Icc R_in R_out).indicator (fun r : ℝ => f r * r))
      (g := fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    rw [Measure.volume_eq_prod, hprod2]
    have hθ : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; simp; ring
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc R_in R_out = Set.Icc R_in R_out :=
      Set.inter_eq_right.mpr fun r hr => lt_of_lt_of_le hRin hr.1
    rw [setIntegral_indicator measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hRout, hθ]
    ring
  rw [hIz, hA2]; ring

/-- **Corollary 1(b), Eq. (3.11) (Finite-Solenoid Joint Radial–Axial Ceiling):**
For any poloidal finite solenoid (`B_φ = 0`, `p = 0`, `Ωs ⊆ {R_in ≤ ρ ≤ α R_in, |z| ≤ L/2}`,
`R_in > 0`, `α > 1`, `L > 0`, uniform Tresca yield `σY ≥ 0`) and any `λ ≥ 0`,
`(1 + 2 λ R_in²) * (1/L) ∫_{ρ < R_in} (B_z² / (2 μ₀)) / (π R_in²) dV
  - (λ / (2π L)) ∫_{ℝ³} (B_ρ² / μ₀) dV
  ≤ σY ∫_1^α max(1/u² + λ R_in², 2 λ R_in²) u du`. -/
theorem cor_1b_finite_solenoid_lambda {μ₀ R_in α L σY lam : ℝ}
    (hRin : 0 < R_in) (hα : 1 < α) (hL : 0 < L) (hσY : 0 ≤ σY) (hlam : 0 ≤ lam)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in (α * R_in) L)
    (hBφ : ∀ᵐ x ∂volume, vecPhi (B x) x = 0)
    (hT : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) :
    (1 + 2 * lam * R_in ^ 2) * ((1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))
      - (lam / (2 * Real.pi * L)) * (∫ x, vecRho (B x) x ^ 2 / μ₀) ≤
      σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
  have hRout : R_in ≤ α * R_in := by nlinarith
  have hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x} := fun x hx => (hΩ_sub hx).1
  have hid := thm_2_unified_identity (lam := lam) hRin h hbore
  have hμ := h.hμ₀
  have hpi := Real.pi_pos
  have hzero := measure_cylSphere_zero hRin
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
  -- Upper bound `-∫_{Ωs} stressI σ lam ≤ ∫_{cylAnnulus} max(1/ρ² + lam, 2 lam) σY dV`
  let f : ℝ → ℝ := fun r => max (1 / r ^ 2 + lam) (2 * lam) * σY
  have hf_cont : ContinuousOn f (Set.Icc R_in (α * R_in)) := by
    have h1 : ContinuousOn (fun r : ℝ => 1 / r ^ 2 + lam) (Set.Icc R_in (α * R_in)) :=
      (continuousOn_const.div (continuousOn_pow 2) fun r hr => by
        have : 0 < r := lt_of_lt_of_le hRin hr.1; positivity).add continuousOn_const
    exact (h1.sup continuousOn_const).mul continuousOn_const
  have hann_meas : MeasurableSet (cylAnnulus R_in (α * R_in) L) := by
    have hz : Continuous (fun x : E3 => |x 2|) :=
      continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have heq : cylAnnulus R_in (α * R_in) L =
        ({x : E3 | R_in ≤ cylRho x} ∩ {x : E3 | cylRho x ≤ α * R_in}) ∩ {x : E3 | |x 2| ≤ L / 2} := by
      ext x; simp [cylAnnulus, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const hcont_rho).measurableSet.inter
      (isClosed_le hcont_rho continuous_const).measurableSet).inter
      (isClosed_le hz continuous_const).measurableSet
  have hann_fin : volume (cylAnnulus R_in (α * R_in) L) < ⊤ := by
    have hsub : cylAnnulus R_in (α * R_in) L ⊆ Metric.closedBall (0 : E3) (α * R_in + L / 2) := by
      intro x ⟨_, hρ, hz⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 ≤ (α * R_in + L / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ (α * R_in) ^ 2 := by rw [← cylRho_sq]; nlinarith [cylRho_nonneg x]
        have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
        nlinarith [le_trans hRin.le hRout]
      exact le_of_sq_le_sq hsq (by linarith [le_trans hRin.le hRout])
    exact lt_of_le_of_lt (measure_mono hsub) (measure_closedBall_lt_top (x := (0 : E3)))
  have hf_int_ann : IntegrableOn (fun x => f (cylRho x)) (cylAnnulus R_in (α * R_in) L) volume := by
    have hbd : ContinuousOn (fun x => f (cylRho x)) (cylAnnulus R_in (α * R_in) L) :=
      hf_cont.comp hcont_rho.continuousOn fun x hx => ⟨hx.1, hx.2.1⟩
    refine (integrableOn_const (C := max (1 / R_in ^ 2 + lam) (2 * lam) * σY) (hs := hann_fin.ne)).mono'
      (hbd.aestronglyMeasurable hann_meas) ?_
    filter_upwards [ae_restrict_mem hann_meas] with x hx
    have hρ_pos : 0 < cylRho x := lt_of_lt_of_le hRin hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) hσY)]
    refine mul_le_mul_of_nonneg_right ?_ hσY
    have hinv : 1 / cylRho x ^ 2 ≤ 1 / R_in ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hRin) (sq_le_sq' (by linarith) hx.1)
    exact max_le_max_right _ (by linarith)
  have hRHS_bd : -(∫ x in Ωs, stressI σ lam x) ≤
      2 * Real.pi * L * σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
    have h1 : -(∫ x in Ωs, stressI σ lam x) ≤ ∫ x in Ωs, f (cylRho x) := by
      have hnorm := norm_integral_le_of_norm_le (hf_int_ann.mono_set hΩ_sub) (by
        filter_upwards [ae_restrict_mem h.hΩ_meas, hT] with x hxΩ hTx
        rw [Real.norm_eq_abs]
        exact (thm_2_pointwise_stress_bounds hlam (lt_of_lt_of_le hRin (hbore hxΩ))).1 hTx)
      rw [Real.norm_eq_abs] at hnorm
      exact (neg_le_abs _).trans hnorm
    have h2 : ∫ x in Ωs, f (cylRho x) ≤ ∫ x in cylAnnulus R_in (α * R_in) L, f (cylRho x) :=
      setIntegral_mono_set hf_int_ann
        (ae_of_all _ fun x => mul_nonneg (le_trans (by positivity) (le_max_right _ _)) hσY)
        (Eventually.of_forall hΩ_sub)
    rw [integral_cylAnnulus_radial hRin hRout hL.le hf_cont] at h2
    -- Change of variable `r = R_in * u` in `∫_{R_in}^{α R_in} f(r) r dr`
    have hsub : ∫ r in R_in..(α * R_in), f r * r =
        σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
      have hsc := intervalIntegral.integral_comp_mul_left
        (fun r : ℝ => f r * r) hRin.ne' (a := (1 : ℝ)) (b := α)
      simp only [mul_one, mul_comm R_in α, smul_eq_mul] at hsc
      have hsc' : ∫ r in R_in..(α * R_in), f r * r = R_in * ∫ u in (1 : ℝ)..α, f (R_in * u) * (R_in * u) := by
        have h1 := congrArg (fun t => R_in * t) hsc
        rw [← mul_assoc, mul_inv_cancel₀ hRin.ne', one_mul] at h1
        exact h1.symm
      rw [hsc', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hα.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      dsimp only [f]
      have hmax : R_in ^ 2 * max (1 / (R_in * u) ^ 2 + lam) (2 * lam) =
          max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) := by
        rw [mul_max_of_nonneg _ _ (sq_nonneg R_in)]
        congr 1 <;> field_simp [hRin.ne', hu_pos.ne']
      calc R_in * (max (1 / (R_in * u) ^ 2 + lam) (2 * lam) * σY * (R_in * u))
          = σY * (R_in ^ 2 * max (1 / (R_in * u) ^ 2 + lam) (2 * lam) * u) := by ring
        _ = σY * (max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u) := by rw [hmax]
    calc -(∫ x in Ωs, stressI σ lam x) ≤ 2 * Real.pi * L * ∫ r in R_in..(α * R_in), f r * r := h1.trans h2
      _ = 2 * Real.pi * L * σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
          rw [hsub]; ring
  -- Lower bound `-LHS_thm2` by dropping `2 λ B_z² / μ₀ ≥ 0` and `B_ρ² / (μ₀ ρ²) ≥ 0` on `cylExt R_in`!
  have hBρ_int : Integrable (fun x => vecRho (B x) x ^ 2 / μ₀) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    have hmρ : AEStronglyMeasurable (fun x => vecRho (B x) x) volume :=
      continuous_inner.comp_aestronglyMeasurable
        (h.hB_L2.aestronglyMeasurable.prodMk measurable_eRho.aestronglyMeasurable)
    refine (hsq.div_const μ₀).mono'
      (((hmρ.pow 2).mul aestronglyMeasurable_const).congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have heρ_le : ‖eRho x‖ ≤ 1 := by
      by_cases hx0 : cylRho x = 0
      · have h0 : eRho x = 0 := by ext i; fin_cases i <;> simp [eRho, hx0]
        rw [h0, norm_zero]; exact zero_le_one
      · exact (norm_eRho (lt_of_le_of_ne (cylRho_nonneg x) (Ne.symm hx0))).le
    have hcs := abs_real_inner_le_norm (B x) (eRho x)
    have hle : |vecRho (B x) x| ≤ ‖B x‖ := hcs.trans (mul_le_of_le_one_right (norm_nonneg _) heρ_le)
    exact div_le_div_of_nonneg_right (by nlinarith [sq_abs (vecRho (B x) x), abs_nonneg (vecRho (B x) x), norm_nonneg (B x)]) hμ.le
  have hB2_bore_int : IntegrableOn (fun x => B x 2 ^ 2 / μ₀) (cylBore R_in) volume := by
    have hsq := integrable_norm_sq_of_memLp h.hB_L2
    refine (hsq.div_const μ₀).integrableOn.mono'
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable
        h.hB_L2.aestronglyMeasurable).pow 2).mul aestronglyMeasurable_const |>.congr
        (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)).restrict (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |B x 2| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) 2
    exact div_le_div_of_nonneg_right (by nlinarith [sq_abs (B x 2), abs_nonneg (B x 2), norm_nonneg (B x)]) hμ.le
  have hBρ_split : ∫ x, vecRho (B x) x ^ 2 / μ₀ =
      (∫ x in cylBore R_in, vecRho (B x) x ^ 2 / μ₀) + (∫ x in cylExt R_in, vecRho (B x) x ^ 2 / μ₀) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hpart_ae,
      setIntegral_union hdisj hext_meas hBρ_int.integrableOn hBρ_int.integrableOn]
  -- Pointwise lower bound on negated `hid`
  have hp0 : ∫ x in cylBore R_in, 2 * (0 : ℝ) / R_in ^ 2 = 0 := by simp
  rw [hp0, sub_zero] at hid
  have hext_le : ∫ x in cylExt R_in,
      ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
        + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2) / μ₀ ≤
      lam * ∫ x in cylExt R_in, vecRho (B x) x ^ 2 / μ₀ := by
    rw [← integral_const_mul]
    have hext_int : IntegrableOn (fun x => ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
        + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2) / μ₀) (cylExt R_in) volume := by
      have hsq := integrable_norm_sq_of_memLp h.hB_L2
      have hmρ : AEStronglyMeasurable (fun x => vecRho (B x) x) volume :=
        continuous_inner.comp_aestronglyMeasurable
          (h.hB_L2.aestronglyMeasurable.prodMk measurable_eRho.aestronglyMeasurable)
      have hmφ : AEStronglyMeasurable (fun x => vecPhi (B x) x) volume :=
        continuous_inner.comp_aestronglyMeasurable
          (h.hB_L2.aestronglyMeasurable.prodMk measurable_ePhi.aestronglyMeasurable)
      have hm2 : AEStronglyMeasurable (fun x => B x 2) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable h.hB_L2.aestronglyMeasurable
      have hinv_m : Measurable (fun x : E3 => 1 / cylRho x ^ 2) :=
        measurable_const.div (hcont_rho.measurable.pow_const 2)
      have hm : AEStronglyMeasurable (fun x => ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2) / μ₀) (volume.restrict (cylExt R_in)) :=
        ((((((hinv_m.aestronglyMeasurable.add aestronglyMeasurable_const).mul (hmφ.pow 2)).add
          ((aestronglyMeasurable_const.sub hinv_m.aestronglyMeasurable).mul (hmρ.pow 2))).sub
          (aestronglyMeasurable_const.mul (hm2.pow 2))).mul aestronglyMeasurable_const).congr
          (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)).restrict
      refine ((hsq.const_mul ((2 / R_in ^ 2 + 4 * lam) / μ₀)).integrableOn).mono' hm ?_
      filter_upwards [ae_restrict_mem hext_meas] with x hx
      have hρ_pos : 0 < cylRho x := lt_trans hRin hx
      have hinv_le : 1 / cylRho x ^ 2 ≤ 1 / R_in ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hRin) (sq_le_sq' (by linarith) hx.le)
      have hφ_le : vecPhi (B x) x ^ 2 ≤ ‖B x‖ ^ 2 := by
        have hcs : |vecPhi (B x) x| ≤ ‖B x‖ * ‖ePhi x‖ := abs_real_inner_le_norm (B x) (ePhi x)
        rw [norm_ePhi hρ_pos, mul_one] at hcs
        nlinarith [sq_abs (vecPhi (B x) x), abs_nonneg (vecPhi (B x) x), norm_nonneg (B x)]
      have hρ_le : vecRho (B x) x ^ 2 ≤ ‖B x‖ ^ 2 := by
        have hcs : |vecRho (B x) x| ≤ ‖B x‖ * ‖eRho x‖ := abs_real_inner_le_norm (B x) (eRho x)
        rw [norm_eRho hρ_pos, mul_one] at hcs
        nlinarith [sq_abs (vecRho (B x) x), abs_nonneg (vecRho (B x) x), norm_nonneg (B x)]
      have h2_le : B x 2 ^ 2 ≤ ‖B x‖ ^ 2 := by
        have h1 : |B x 2| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) 2
        nlinarith [sq_abs (B x 2), abs_nonneg (B x 2), norm_nonneg (B x)]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ]
      have hnum : |(1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2| ≤
          (2 / R_in ^ 2 + 4 * lam) * ‖B x‖ ^ 2 := by
        have h1 : |(1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2| ≤ (1 / R_in ^ 2 + lam) * ‖B x‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (by linarith) hφ_le (sq_nonneg _) (by positivity)
        have h2 : |(lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2| ≤ (1 / R_in ^ 2 + lam) * ‖B x‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (vecRho (B x) x))]
          have habs : |lam - 1 / cylRho x ^ 2| ≤ 1 / R_in ^ 2 + lam := by
            rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / cylRho x ^ 2 by positivity]
          exact mul_le_mul habs hρ_le (sq_nonneg _) (by positivity)
        have h3 : |2 * lam * B x 2 ^ 2| ≤ (2 * lam) * ‖B x‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left h2_le (by positivity)
        have htri := abs_add_le ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2)
          ((lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2)
        have hsub := abs_sub ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2) (2 * lam * B x 2 ^ 2)
        have hsum_eq : (1 / R_in ^ 2 + lam) * ‖B x‖ ^ 2 + (1 / R_in ^ 2 + lam) * ‖B x‖ ^ 2 +
            (2 * lam) * ‖B x‖ ^ 2 = (2 / R_in ^ 2 + 4 * lam) * ‖B x‖ ^ 2 := by ring
        linarith
      calc |(1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
            + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2| / μ₀
          ≤ ((2 / R_in ^ 2 + 4 * lam) * ‖B x‖ ^ 2) / μ₀ := div_le_div_of_nonneg_right hnum hμ.le
        _ = (2 / R_in ^ 2 + 4 * lam) / μ₀ * ‖B x‖ ^ 2 := by ring
    refine integral_mono_ae hext_int (hBρ_int.integrableOn.const_mul lam) ?_
    filter_upwards [ae_restrict_of_ae hBφ] with x hφ0
    rw [hφ0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    have h1 : 0 ≤ (1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 / μ₀ := by positivity
    have h2 : 0 ≤ 2 * lam * B x 2 ^ 2 / μ₀ := by positivity
    have hrew : ((lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 - 2 * lam * B x 2 ^ 2) / μ₀ =
        lam * (vecRho (B x) x ^ 2 / μ₀) - (1 / cylRho x ^ 2) * vecRho (B x) x ^ 2 / μ₀ -
        2 * lam * B x 2 ^ 2 / μ₀ := by ring
    linarith
  have hbore_eq : ∫ x in cylBore R_in,
      ((1 / R_in ^ 2 + 2 * lam) * B x 2 ^ 2 - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀ =
      (1 / R_in ^ 2 + 2 * lam) * (∫ x in cylBore R_in, B x 2 ^ 2 / μ₀) -
        lam * (∫ x in cylBore R_in, vecRho (B x) x ^ 2 / μ₀) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hB2_bore_int.const_mul _) (hBρ_int.integrableOn.const_mul lam)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hBφ] with x hφ0
    rw [hφ0, zero_pow (by norm_num : 2 ≠ 0), add_zero]; ring
  have hBρ_mul : lam * (∫ x, vecRho (B x) x ^ 2 / μ₀) =
      lam * (∫ x in cylBore R_in, vecRho (B x) x ^ 2 / μ₀) +
        lam * (∫ x in cylExt R_in, vecRho (B x) x ^ 2 / μ₀) := by
    rw [hBρ_split, mul_add]
  have hcomb : (1 / R_in ^ 2 + 2 * lam) * (∫ x in cylBore R_in, B x 2 ^ 2 / μ₀) -
      lam * (∫ x, vecRho (B x) x ^ 2 / μ₀) ≤
      2 * Real.pi * L * σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
    linarith [hid, hext_le, hbore_eq, hBρ_mul, hRHS_bd]
  have hB_scale : (1 / R_in ^ 2 + 2 * lam) * (∫ x in cylBore R_in, B x 2 ^ 2 / μ₀) =
      2 * Real.pi * L * ((1 + 2 * lam * R_in ^ 2) *
        ((1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))) := by
    have hconst : ∫ x in cylBore R_in, B x 2 ^ 2 / μ₀ =
        (2 * Real.pi * R_in ^ 2) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hbore_meas fun x _ => ?_
      field_simp [hμ.ne', hpi.ne', hRin.ne']
    rw [hconst]
    field_simp [hL.ne', hRin.ne']
  have hdiv_pos : 0 < 2 * Real.pi * L := by positivity
  rw [hB_scale] at hcomb
  have hdiv := (div_le_div_iff_of_pos_right hdiv_pos).mpr hcomb
  have hL_simp : (2 * Real.pi * L * ((1 + 2 * lam * R_in ^ 2) *
      ((1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))) -
      lam * ∫ x, vecRho (B x) x ^ 2 / μ₀) / (2 * Real.pi * L) =
      (1 + 2 * lam * R_in ^ 2) * ((1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) -
      (lam / (2 * Real.pi * L)) * ∫ x, vecRho (B x) x ^ 2 / μ₀ := by
    field_simp [hpi.ne', hL.ne']
  have hR_simp : (2 * Real.pi * L * σY *
      ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u) / (2 * Real.pi * L) =
      σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u := by
    field_simp [hpi.ne', hL.ne']
  linarith

/-! ## Theorem 1(b) Full Assembly: Pointwise Central-Field Ceiling (Eq. 3.6) -/

/-- **Theorem 1(b) (Pointwise Central-Field Ceiling, Eqs. 3.4 & 3.6):**
For any static equilibrium (H1)–(H3) with finite-length annular support
`Ωs ⊆ cylAnnulus R_in R_out L` (`0 < R_in ≤ R_out`, `L > 0`), poloidal exterior field
(`B_φ = 0` a.e. on `{ρ > R_in}`), non-negative pressure `p ≥ 0` a.e., and a current-free
central bore admitting the classical cylindrical harmonic Fourier–Bessel representation
(Weyl's lemma + azimuthal averaging + Plancherel + elimination of `K₀` + Fourier inversion;
Evans 2010 / Stein–Shakarchi 2003 / Watson 1944):
`∃ a : ℝ → ℝ` measurable with `a² W(|k| R_in) ∈ L¹(ℝ)`,
`(1/(2π)) ∫ a(k)² W(|k| R_in) dk ≤ ∫_{ρ < R_in} B_z² / (π R_in²) dV`, and
`B_z(0) = (1/(2π)) ∫ a(k) dk`,
we obtain:
1. The sharp Bessel central-field inequality (Eq. 3.4):
   `cCyl * R_in * B_z(0)² ≤ ∫_{ρ < R_in} B_z² / (π R_in²) dV`.
2. The pointwise central-field ceiling (Eq. 3.6) under uniform Tresca yield `σY ≥ 0`:
   `B_z(0)² / (2 μ₀) ≤ (1 / cCyl) * (L / R_in) * σY * ln(R_out / R_in)`.
3. The pointwise central-field ceiling (Eq. 3.6) under uniform von Mises yield `σY ≥ 0`:
   `B_z(0)² / (2 μ₀) ≤ (2 / (√3 * cCyl)) * (L / R_in) * σY * ln(R_out / R_in)`. -/
theorem thm_1b_pointwise_ceiling {μ₀ R_in R_out L σY : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hpoloidal : ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0)
    (hp_nn : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hFourierBessel : ∃ a : ℝ → ℝ,
      AEStronglyMeasurable a volume ∧
      Integrable (fun k : ℝ => a k ^ 2 * besselW (|k| * R_in)) volume ∧
      (1 / (2 * Real.pi)) * ∫ k : ℝ, a k ^ 2 * besselW (|k| * R_in) ≤
        ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2) ∧
      B 0 2 = (1 / (2 * Real.pi)) * ∫ k : ℝ, a k) :
    (cCyl * R_in * B 0 2 ^ 2 ≤ ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (1 / cCyl) * (L / R_in) * σY * Real.log (R_out / R_in)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (2 / (Real.sqrt 3 * cCyl)) * (L / R_in) * σY * Real.log (R_out / R_in)) := by
  obtain ⟨a, ha_meas, ha_L2W, hPlanch, hInv⟩ := hFourierBessel
  have hCS := (thm_1b_bessel_cauchy_schwarz hRin ha_meas ha_L2W).2
  rw [← hInv] at hCS
  have hBessel : cCyl * R_in * B 0 2 ^ 2 ≤ ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2) :=
    hCS.trans hPlanch
  have hμ := h.hμ₀
  have hc_pos : 0 < cCyl := cCyl_pos
  have hlog := thm_1a_cylindrical_log hRin hRout hL hσY h hΩ_sub hpoloidal
  have hbore_meas : MeasurableSet (cylBore R_in) :=
    (isOpen_lt continuous_cylRho continuous_const).measurableSet
  -- Drop `p ≥ 0` from the bore integral
  have hB_le_pB : (1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) ≤
      (1 / L) * ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hB2_int : IntegrableOn (fun x => (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) (cylBore R_in) volume := by
      have hsq := integrable_norm_sq_of_memLp h.hB_L2
      have hm2 : AEStronglyMeasurable (fun x => (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) volume :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable
          h.hB_L2.aestronglyMeasurable).pow 2).mul (aestronglyMeasurable_const (b := (2 * μ₀)⁻¹))).mul
          (aestronglyMeasurable_const (b := (Real.pi * R_in ^ 2)⁻¹)) |>.congr (ae_of_all _ fun x => by
            simp only [Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv]; rfl)
      refine ((hsq.div_const (2 * μ₀)).div_const (Real.pi * R_in ^ 2)).integrableOn.mono' hm2.restrict
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos])]
      have h1 : |B x 2| ≤ ‖B x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B x) 2
      have hsq_le : B x 2 ^ 2 ≤ ‖B x‖ ^ 2 := by
        nlinarith [sq_abs (B x 2), abs_nonneg (B x 2), norm_nonneg (B x)]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsq_le (by positivity))
        (by positivity [Real.pi_pos])
    have hp_int : IntegrableOn (fun x => p x / (Real.pi * R_in ^ 2)) (cylBore R_in) volume :=
      (h.hp_int.div_const (Real.pi * R_in ^ 2)).integrableOn
    have hsum_int : IntegrableOn (fun x => (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2))
        (cylBore R_in) volume :=
      (hp_int.add hB2_int).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
    refine integral_mono_ae hB2_int hsum_int ?_
    filter_upwards [ae_restrict_of_ae hp_nn] with x hpx
    exact div_le_div_of_nonneg_right (by linarith) (by positivity [Real.pi_pos])
  have hscale_B : (1 / (2 * μ₀ * L)) * ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2) =
      (1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hbore_meas fun x _ => ?_
    field_simp [hμ.ne', hL.ne', Real.pi_pos.ne', hRin.ne']
  have hB0_le_bore : (cCyl * R_in / L) * (B 0 2 ^ 2 / (2 * μ₀)) ≤
      (1 / L) * ∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hBessel (by positivity : (0 : ℝ) ≤ 1 / (2 * μ₀ * L))
    rw [hscale_B] at h1
    have h2 : (1 / (2 * μ₀ * L)) * (cCyl * R_in * B 0 2 ^ 2) =
        (cCyl * R_in / L) * (B 0 2 ^ 2 / (2 * μ₀)) := by
      field_simp [hμ.ne', hL.ne']
    linarith [h1, h2, hB_le_pB]
  refine ⟨hBessel, ?_, ?_⟩
  · intro hT
    have h1 := hB0_le_bore.trans (hlog.1 hT)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ L / (cCyl * R_in))
    have hL_eq : (L / (cCyl * R_in)) * ((cCyl * R_in / L) * (B 0 2 ^ 2 / (2 * μ₀))) =
        B 0 2 ^ 2 / (2 * μ₀) := by field_simp [hc_pos.ne', hRin.ne', hL.ne']
    have hR_eq : (L / (cCyl * R_in)) * (σY * Real.log (R_out / R_in)) =
        (1 / cCyl) * (L / R_in) * σY * Real.log (R_out / R_in) := by
      field_simp [hc_pos.ne', hRin.ne']
    linarith
  · intro hVM
    have h1 := hB0_le_bore.trans (hlog.2 hVM)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ L / (cCyl * R_in))
    have hL_eq : (L / (cCyl * R_in)) * ((cCyl * R_in / L) * (B 0 2 ^ 2 / (2 * μ₀))) =
        B 0 2 ^ 2 / (2 * μ₀) := by field_simp [hc_pos.ne', hRin.ne', hL.ne']
    have hR_eq : (L / (cCyl * R_in)) * ((2 / Real.sqrt 3) * σY * Real.log (R_out / R_in)) =
        (2 / (Real.sqrt 3 * cCyl)) * (L / R_in) * σY * Real.log (R_out / R_in) := by
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hc_pos.ne', hRin.ne', hsq3]
    linarith

end MagnetStrength
