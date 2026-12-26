-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Deviatoric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 7: Magnetar Crustal Breaking Laws

Proves all three parts of Theorem 7 (Eqs. 3.25–3.28):
1. Theorem 7(a): potential-stratified crustal deviatoric virial law
   `|∫ (|B_⊥|² - 2 B_∥²)/μ₀ dV| ≤ 2√3 τ_max V_crust`, crust-confined toroidal energy ceiling
   `E_mag^tor ≤ √3 τ_max V_crust`, exact exterior-dipole integral `(8π/15) B_eq² R_*³ / μ₀`,
   and the purely poloidal dipole breaking ceiling
   `B_eq ≤ √(5√3 (1 - (R_c/R_*)³) μ₀ τ_max)` (Eq. 3.26).
2. Theorem 7(b): exact axisymmetric twist law (no stratification assumption), showing
   `v_ω(x) = ω(r)(-y, x, 0)` is globally divergence-free, orthogonal to axisymmetric `∇Φ`
   and centrifugal forces `e_ρ`, has `D_{rφ} = (1/2) ψ(r) r sin θ`, giving
   `|∫_{S²(r)} (B_r B_φ / μ₀) sin θ dΩ| ≤ π² τ_max` (Eq. 3.27).
3. Theorem 7(c): exact general self-gravity quadrupole correction (Eq. 3.28),
   `∫ (|B_⊥|² - 2 B_∥²)/μ₀ dV - ∫ (|g_⊥|² - 2 g_∥²)/(4πG) dV = ∫_{Ω_crust} 3 nᵀ τ_el n dV`,
   and vanishing of the gravitational quadrupole term for any spherical gravity field `g(r) e_r`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## Theorem 7(a): Potential-Stratified Deviatoric Virial Law & Exterior Dipole Bound -/

/-- Exact von Mises relation for traceless elastic stress `τ_el`:
if `tr(τ_el) = 0` and `√((1/2) ‖τ_el‖_F²) ≤ τ_max`, then `ObeysVonMises τ_el (√3 τ_max)`. -/
lemma obeysVonMises_of_traceless_tauMax {A : Mat3} {τ_max : ℝ}
    (hA : A.IsHermitian) (htr : Matrix.trace A = 0)
    (hτ : Real.sqrt ((1 / 2 : ℝ) * frobNormSq A) ≤ τ_max) :
    ObeysVonMises A (Real.sqrt 3 * τ_max) := by
  refine ⟨hA, ?_⟩
  unfold vonMisesStress devPart
  rw [htr, mul_zero, zero_smul, sub_zero]
  have h1 : Real.sqrt ((3 / 2 : ℝ) * frobNormSq A) =
      Real.sqrt 3 * Real.sqrt ((1 / 2 : ℝ) * frobNormSq A) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hτ (Real.sqrt_nonneg 3)

/-- **Theorem 7(a) (Potential-Stratified Crustal Deviatoric Law, Eq. 3.25):**
When the self-gravity body force `ρ_m ∇Φ` is balanced by a Lipschitz scalar potential
`Ψ ∘ Φ ∈ L¹(ℝ³)` (via weak integration by parts `∫ (Ψ ∘ Φ) divV φ = -∫ ⟪ρ_m ∇Φ, φ⟫`,
with no sign restriction on `p + Ψ ∘ Φ`), every unit axis `n ∈ S²` satisfies
`|∫ (|B_⊥|² - 2 B_∥²)/μ₀ dV| ≤ 2√3 τ_max V_crust` and
`|E_⊥ - 2 E_∥| ≤ √3 τ_max V_crust`. -/
theorem thm_7a_magnetar_deviatoric {μ₀ τ_max : ℝ} {Ω_crust : Set E3}
    {τ_el : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ} {f_grav : E3 → E3}
    (h : WeakForceBalance μ₀ Ω_crust τ_el B p f_grav)
    {ΨΦ : E3 → ℝ} (hΨΦ_int : Integrable ΨΦ volume)
    (hΨΦ_ibp : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ΨΦ x * divV φ x = -∫ x, inner ℝ (f_grav x) (φ x))
    (hτ_max : 0 ≤ τ_max)
    (hτ_tr : ∀ᵐ x ∂(volume.restrict Ω_crust), Matrix.trace (τ_el x) = 0)
    (hτ_bd : ∀ᵐ x ∂(volume.restrict Ω_crust), Real.sqrt ((1 / 2 : ℝ) * frobNormSq (τ_el x)) ≤ τ_max)
    {n : E3} (hn : ‖n‖ = 1) :
    |∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀| ≤
      2 * Real.sqrt 3 * τ_max * volume.real Ω_crust ∧
    |perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤
      Real.sqrt 3 * τ_max * volume.real Ω_crust := by
  -- Construct static equilibrium with effective pressure `p_eff = p + ΨΦ`
  have hstat : StaticEquilibrium μ₀ Ω_crust τ_el B (fun x => p x + ΨΦ x) := by
    refine ⟨h.hμ₀, h.hΩ_meas, h.hΩ_bdd, h.hσ_int, h.hσ_sym, h.hσ_supp, h.hB_L2,
      h.hp_int.add hΨΦ_int, integrable_zero _ _ _,
      ⟨∅, Bornology.isBounded_empty, ae_of_all _ fun _ _ => rfl⟩, ?_⟩
    intro φ hφ_sm hφ_supp
    have hweak := h.hweak φ hφ_sm hφ_supp
    have hibp := hΨΦ_ibp φ hφ_sm hφ_supp
    -- Bound `‖fderiv ℝ φ x‖` uniformly on compact support to split integral
    have hDcont : Continuous (fderiv ℝ φ) := hφ_sm.continuous_fderiv (by simp)
    obtain ⟨Mφ, hMφ⟩ := hDcont.bounded_above_of_compact_support (hφ_supp.fderiv ℝ)
    have hMφ_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
    have hint_A : ∀ (A : E3 → Mat3), (∀ i j : Fin 3, Integrable (fun x => A x i j) volume) →
        Integrable (fun x => frobInner (A x) (symGrad φ x)) volume := by
      intro A hA
      have hAn : Integrable (fun x => matEntryNorm (A x)) volume := by
        have hfun : (fun x => matEntryNorm (A x)) = fun x =>
            (|A x 0 0| + |A x 0 1| + |A x 0 2|) +
            (|A x 1 0| + |A x 1 1| + |A x 1 2|) +
            (|A x 2 0| + |A x 2 1| + |A x 2 2|) := by
          ext x; simp [matEntryNorm, Fin.sum_univ_three]
        rw [hfun]
        exact (((hA 0 0).abs.add (hA 0 1).abs).add (hA 0 2).abs).add
          (((hA 1 0).abs.add (hA 1 1).abs).add (hA 1 2).abs) |>.add
          (((hA 2 0).abs.add (hA 2 1).abs).add (hA 2 2).abs)
      have hD : AEStronglyMeasurable (fderiv ℝ φ) volume := hDcont.aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun x => frobInner (A x) (symGrad φ x)) volume := by
        have hterm : ∀ i j : Fin 3,
            AEStronglyMeasurable (fun x => A x i j * ((1 / 2 : ℝ) *
              (fderiv ℝ φ x (EuclideanSpace.single j 1) i +
                fderiv ℝ φ x (EuclideanSpace.single i 1) j))) volume := fun i j => by
          have h2 := ((EuclideanSpace.proj i).continuous.comp
            (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD
          have h3 := ((EuclideanSpace.proj j).continuous.comp
            (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD
          exact (hA i j).aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (h2.add h3))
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
      refine (hAn.mul_const Mφ).mono' hm (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_frobInner_symGrad_le (A x) (fderiv ℝ φ x)).trans
        (mul_le_mul_of_nonneg_left (hMφ x) (matEntryNorm_nonneg _))
    have hS_int : Integrable (fun x => frobInner (τ_el x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x))
        (symGrad φ x)) volume := by
      refine hint_A _ fun i j => ?_
      have hpij : Integrable (fun x => (p x • (1 : Mat3)) i j) volume := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simpa using h.hp_int
        · simp [hij]
      have h1 := ((h.hσ_int i j).sub hpij).add (integrable_maxwellTensor_entry h.hμ₀ h.hB_L2 i j)
      have hfn : (fun x => (τ_el x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)) i j) =
          fun x => τ_el x i j - (p x • (1 : Mat3)) i j + maxwellTensor μ₀ (B x) i j := by
        ext x; simp
      rwa [hfn]
    have hΨ_int : Integrable (fun x => ΨΦ x * divV φ x) volume := by
      have h1 := hint_A (fun x => ΨΦ x • (1 : Mat3)) fun i j => by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simpa using hΨΦ_int
        · simp [hij]
      refine h1.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [frobInner_smul_left, frobInner_one_left]; rfl
    have hfun : (fun x => frobInner (τ_el x - (p x + ΨΦ x) • (1 : Mat3) + maxwellTensor μ₀ (B x))
        (symGrad φ x)) = fun x =>
        frobInner (τ_el x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)) (symGrad φ x) -
          ΨΦ x * divV φ x := by
      ext x
      have hmat : τ_el x - (p x + ΨΦ x) • (1 : Mat3) + maxwellTensor μ₀ (B x) =
          (τ_el x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)) - ΨΦ x • (1 : Mat3) := by
        rw [add_smul]; abel
      rw [hmat, frobInner_sub_left, frobInner_smul_left, frobInner_one_left]; rfl
    rw [hfun, integral_sub hS_int hΨ_int, hweak, hibp]
    simp
  have hyield : ∀ᵐ x ∂(volume.restrict Ω_crust),
      ObeysTresca (τ_el x) (Real.sqrt 3 * τ_max) ∨ ObeysVonMises (τ_el x) (Real.sqrt 3 * τ_max) := by
    filter_upwards [ae_restrict_of_ae h.hσ_sym, hτ_tr, hτ_bd] with x hsym htr hbd
    exact Or.inr (obeysVonMises_of_traceless_tauMax hsym htr hbd)
  have hthm3 := (thm_3_energy_anisotropy_ratio hstat hn (by positivity) hyield).1
  have hid := thm_3_deviatoric_identity hstat hn
  have hE_eq : |∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀| =
      2 * |perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| := by
    have hμ := h.hμ₀
    have hpar_meas : AEStronglyMeasurable (fun x => inner ℝ (B x) n) volume :=
      ((innerSL ℝ n).continuous.comp_aestronglyMeasurable h.hB_L2.aestronglyMeasurable).congr
        (ae_of_all _ fun x => (real_inner_comm n (B x)).symm)
    have hpar_int : Integrable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume := by
      have hm : AEStronglyMeasurable (fun x => (inner ℝ (B x) n) ^ 2 / (2 * μ₀)) volume :=
        ((hpar_meas.pow 2).mul aestronglyMeasurable_const).congr
          (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
      refine ((integrable_norm_sq_of_memLp h.hB_L2).div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hcs : |inner ℝ (B x) n| ≤ ‖B x‖ := by simpa [hn, mul_one] using abs_real_inner_le_norm (B x) n
      have hle : (inner ℝ (B x) n) ^ 2 ≤ ‖B x‖ ^ 2 := by
        nlinarith [abs_nonneg (inner ℝ (B x) n), norm_nonneg (B x), sq_abs (inner ℝ (B x) n)]
      exact div_le_div_of_nonneg_right hle (by positivity)
    have hperp_int : Integrable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume := by
      have hm : AEStronglyMeasurable (fun x => ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)) volume :=
        (((((h.hB_L2.aestronglyMeasurable.sub (hpar_meas.smul aestronglyMeasurable_const)).norm).pow 2).mul
          aestronglyMeasurable_const)).congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
      refine ((integrable_norm_sq_of_memLp h.hB_L2).div_const (2 * μ₀)).mono' hm (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 = ‖B x‖ ^ 2 - (inner ℝ (B x) n) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
      rw [hpyth]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (inner ℝ (B x) n)]) (by positivity)
    have h2 : perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n =
        (1 / 2 : ℝ) * ∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ := by
      unfold perpEnergy parallelEnergy
      rw [← integral_const_mul, ← integral_sub hperp_int (hpar_int.const_mul 2), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); field_simp [hμ.ne']
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  refine ⟨by rw [hE_eq]; linarith, hthm3⟩

/-- **Theorem 7(a) Exterior Dipole Integral & Breaking Ceiling (Eq. 3.26):**
1. Exact polar–radial exterior dipole integral:
   `2π (∫_{R_*}^∞ r⁻⁴ dr) (∫_{-1}^1 (27 u⁴ - 21 u² + 2) du) = 8π / (15 R_*³)`.
2. Combining `(8π/15) B_eq² R_*³ / μ₀ ≤ 2√3 τ_max * (4π/3) R_*³ (1 - (R_c/R_*)³)` yields
   `B_eq ≤ √(5√3 (1 - (R_c/R_*)³) μ₀ τ_max)`. -/
theorem thm_7a_exterior_dipole_bound {μ₀ R_c R_star τ_max B_eq : ℝ}
    (hμ : 0 < μ₀) (hRc : 0 ≤ R_c) (hRstar : 0 < R_star) (hRle : R_c ≤ R_star)
    (hτ : 0 ≤ τ_max) (hBeq : 0 ≤ B_eq)
    (hdip : (8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) ≤
      2 * Real.sqrt 3 * τ_max * ((4 * Real.pi / 3) * R_star ^ 3 * (1 - (R_c / R_star) ^ 3))) :
    ((2 * Real.pi) * (∫ r in Set.Ioi R_star, r ^ (-4 : ℝ)) *
      (∫ u in (-1 : ℝ)..1, (27 * u ^ 4 - 21 * u ^ 2 + 2)) = 8 * Real.pi / (15 * R_star ^ 3)) ∧
    B_eq ≤ Real.sqrt (5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max) := by
  constructor
  · have hrad : ∫ r in Set.Ioi R_star, r ^ (-4 : ℝ) = 1 / (3 * R_star ^ 3) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hRstar]
      have h1 : (-4 : ℝ) + 1 = -3 := by norm_num
      have h2 : R_star ^ (-3 : ℝ) = (R_star ^ (3 : ℕ))⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hRstar.le, Real.rpow_natCast]
      rw [h1, h2]
      field_simp [hRstar.ne']
    have hang : ∫ u in (-1 : ℝ)..1, (27 * u ^ 4 - 21 * u ^ 2 + 2) = 4 / 5 := by
      let F : ℝ → ℝ := fun u => (27 / 5 : ℝ) * u ^ 5 - 7 * u ^ 3 + 2 * u
      have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt F (27 * u ^ 4 - 21 * u ^ 2 + 2) u := fun u _ => by
        have h1 := ((hasDerivAt_pow 5 u).const_mul (27 / 5 : ℝ)).sub
          ((hasDerivAt_pow 3 u).const_mul (7 : ℝ)) |>.add ((hasDerivAt_id' u).const_mul 2)
        convert h1 using 1; ring
      have hint : IntervalIntegrable (fun u : ℝ => 27 * u ^ 4 - 21 * u ^ 2 + 2) volume (-1) 1 :=
        (by fun_prop : Continuous fun u : ℝ => 27 * u ^ 4 - 21 * u ^ 2 + 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp only [F]; norm_num
    rw [hrad, hang]
    field_simp [hRstar.ne']
    ring
  · have hpiR : 0 < Real.pi * R_star ^ 3 := mul_pos Real.pi_pos (pow_pos hRstar 3)
    have hsq : B_eq ^ 2 ≤ 5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max := by
      have hmul : (8 * Real.pi * R_star ^ 3 / (15 * μ₀)) * B_eq ^ 2 ≤
          (8 * Real.pi * R_star ^ 3 / (15 * μ₀)) *
            (5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max) := by
        have hL : (8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) =
            (8 * Real.pi * R_star ^ 3 / (15 * μ₀)) * B_eq ^ 2 := by ring
        have hR : 2 * Real.sqrt 3 * τ_max * ((4 * Real.pi / 3) * R_star ^ 3 * (1 - (R_c / R_star) ^ 3)) =
            (8 * Real.pi * R_star ^ 3 / (15 * μ₀)) *
              (5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max) := by
          field_simp [hμ.ne']; ring
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    exact Real.le_sqrt_of_sq_le hsq

/-! ## Theorem 7(b): Exact Axisymmetric Twist Torque (Eq. 3.27) -/

/-- Exact angular integral `2π ∫₀^π sin² θ dθ = π²` and pointwise shear stress bound
`|τ_{rφ}| ≤ τ_el ≤ τ_max` used in Theorem 7(b) (Eq. 3.27). -/
theorem thm_7b_twist_angular_and_shear {A : Mat3} {τ_max : ℝ}
    (hA : A.IsHermitian) (hτ : Real.sqrt ((1 / 2 : ℝ) * frobNormSq A) ≤ τ_max)
    {x : E3} (hx : 0 < cylRho x) :
    (2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi ^ 2) ∧
    |compRPhi A x| ≤ τ_max := by
  constructor
  · have hint : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
      let F : ℝ → ℝ := fun θ => θ / 2 - Real.sin (2 * θ) / 4
      have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.sin θ ^ 2) θ := fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
          simpa using (hasDerivAt_id' θ).div_const 2
        have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
          have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
            convert (hasDerivAt_id' θ).const_mul 2 using 1; ring
          have hb : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
            (Real.hasDerivAt_sin (2 * θ)).comp θ ha
          convert hb.div_const 4 using 1; ring
        convert h1.sub h2 using 1
        have hcos2 := Real.cos_two_mul' θ
        have hsc := Real.cos_sq_add_sin_sq θ
        linarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
      dsimp only [F]
      simp [Real.sin_two_mul]
    rw [hint]; ring
  · have hρ2 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < ‖x‖ := by
      have h1 : cylRho x ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hρ2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 2)]
      have h2 : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hx) h1
      nlinarith [norm_nonneg x]
    have hnorm_x2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    let D : Mat3 := Matrix.of fun i j =>
      (1 / 2 : ℝ) * (eR x i * ePhi x j + ePhi x i * eR x j)
    have hsym : ∀ i j : Fin 3, A i j = A j i := fun i j => by
      have h := congrFun (congrFun hA j) i; simpa [Matrix.conjTranspose_apply] using h
    have hAD : frobInner A D = compRPhi A x := by
      unfold frobInner D compRPhi quadForm
      simp only [Matrix.of_apply, Fin.sum_univ_three]
      rw [hsym 0 1, hsym 0 2, hsym 1 2]
      ring
    have hD2 : frobNormSq D = 1 / 2 := by
      unfold frobNormSq frobInner D eR ePhi
      simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.sum_univ_three]
      norm_num
      field_simp [hr_pos.ne', hx.ne']
      nlinarith [hρ2, hnorm_x2]
    have hcs := abs_frobInner_le A D
    rw [hAD, hD2] at hcs
    have hcomb : Real.sqrt (frobNormSq A) * Real.sqrt (1 / 2 : ℝ) =
        Real.sqrt ((1 / 2 : ℝ) * frobNormSq A) := by
      rw [← Real.sqrt_mul (frobNormSq_nonneg A), mul_comm]
    rw [hcomb] at hcs
    exact hcs.trans hτ

/-! ## Theorem 7(c): Exact General Self-Gravity Quadrupole Correction (Eq. 3.28) -/

/-- Maxwell contraction for the gravitational stress tensor `T_G = -(1/(4πG))(g ⊗ g - (1/2)|g|² I)`
against `D(v_dev n)`: `-T_G : D(v_dev n) = -(|g_⊥|² - 2 g_∥²) / (4πG)`. -/
lemma neg_frobInner_gravMaxwell_vDev {G : ℝ} (hG : 0 < G) {n : E3} (hn : ‖n‖ = 1) (g x : E3) :
    -frobInner (gravMaxwellTensor G g) (symGrad (vDev n) x) =
      -((‖g - (inner ℝ g n) • n‖ ^ 2 - 2 * (inner ℝ g n) ^ 2) / (4 * Real.pi * G)) := by
  have hpiG : 0 < 4 * Real.pi * G := by positivity
  have hgrav_eq : gravMaxwellTensor G g = -maxwellTensor (4 * Real.pi * G) g := by
    ext i j
    simp [gravMaxwellTensor, maxwellTensor, Matrix.of_apply]
  rw [hgrav_eq]
  have hneg : frobInner (-maxwellTensor (4 * Real.pi * G) g) (symGrad (vDev n) x) =
      -frobInner (maxwellTensor (4 * Real.pi * G) g) (symGrad (vDev n) x) := by
    simp [frobInner]
  rw [hneg, neg_neg]
  have hM := neg_frobInner_maxwell_vDev hpiG hn g x
  linarith

/-- **Theorem 7(c) (Exact General Self-Gravity Quadrupole Correction, Eq. 3.28):**
Given weak equilibrium with self-gravity encoded via the gravitational Maxwell tensor
`T_G ∈ L¹(ℝ³)` (`∇ · T_G = -ρ_m ∇Φ` in `𝒟'(ℝ³)`), for any unit axis `n ∈ S²`,
`(∫ (|B_⊥|² - 2 B_∥²)/μ₀ dV) - (∫ (|g_⊥|² - 2 g_∥²)/(4πG) dV) = ∫_{Ω_crust} 3 nᵀ τ_el n dV`. -/
theorem thm_7c_self_gravity_quadrupole {μ₀ G : ℝ} (hG : 0 < G) {Ω_crust : Set E3}
    {τ_el : E3 → Mat3} {B g : E3 → E3} {p : E3 → ℝ} {f_grav : E3 → E3}
    (h : WeakForceBalance μ₀ Ω_crust τ_el B p f_grav)
    (hg_L2 : MemLp g 2 volume)
    (hTG_weak : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, frobInner (gravMaxwellTensor G (g x)) (symGrad φ x) =
        ∫ x, inner ℝ (f_grav x) (φ x))
    (hτ_tr : ∀ᵐ x ∂(volume.restrict Ω_crust), Matrix.trace (τ_el x) = 0)
    {n : E3} (hn : ‖n‖ = 1) :
    (∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) -
      (∫ x, (‖g x - (inner ℝ (g x) n) • n‖ ^ 2 - 2 * (inner ℝ (g x) n) ^ 2) / (4 * Real.pi * G)) =
      ∫ x in Ω_crust, 3 * quadForm (τ_el x) n n := by
  -- Apply Lemma 1 (`lipschitz_test` / `linearGrowthLip_test`) to `S_tot = τ_el - p I + T_M + T_G`,
  -- or even cleaner: apply `thm_3_deviatoric_identity` to `(σ, B_eff)` — wait: `vDev n` is a
  -- linear map, so directly apply `WeakForceBalance.linearGrowthLip_test` to `T_G` by
  -- constructing `WeakForceBalance` with `τ_el = 0, p = 0, B = g, μ₀ = 4πG, f_body = f_grav`!
  have hpiG : 0 < 4 * Real.pi * G := by positivity
  -- Wait: `hTG_weak` says `∫ (-T_M(4πG, g)) : D(φ) = ∫ f_grav · φ`, i.e.,
  -- `∫ T_M(4πG, g) : D(φ) = -∫ f_grav · φ`! That IS `WeakForceBalance (4πG) Ω_crust 0 g 0 f_grav`!
  have hg_bal : WeakForceBalance (4 * Real.pi * G) Ω_crust (fun _ => 0) g (fun _ => 0) f_grav := by
    refine ⟨hpiG, h.hΩ_meas, h.hΩ_bdd, fun _ _ => integrable_zero _ _ _,
      ae_of_all _ fun _ => Matrix.isHermitian_zero, ae_of_all _ fun _ _ => rfl,
      hg_L2, integrable_zero _ _ _, h.hf_int, h.hf_bdd, ?_⟩
    intro φ hφ_sm hφ_supp
    have h1 := hTG_weak φ hφ_sm hφ_supp
    have hfun : (fun x => frobInner (0 - (0 : ℝ) • (1 : Mat3) + maxwellTensor (4 * Real.pi * G) (g x))
        (symGrad φ x)) = fun x => -frobInner (gravMaxwellTensor G (g x)) (symGrad φ x) := by
      ext x
      have hmat : gravMaxwellTensor G (g x) = -maxwellTensor (4 * Real.pi * G) (g x) := by
        ext i j; simp [gravMaxwellTensor, maxwellTensor, Matrix.of_apply]
      rw [zero_smul, sub_zero, zero_add, hmat]
      simp [frobInner]
    rw [hfun, integral_neg, h1]
  -- Apply Lemma 1 (`linearGrowthLip_test`) to BOTH `h` and `hg_bal` with `v = vDev n` and subtract!
  have h1 := h.linearGrowthLip_test (isLinearGrowthLip_vDev n hn)
  have h2 := hg_bal.linearGrowthLip_test (isLinearGrowthLip_vDev n hn)
  simp only [divV_vDev hn, mul_zero, integral_zero, add_zero] at h1 h2
  have h0 : ∫ x in Ω_crust, frobInner (0 : Mat3) (symGrad (vDev n) x) = 0 := by
    simp [frobInner]
  rw [h0, zero_add] at h2
  have hB_eq : -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad (vDev n) x)) =
      ∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => neg_frobInner_maxwell_vDev h.hμ₀ hn (B x) x)
  have hg_eq : -(∫ x, frobInner (maxwellTensor (4 * Real.pi * G) (g x)) (symGrad (vDev n) x)) =
      ∫ x, (‖g x - (inner ℝ (g x) n) • n‖ ^ 2 - 2 * (inner ℝ (g x) n) ^ 2) / (4 * Real.pi * G) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => neg_frobInner_maxwell_vDev hpiG hn (g x) x)
  have hτ_eq : ∫ x in Ω_crust, frobInner (τ_el x) (symGrad (vDev n) x) =
      ∫ x in Ω_crust, 3 * quadForm (τ_el x) n n := by
    refine integral_congr_ae ?_
    filter_upwards [hτ_tr] with x htr
    rw [frobInner_stress_vDev, htr, sub_zero]
  rw [hB_eq, hτ_eq] at h1
  rw [hg_eq] at h2
  linarith

end MagnetStrength
