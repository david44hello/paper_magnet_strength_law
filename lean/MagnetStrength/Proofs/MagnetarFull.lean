-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Proofs.Magnetar
public import MagnetStrength.Proofs.MagnetarTwist
public import MagnetStrength.Proofs.SphericalMultipoleFull
public import MagnetStrength.Proofs.Cylindrical

/-!
# Theorem 7 (Unconditional): Barotropic Potential, 3D Dipole Integral, Per-Sphere Twist, and Poisson Self-Gravity

Eliminates every external analytic hypothesis from Theorem 7(a)–(c):
1. **Theorem 7(a)**:
   - `barotropic_potential_ibp`: derives `∫ (Ψ ∘ Φ) divV φ = -∫ ⟪ρ̄(Φ) ∇Φ, φ⟫` directly from
     `Φ ∈ C¹(ℝ³)`, `Ψ ∈ C¹(ℝ)` with `Ψ' = ρ̄` (discharging `hΨΦ_ibp`).
   - `integral_toSphere_inner_pow4` & `integral_extDipoleField_deviatoric`: constructs the actual
     3D exterior magnetic dipole field `extDipoleField R_* B_eq n` on `{r > R_*}` and computes
     `∫_{r > R_*} (|B_⊥|² - 2 B_∥²) / μ₀ dV = -(8π/15) B_eq² R_*³ / μ₀`.
2. **Theorem 7(b)**:
   - `isLinearGrowthLip_vOmega_of_compact_deriv`: derives `IsLinearGrowthLip (vOmega om)` directly
     from `C¹` `om` with `om = 0` on `(-∞, R_c]` and `om' = 0` on `[R_*, ∞)`.
   - `inner_f_vOmega_eq_zero_of_vecPhi_zero`: derives `⟪f_body, vOmega om⟫ = 0` a.e. from
     axisymmetric body force `vecPhi (f_body x) x = 0` a.e.
   - `integral_toSphere_cylRho_E3`: proves `∫_{S²} sin θ dΩ = π²` directly on `volume.toSphere`.
   - `thm_7b_per_sphere_twist`: localizes the 3D twist identity to every individual sphere `S²(r)`
     (`r ∈ (R_c, R_*)`), proving Eq. (3.27) `|∫_{S²} (B_r B_φ / μ₀) sin θ dΩ| ≤ π² τ_max`!
3. **Theorem 7(c)**:
   - `gravMaxwell_weak_of_poisson`: derives `∫ T_G(g) : D(φ) = ∫ ⟪ρ_m ∇Φ, φ⟫` directly from
     `Φ ∈ C²(ℝ³)`, `g = -∇Φ`, and Poisson's equation `ΔΦ = 4πG ρ_m` (discharging `hTG_weak`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## 1. Theorem 7(a): Barotropic Potential IBP & Actual 3D Exterior Dipole Integral -/

/-- **Barotropic Potential Integration by Parts (Theorem 7(a), discharges `hΨΦ_ibp`):**
For any `Φ ∈ C¹(ℝ³)` and `Ψ ∈ C¹(ℝ)` with `Ψ' = ρ̄`, and any `φ ∈ C^∞_c(ℝ³; ℝ³)`,
`∫ (Ψ ∘ Φ) (∇·φ) dV = -∫ ⟪ρ̄(Φ) ∇Φ, φ⟫ dV`. -/
theorem barotropic_potential_ibp {Φ : E3 → ℝ} {Ψ ρbar : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hΨ' : ∀ s : ℝ, HasDerivAt Ψ (ρbar s) s)
    (φ : E3 → E3) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : E3, Ψ (Φ x) * divV φ x = -∫ x : E3, inner ℝ (ρbar (Φ x) • grad3 Φ x) (φ x) := by
  have hΨΦ_cd : ContDiff ℝ 1 (fun x => Ψ (Φ x)) := hΨ.comp hΦ
  have hφk_cd : ∀ k : Fin 3, ContDiff ℝ 1 (fun x => φ x k) := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hφ_sm).of_le (by simp)
  have hφk_supp : ∀ k : Fin 3, HasCompactSupport (fun x => φ x k) := fun k =>
    hφ_supp.comp_left (g := fun v : E3 => v k) rfl
  have hdiv_eq : ∀ x : E3, divV φ x =
      partialDeriv 0 (fun y => φ y 0) x + partialDeriv 1 (fun y => φ y 1) x +
        partialDeriv 2 (fun y => φ y 2) x := fun x => by
    have hcomp : ∀ k : Fin 3, fderiv ℝ φ x (EuclideanSpace.single k 1) k =
        partialDeriv k (fun y => φ y k) x := fun k => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        (hφ_sm.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ φ x (EuclideanSpace.single k 1) k =
        fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ φ) x (EuclideanSpace.single k 1)
      rw [h1.fderiv]; rfl
    unfold divV symGrad
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_three]
    rw [hcomp 0, hcomp 1, hcomp 2]; ring
  have hchain : ∀ (k : Fin 3) (x : E3),
      partialDeriv k (fun y => Ψ (Φ y)) x = ρbar (Φ x) * partialDeriv k Φ x := fun k x => by
    have h1 := (hΨ' (Φ x)).comp_hasFDerivAt x (hΦ.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (Ψ ∘ Φ) x (EuclideanSpace.single k 1) = _
    rw [h1.fderiv]; simp [partialDeriv]
  have hstep : ∀ k : Fin 3,
      ∫ x : E3, Ψ (Φ x) * partialDeriv k (fun y => φ y k) x =
        -∫ x : E3, ρbar (Φ x) * partialDeriv k Φ x * φ x k := fun k => by
    have hprod_cd : ContDiff ℝ 1 (fun x => Ψ (Φ x) * φ x k) := hΨΦ_cd.mul (hφk_cd k)
    have h0 := integral_partialDeriv_eq_zero k hprod_cd (hφk_supp k).mul_left
    have hrule : ∀ x : E3, partialDeriv k (fun y => Ψ (Φ y) * φ y k) x =
        ρbar (Φ x) * partialDeriv k Φ x * φ x k + Ψ (Φ x) * partialDeriv k (fun y => φ y k) x := fun x => by
      have hmul := (hΨΦ_cd.differentiable (by simp) x).hasFDerivAt.mul
        ((hφk_cd k).differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((fun y => Ψ (Φ y)) * fun y => φ y k) x (EuclideanSpace.single k 1) = _
      rw [hmul.fderiv]
      change Ψ (Φ x) * fderiv ℝ (fun y => φ y k) x (EuclideanSpace.single k 1) +
        φ x k * fderiv ℝ (fun y => Ψ (Φ y)) x (EuclideanSpace.single k 1) = _
      have hc : fderiv ℝ (fun y => Ψ (Φ y)) x (EuclideanSpace.single k 1) = ρbar (Φ x) * partialDeriv k Φ x :=
        hchain k x
      rw [hc]; unfold partialDeriv; ring
    have hint1 : Integrable (fun x => ρbar (Φ x) * partialDeriv k Φ x * φ x k) volume := by
      have hcont : Continuous (fun x => partialDeriv k (fun y => Ψ (Φ y)) x * φ x k) := by
        have hc1 : Continuous (partialDeriv k (fun y => Ψ (Φ y))) :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp
            (hΨΦ_cd.continuous_fderiv (by simp))
        exact hc1.mul (hφk_cd k).continuous
      exact (hcont.integrable_of_hasCompactSupport (hφk_supp k).mul_left).congr
        (ae_of_all _ fun x => by dsimp only; rw [hchain k x])
    have hint2 : Integrable (fun x => Ψ (Φ x) * partialDeriv k (fun y => φ y k) x) volume := by
      have hc2 : Continuous (partialDeriv k (fun y => φ y k)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp
          ((hφk_cd k).continuous_fderiv (by simp))
      have hs2 : HasCompactSupport (partialDeriv k (fun y => φ y k)) :=
        ((hφk_supp k).fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
      exact (hΨΦ_cd.continuous.mul hc2).integrable_of_hasCompactSupport hs2.mul_left
    have hfn : (fun x => partialDeriv k (fun y => Ψ (Φ y) * φ y k) x) =
        fun x => ρbar (Φ x) * partialDeriv k Φ x * φ x k + Ψ (Φ x) * partialDeriv k (fun y => φ y k) x :=
      funext hrule
    rw [hfn, integral_add hint1 hint2] at h0
    linarith
  have hintL : ∀ k : Fin 3, Integrable (fun x => Ψ (Φ x) * partialDeriv k (fun y => φ y k) x) volume := fun k => by
    have hc2 : Continuous (partialDeriv k (fun y => φ y k)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp
        ((hφk_cd k).continuous_fderiv (by simp))
    have hs2 : HasCompactSupport (partialDeriv k (fun y => φ y k)) :=
      ((hφk_supp k).fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
    exact (hΨΦ_cd.continuous.mul hc2).integrable_of_hasCompactSupport hs2.mul_left
  have hintR : ∀ k : Fin 3, Integrable (fun x => ρbar (Φ x) * partialDeriv k Φ x * φ x k) volume := fun k => by
    have hc1 : Continuous (partialDeriv k (fun y => Ψ (Φ y))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous).comp
        (hΨΦ_cd.continuous_fderiv (by simp))
    exact ((hc1.mul (hφk_cd k).continuous).integrable_of_hasCompactSupport (hφk_supp k).mul_left).congr
      (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; rw [hchain k x])
  have hL : (fun x => Ψ (Φ x) * divV φ x) = fun x =>
      (Ψ (Φ x) * partialDeriv 0 (fun y => φ y 0) x + Ψ (Φ x) * partialDeriv 1 (fun y => φ y 1) x) +
        Ψ (Φ x) * partialDeriv 2 (fun y => φ y 2) x := by
    ext x; rw [hdiv_eq x]; ring
  have hR : (fun x => inner ℝ (ρbar (Φ x) • grad3 Φ x) (φ x)) = fun x =>
      (ρbar (Φ x) * partialDeriv 0 Φ x * φ x 0 + ρbar (Φ x) * partialDeriv 1 Φ x * φ x 1) +
        ρbar (Φ x) * partialDeriv 2 Φ x * φ x 2 := by
    ext x
    simp only [grad3, inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three]
    ring
  have hL01 : Integrable (fun x => Ψ (Φ x) * partialDeriv 0 (fun y => φ y 0) x +
      Ψ (Φ x) * partialDeriv 1 (fun y => φ y 1) x) volume := (hintL 0).add (hintL 1)
  have hR01 : Integrable (fun x => ρbar (Φ x) * partialDeriv 0 Φ x * φ x 0 +
      ρbar (Φ x) * partialDeriv 1 Φ x * φ x 1) volume := (hintR 0).add (hintR 1)
  rw [hL, hR, integral_add hL01 (hintL 2), integral_add (hintL 0) (hintL 1),
    integral_add hR01 (hintR 2), integral_add (hintR 0) (hintR 1), hstep 0, hstep 1, hstep 2]
  ring

/-- 3D exterior magnetic dipole field `B_dip(x) = B_eq (R_* / r)³ (3 (n · e_r) e_r - n)`
with dipole axis `n` and equatorial surface field `B_eq` at radius `R_*`. -/
def extDipoleField (R_star B_eq : ℝ) (n x : E3) : E3 :=
  (B_eq * (R_star / ‖x‖) ^ 3) • ((3 * inner ℝ n (eR x)) • eR x - n)

/-- Exact fourth-moment spherical average `∫_{S²} ⟪n, uS⟫⁴ dΩ = (4π / 5) ‖n‖⁴` for every `n : E3`,
proved from coordinate-reflection, coordinate-swap, and 45°-rotation symmetries of Lebesgue volume
on `B₁`. -/
theorem integral_toSphere_inner_pow4 (n : E3) :
    ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ n uS.val) ^ 4 ∂(volume : Measure E3).toSphere =
      (4 / 5 : ℝ) * Real.pi * ‖n‖ ^ 4 := by
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have hball_meas : MeasurableSet (sphBall 1) := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hball_fin : volume (sphBall 1) < ⊤ := by
    rw [show sphBall 1 = Metric.ball (0 : E3) 1 by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  have hmono_int : ∀ (a b c d : Fin 3),
      IntegrableOn (fun x : E3 => x a * x b * x c * x d) (sphBall 1) volume := fun a b c d => by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).mono'
      (((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) b).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) d).continuous).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hball_meas] with x hx
    have hbd : ∀ k : Fin 3, |x k| ≤ 1 := fun k => by
      have h1 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
      linarith [show ‖x‖ < 1 from hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 : |x a| * |x b| ≤ 1 := by nlinarith [hbd a, hbd b, abs_nonneg (x a), abs_nonneg (x b)]
    have h2 : |x c| * |x d| ≤ 1 := by nlinarith [hbd c, hbd d, abs_nonneg (x c), abs_nonneg (x d)]
    nlinarith [mul_nonneg (abs_nonneg (x a)) (abs_nonneg (x b)),
      mul_nonneg (abs_nonneg (x c)) (abs_nonneg (x d))]
  have hint_pow4 : Integrable ((sphBall 1).indicator fun x : E3 => (inner ℝ n x) ^ 4) volume := by
    rw [integrable_indicator_iff hball_meas]
    refine (integrableOn_const (C := ‖n‖ ^ 4) (hs := hball_fin.ne)).mono'
      (((innerSL ℝ n).continuous.pow 4).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hball_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcs : |inner ℝ n x| ≤ ‖n‖ := by
      have h1 := abs_real_inner_le_norm n x
      nlinarith [norm_nonneg n, show ‖x‖ < 1 from hx]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 4
    rwa [show |inner ℝ n x| ^ 4 = (inner ℝ n x) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at hpow
  -- Polar reduction: `∫_{B₁} ⟪n, x⟫⁴ = (1/7) ∫_{S²} ⟪n, uS⟫⁴`
  have hpolar : ∫ x in sphBall 1, (inner ℝ n x) ^ 4 =
      (1 / 7 : ℝ) * ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ n uS.val) ^ 4 ∂μS := by
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint_pow4]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1,
          (sphBall 1).indicator (fun x => (inner ℝ n x) ^ 4) (r • uS.val) ∂μS =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun s => s ^ 6 * ∫ uS : Metric.sphere (0 : E3) 1, (inner ℝ n uS.val) ^ 4 ∂μS) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x => (inner ℝ n x) ^ 4) (r • uS.val) =
              r ^ 4 * (inner ℝ n uS.val) ^ 4 := fun uS => by
          rw [Set.indicator_of_mem (by change ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt),
            inner_smul_right]; ring
        simp_rw [hcongr, integral_const_mul]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun (hm : r ∈ Set.Ioo (0 : ℝ) 1) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x => (inner ℝ n x) ^ 4) (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  -- Symmetry 1: any odd-power monomial integrates to `0` on `B₁`!
  have hodd : ∀ (i : Fin 3) (f : E3 → ℝ),
      (∀ x : E3, f (WithLp.toLp 2 fun k => if k = i then -x k else x k) = -f x) →
      ∫ x in sphBall 1, f x = 0 := by
    intro i f hflip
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
    have heq : ∫ x in sphBall 1, f x = -∫ x in sphBall 1, f x := by
      conv_lhs =>
        rw [← integral_indicator hball_meas,
          ← hmp.integral_comp R_i.toHomeomorph.toMeasurableEquiv.measurableEmbedding ((sphBall 1).indicator f)]
      rw [← integral_indicator hball_meas, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hmem : R_i x ∈ sphBall 1 ↔ x ∈ sphBall 1 := by
        change ‖R_i x‖ < 1 ↔ ‖x‖ < 1; rw [R_i.norm_map]
      by_cases hx : x ∈ sphBall 1
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; exact hflip x
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, neg_zero]
    linarith
  -- Symmetry 2: coordinate swaps give `∫ x_i⁴ = ∫ x_0⁴` and `∫ x_i² x_j² = ∫ x_0² x_1²` (`i ≠ j`)
  have hswap_int : ∀ (i j : Fin 3) (f : E3 → ℝ),
      ∫ x in sphBall 1, f (WithLp.toLp 2 fun k => x (Equiv.swap i j k)) = ∫ x in sphBall 1, f x := by
    intro i j f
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
    conv_rhs =>
      rw [← integral_indicator hball_meas,
        ← hmp.integral_comp S_ij.toHomeomorph.toMeasurableEquiv.measurableEmbedding ((sphBall 1).indicator f)]
    rw [← integral_indicator hball_meas]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hmem : S_ij x ∈ sphBall 1 ↔ x ∈ sphBall 1 := by
      change ‖S_ij x‖ < 1 ↔ ‖x‖ < 1; rw [S_ij.norm_map]
    by_cases hx : x ∈ sphBall 1
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  have hI4_eq : (∫ x in sphBall 1, x 1 ^ 4 = ∫ x in sphBall 1, x 0 ^ 4) ∧
      (∫ x in sphBall 1, x 2 ^ 4 = ∫ x in sphBall 1, x 0 ^ 4) :=
    ⟨by simpa using hswap_int 0 1 (fun x => x 0 ^ 4),
     by simpa using hswap_int 0 2 (fun x => x 0 ^ 4)⟩
  have hI22_eq : (∫ x in sphBall 1, x 0 ^ 2 * x 2 ^ 2 = ∫ x in sphBall 1, x 0 ^ 2 * x 1 ^ 2) ∧
      (∫ x in sphBall 1, x 1 ^ 2 * x 2 ^ 2 = ∫ x in sphBall 1, x 0 ^ 2 * x 1 ^ 2) :=
    ⟨by simpa [Equiv.swap_apply_def] using hswap_int 1 2 (fun x => x 0 ^ 2 * x 1 ^ 2),
     by
       have h1 := hswap_int 0 2 (fun x => x 0 ^ 2 * x 1 ^ 2)
       simp [Equiv.swap_apply_def] at h1
       refine Eq.trans ?_ h1
       exact setIntegral_congr_fun hball_meas fun x _ => by ring⟩
  -- Symmetry 3: 45° rotation in the `(x₀, x₁)` plane proves `∫ x₀⁴ = 3 ∫ x₀² x₁²`!
  have hrot45 : ∫ x in sphBall 1, x 0 ^ 4 = 3 * ∫ x in sphBall 1, x 0 ^ 2 * x 1 ^ 2 := by
    let c := (1 / Real.sqrt 2 : ℝ)
    have hc2 : c ^ 2 = 1 / 2 := by dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hc4 : c ^ 4 = 1 / 4 := by calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [hc2]; norm_num
    let U : E3 ≃ₗᵢ[ℝ] E3 :=
      { toFun := fun x => WithLp.toLp 2 (fun k : Fin 3 =>
          if k = 0 then c * (x 0 + x 1) else if k = 1 then c * (x 0 - x 1) else x 2)
        invFun := fun x => WithLp.toLp 2 (fun k : Fin 3 =>
          if k = 0 then c * (x 0 + x 1) else if k = 1 then c * (x 0 - x 1) else x 2)
        map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun t x => by ext k; fin_cases k <;> simp <;> ring
        left_inv := fun x => by
          ext k; fin_cases k
          · simp; linear_combination 2 * x 0 * hc2
          · simp; linear_combination 2 * x 1 * hc2
          · simp
        right_inv := fun x => by
          ext k; fin_cases k
          · simp; linear_combination 2 * x 0 * hc2
          · simp; linear_combination 2 * x 1 * hc2
          · simp
        norm_map' := fun x => by
          have hsq : ‖(WithLp.toLp 2 (fun k : Fin 3 =>
              if k = 0 then c * (x 0 + x 1) else if k = 1 then c * (x 0 - x 1) else x 2) : E3)‖ ^ 2 =
              ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
            norm_num
            linear_combination (2 * x 0 ^ 2 + 2 * x 1 ^ 2) * hc2
          exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
            (le_of_sq_le_sq hsq.symm.le (norm_nonneg _)) }
    have hmp : MeasurePreserving U volume volume := U.measurePreserving
    have heq_u : ∫ x in sphBall 1, (c * (x 0 + x 1)) ^ 4 = ∫ x in sphBall 1, x 0 ^ 4 := by
      conv_rhs =>
        rw [← integral_indicator hball_meas,
          ← hmp.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
            ((sphBall 1).indicator fun x : E3 => x 0 ^ 4)]
      rw [← integral_indicator hball_meas]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hmem : U x ∈ sphBall 1 ↔ x ∈ sphBall 1 := by
        change ‖U x‖ < 1 ↔ ‖x‖ < 1; rw [U.norm_map]
      by_cases hx : x ∈ sphBall 1
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; simp [U]
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
    have h31 : ∫ x in sphBall 1, x 0 ^ 3 * x 1 = 0 := hodd 1 _ fun x => by simp
    have h13 : ∫ x in sphBall 1, x 0 * x 1 ^ 3 = 0 := hodd 0 _ fun x => by simp
    have hexp : (fun x : E3 => (c * (x 0 + x 1)) ^ 4) = fun x =>
        (((1 / 4 : ℝ) * x 0 ^ 4 + (3 / 2 : ℝ) * (x 0 ^ 2 * x 1 ^ 2)) + (1 / 4 : ℝ) * x 1 ^ 4) +
        (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
      ext x; rw [mul_pow, hc4]; ring
    have ha : IntegrableOn (fun x : E3 => (1 / 4 : ℝ) * x 0 ^ 4) (sphBall 1) volume :=
      ((hmono_int 0 0 0 0).const_mul (1 / 4 : ℝ)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hb : IntegrableOn (fun x : E3 => (3 / 2 : ℝ) * (x 0 ^ 2 * x 1 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 0 0 1 1).const_mul (3 / 2 : ℝ)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hc_i : IntegrableOn (fun x : E3 => (1 / 4 : ℝ) * x 1 ^ 4) (sphBall 1) volume :=
      ((hmono_int 1 1 1 1).const_mul (1 / 4 : ℝ)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hd : IntegrableOn (fun x : E3 => x 0 ^ 3 * x 1) (sphBall 1) volume :=
      (hmono_int 0 0 0 1).congr (ae_of_all _ fun x => by dsimp only; ring)
    have he : IntegrableOn (fun x : E3 => x 0 * x 1 ^ 3) (sphBall 1) volume :=
      (hmono_int 0 1 1 1).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hab : IntegrableOn (fun x : E3 => (1 / 4 : ℝ) * x 0 ^ 4 + (3 / 2 : ℝ) * (x 0 ^ 2 * x 1 ^ 2))
        (sphBall 1) volume := ha.add hb
    have habc : IntegrableOn (fun x : E3 => ((1 / 4 : ℝ) * x 0 ^ 4 + (3 / 2 : ℝ) * (x 0 ^ 2 * x 1 ^ 2)) +
        (1 / 4 : ℝ) * x 1 ^ 4) (sphBall 1) volume := hab.add hc_i
    have hde : IntegrableOn (fun x : E3 => x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) (sphBall 1) volume := hd.add he
    rw [hexp, integral_add habc hde, integral_add hab hc_i, integral_add ha hb, integral_add hd he,
      integral_const_mul, integral_const_mul, integral_const_mul, h31, h13, hI4_eq.1] at heq_u
    linarith
  -- Compute `∫_{B₁} ‖x‖⁴ = 4π / 7` to fix the values `∫ x₀⁴ = 4π/35` and `∫ x₀² x₁² = 4π/105`!
  have hnorm4 : ∫ x in sphBall 1, ‖x‖ ^ 4 = (4 / 7 : ℝ) * Real.pi := by
    have hint_n4 : Integrable ((sphBall 1).indicator fun x : E3 => ‖x‖ ^ 4) volume := by
      rw [integrable_indicator_iff hball_meas]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).mono'
        ((continuous_norm.pow 4).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem hball_meas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ < 1 from hx).le 4).trans_eq (one_pow 4)
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint_n4]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1,
          (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 4) (r • uS.val) ∂μS =
          (Set.Ioo (0 : ℝ) 1).indicator (fun s => s ^ 6 * (4 * Real.pi)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 4) (r • uS.val) = r ^ 4 := fun uS => by
          rw [Set.indicator_of_mem (by change ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt), hnorm uS]
        simp_rw [hcongr, integral_const, smul_eq_mul]
        rw [show μS.real Set.univ = 4 * Real.pi from toSphere_real_univ_E3]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun (hm : r ∈ Set.Ioo (0 : ℝ) 1) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator (fun x : E3 => ‖x‖ ^ 4) (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num; ring
  have hval_22 : ∫ x in sphBall 1, x 0 ^ 2 * x 1 ^ 2 = (4 / 105 : ℝ) * Real.pi := by
    have hfn : (fun x : E3 => ‖x‖ ^ 4) = fun x =>
        ((x 0 ^ 4 + x 1 ^ 4) + x 2 ^ 4) +
        ((2 * (x 0 ^ 2 * x 1 ^ 2) + 2 * (x 0 ^ 2 * x 2 ^ 2)) + 2 * (x 1 ^ 2 * x 2 ^ 2)) := by
      ext x
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
        _ = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by rw [hsq]
        _ = _ := by ring
    have hi0 : IntegrableOn (fun x : E3 => x 0 ^ 4) (sphBall 1) volume :=
      (hmono_int 0 0 0 0).congr (ae_of_all _ fun x => by ring)
    have hi1 : IntegrableOn (fun x : E3 => x 1 ^ 4) (sphBall 1) volume :=
      (hmono_int 1 1 1 1).congr (ae_of_all _ fun x => by ring)
    have hi2 : IntegrableOn (fun x : E3 => x 2 ^ 4) (sphBall 1) volume :=
      (hmono_int 2 2 2 2).congr (ae_of_all _ fun x => by ring)
    have hj01 : IntegrableOn (fun x : E3 => 2 * (x 0 ^ 2 * x 1 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 0 0 1 1).const_mul 2).congr (ae_of_all _ fun x => by ring)
    have hj02 : IntegrableOn (fun x : E3 => 2 * (x 0 ^ 2 * x 2 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 0 0 2 2).const_mul 2).congr (ae_of_all _ fun x => by ring)
    have hj12 : IntegrableOn (fun x : E3 => 2 * (x 1 ^ 2 * x 2 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 1 1 2 2).const_mul 2).congr (ae_of_all _ fun x => by ring)
    have hi01 : IntegrableOn (fun x : E3 => x 0 ^ 4 + x 1 ^ 4) (sphBall 1) volume := hi0.add hi1
    have hi012 : IntegrableOn (fun x : E3 => (x 0 ^ 4 + x 1 ^ 4) + x 2 ^ 4) (sphBall 1) volume := hi01.add hi2
    have hj012a : IntegrableOn (fun x : E3 => 2 * (x 0 ^ 2 * x 1 ^ 2) + 2 * (x 0 ^ 2 * x 2 ^ 2))
        (sphBall 1) volume := hj01.add hj02
    have hj012 : IntegrableOn (fun x : E3 => (2 * (x 0 ^ 2 * x 1 ^ 2) + 2 * (x 0 ^ 2 * x 2 ^ 2)) +
        2 * (x 1 ^ 2 * x 2 ^ 2)) (sphBall 1) volume := hj012a.add hj12
    rw [hfn, integral_add hi012 hj012, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_add hj012a hj12, integral_add hj01 hj02,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hI4_eq.1, hI4_eq.2, hI22_eq.1, hI22_eq.2, hrot45] at hnorm4
    linarith
  have hval_4 : ∫ x in sphBall 1, x 0 ^ 4 = (4 / 35 : ℝ) * Real.pi := by linarith
  -- Expand `(inner ℝ n x)⁴` cleanly by writing `⟪n, x⟫⁴ = even_part + odd_part`!
  have hodd_sum : ∫ x in sphBall 1,
      ((4 * n 0 ^ 3 * n 1 * (x 0 ^ 3 * x 1) + 4 * n 0 * n 1 ^ 3 * (x 0 * x 1 ^ 3)) +
       (4 * n 0 ^ 3 * n 2 * (x 0 ^ 3 * x 2) + 4 * n 0 * n 2 ^ 3 * (x 0 * x 2 ^ 3)) +
       (4 * n 1 ^ 3 * n 2 * (x 1 ^ 3 * x 2) + 4 * n 1 * n 2 ^ 3 * (x 1 * x 2 ^ 3))) +
      ((12 * n 0 ^ 2 * n 1 * n 2 * (x 0 ^ 2 * x 1 * x 2) +
        12 * n 0 * n 1 ^ 2 * n 2 * (x 0 * x 1 ^ 2 * x 2)) +
        12 * n 0 * n 1 * n 2 ^ 2 * (x 0 * x 1 * x 2 ^ 2)) = 0 := by
    have h0 : ∀ (c : ℝ) (a b d e : Fin 3) (k : Fin 3),
        (∀ x : E3, (let y : E3 := WithLp.toLp 2 fun j => if j = k then -x j else x j;
          c * (y a * y b * y d * y e) = -(c * (x a * x b * x d * x e)))) →
        ∫ x in sphBall 1, c * (x a * x b * x d * x e) = 0 := fun c a b d e k hf => hodd k _ hf
    -- Integrate each of the 9 odd terms to 0 and add!
    have ht : ∀ (c : ℝ) (a b d e : Fin 3),
        IntegrableOn (fun x : E3 => c * (x a * x b * x d * x e)) (sphBall 1) volume :=
      fun c a b d e => (hmono_int a b d e).const_mul c
    have hz1 : ∫ x in sphBall 1, (4 * n 0 ^ 3 * n 1) * (x 0 * x 0 * x 0 * x 1) = 0 := h0 _ 0 0 0 1 1 fun x => by simp
    have hz2 : ∫ x in sphBall 1, (4 * n 0 * n 1 ^ 3) * (x 0 * x 1 * x 1 * x 1) = 0 := h0 _ 0 1 1 1 0 fun x => by simp
    have hz3 : ∫ x in sphBall 1, (4 * n 0 ^ 3 * n 2) * (x 0 * x 0 * x 0 * x 2) = 0 := h0 _ 0 0 0 2 2 fun x => by simp
    have hz4 : ∫ x in sphBall 1, (4 * n 0 * n 2 ^ 3) * (x 0 * x 2 * x 2 * x 2) = 0 := h0 _ 0 2 2 2 0 fun x => by simp
    have hz5 : ∫ x in sphBall 1, (4 * n 1 ^ 3 * n 2) * (x 1 * x 1 * x 1 * x 2) = 0 := h0 _ 1 1 1 2 2 fun x => by simp
    have hz6 : ∫ x in sphBall 1, (4 * n 1 * n 2 ^ 3) * (x 1 * x 2 * x 2 * x 2) = 0 := h0 _ 1 2 2 2 1 fun x => by simp
    have hz7 : ∫ x in sphBall 1, (12 * n 0 ^ 2 * n 1 * n 2) * (x 0 * x 0 * x 1 * x 2) = 0 := h0 _ 0 0 1 2 1 fun x => by simp
    have hz8 : ∫ x in sphBall 1, (12 * n 0 * n 1 ^ 2 * n 2) * (x 0 * x 1 * x 1 * x 2) = 0 := h0 _ 0 1 1 2 0 fun x => by simp
    have hz9 : ∫ x in sphBall 1, (12 * n 0 * n 1 * n 2 ^ 2) * (x 0 * x 1 * x 2 * x 2) = 0 := h0 _ 0 1 2 2 0 fun x => by simp
    have h1 := ht (4 * n 0 ^ 3 * n 1) 0 0 0 1
    have h2 := ht (4 * n 0 * n 1 ^ 3) 0 1 1 1
    have h3 := ht (4 * n 0 ^ 3 * n 2) 0 0 0 2
    have h4 := ht (4 * n 0 * n 2 ^ 3) 0 2 2 2
    have h5 := ht (4 * n 1 ^ 3 * n 2) 1 1 1 2
    have h6 := ht (4 * n 1 * n 2 ^ 3) 1 2 2 2
    have h7 := ht (12 * n 0 ^ 2 * n 1 * n 2) 0 0 1 2
    have h8 := ht (12 * n 0 * n 1 ^ 2 * n 2) 0 1 1 2
    have h9 := ht (12 * n 0 * n 1 * n 2 ^ 2) 0 1 2 2
    have h12 : IntegrableOn (fun x : E3 => (4 * n 0 ^ 3 * n 1) * (x 0 * x 0 * x 0 * x 1) +
        (4 * n 0 * n 1 ^ 3) * (x 0 * x 1 * x 1 * x 1)) (sphBall 1) volume := h1.add h2
    have h34 : IntegrableOn (fun x : E3 => (4 * n 0 ^ 3 * n 2) * (x 0 * x 0 * x 0 * x 2) +
        (4 * n 0 * n 2 ^ 3) * (x 0 * x 2 * x 2 * x 2)) (sphBall 1) volume := h3.add h4
    have h56 : IntegrableOn (fun x : E3 => (4 * n 1 ^ 3 * n 2) * (x 1 * x 1 * x 1 * x 2) +
        (4 * n 1 * n 2 ^ 3) * (x 1 * x 2 * x 2 * x 2)) (sphBall 1) volume := h5.add h6
    have h1234 : IntegrableOn (fun x : E3 => ((4 * n 0 ^ 3 * n 1) * (x 0 * x 0 * x 0 * x 1) +
        (4 * n 0 * n 1 ^ 3) * (x 0 * x 1 * x 1 * x 1)) +
        ((4 * n 0 ^ 3 * n 2) * (x 0 * x 0 * x 0 * x 2) +
        (4 * n 0 * n 2 ^ 3) * (x 0 * x 2 * x 2 * x 2))) (sphBall 1) volume := h12.add h34
    have h16 : IntegrableOn (fun x : E3 => (((4 * n 0 ^ 3 * n 1) * (x 0 * x 0 * x 0 * x 1) +
        (4 * n 0 * n 1 ^ 3) * (x 0 * x 1 * x 1 * x 1)) +
        ((4 * n 0 ^ 3 * n 2) * (x 0 * x 0 * x 0 * x 2) +
        (4 * n 0 * n 2 ^ 3) * (x 0 * x 2 * x 2 * x 2))) +
        ((4 * n 1 ^ 3 * n 2) * (x 1 * x 1 * x 1 * x 2) +
        (4 * n 1 * n 2 ^ 3) * (x 1 * x 2 * x 2 * x 2))) (sphBall 1) volume := h1234.add h56
    have h78 : IntegrableOn (fun x : E3 => (12 * n 0 ^ 2 * n 1 * n 2) * (x 0 * x 0 * x 1 * x 2) +
        (12 * n 0 * n 1 ^ 2 * n 2) * (x 0 * x 1 * x 1 * x 2)) (sphBall 1) volume := h7.add h8
    have h79 : IntegrableOn (fun x : E3 => ((12 * n 0 ^ 2 * n 1 * n 2) * (x 0 * x 0 * x 1 * x 2) +
        (12 * n 0 * n 1 ^ 2 * n 2) * (x 0 * x 1 * x 1 * x 2)) +
        (12 * n 0 * n 1 * n 2 ^ 2) * (x 0 * x 1 * x 2 * x 2)) (sphBall 1) volume := h78.add h9
    have heq : (fun x : E3 =>
        ((4 * n 0 ^ 3 * n 1 * (x 0 ^ 3 * x 1) + 4 * n 0 * n 1 ^ 3 * (x 0 * x 1 ^ 3)) +
         (4 * n 0 ^ 3 * n 2 * (x 0 ^ 3 * x 2) + 4 * n 0 * n 2 ^ 3 * (x 0 * x 2 ^ 3)) +
         (4 * n 1 ^ 3 * n 2 * (x 1 ^ 3 * x 2) + 4 * n 1 * n 2 ^ 3 * (x 1 * x 2 ^ 3))) +
        ((12 * n 0 ^ 2 * n 1 * n 2 * (x 0 ^ 2 * x 1 * x 2) +
          12 * n 0 * n 1 ^ 2 * n 2 * (x 0 * x 1 ^ 2 * x 2)) +
          12 * n 0 * n 1 * n 2 ^ 2 * (x 0 * x 1 * x 2 ^ 2))) =
      fun x : E3 =>
        ((((4 * n 0 ^ 3 * n 1) * (x 0 * x 0 * x 0 * x 1) +
          (4 * n 0 * n 1 ^ 3) * (x 0 * x 1 * x 1 * x 1)) +
          ((4 * n 0 ^ 3 * n 2) * (x 0 * x 0 * x 0 * x 2) +
          (4 * n 0 * n 2 ^ 3) * (x 0 * x 2 * x 2 * x 2))) +
          ((4 * n 1 ^ 3 * n 2) * (x 1 * x 1 * x 1 * x 2) +
          (4 * n 1 * n 2 ^ 3) * (x 1 * x 2 * x 2 * x 2))) +
        (((12 * n 0 ^ 2 * n 1 * n 2) * (x 0 * x 0 * x 1 * x 2) +
          (12 * n 0 * n 1 ^ 2 * n 2) * (x 0 * x 1 * x 1 * x 2)) +
          (12 * n 0 * n 1 * n 2 ^ 2) * (x 0 * x 1 * x 2 * x 2)) := by ext x; ring
    rw [heq, integral_add h16 h79, integral_add h1234 h56, integral_add h12 h34,
      integral_add h1 h2, integral_add h3 h4, integral_add h5 h6,
      integral_add h78 h9, integral_add h7 h8, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9]
    ring
  have heven_int : IntegrableOn (fun x : E3 =>
      ((n 0 ^ 4 * x 0 ^ 4 + n 1 ^ 4 * x 1 ^ 4) + n 2 ^ 4 * x 2 ^ 4) +
      ((6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2) + 6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) +
        6 * n 1 ^ 2 * n 2 ^ 2 * (x 1 ^ 2 * x 2 ^ 2))) (sphBall 1) volume ∧
      ∫ x in sphBall 1,
        (((n 0 ^ 4 * x 0 ^ 4 + n 1 ^ 4 * x 1 ^ 4) + n 2 ^ 4 * x 2 ^ 4) +
         ((6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2) + 6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) +
           6 * n 1 ^ 2 * n 2 ^ 2 * (x 1 ^ 2 * x 2 ^ 2))) = (4 / 35 : ℝ) * Real.pi * ‖n‖ ^ 4 := by
    have he0 : IntegrableOn (fun x : E3 => n 0 ^ 4 * x 0 ^ 4) (sphBall 1) volume :=
      ((hmono_int 0 0 0 0).const_mul (n 0 ^ 4)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have he1 : IntegrableOn (fun x : E3 => n 1 ^ 4 * x 1 ^ 4) (sphBall 1) volume :=
      ((hmono_int 1 1 1 1).const_mul (n 1 ^ 4)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have he2 : IntegrableOn (fun x : E3 => n 2 ^ 4 * x 2 ^ 4) (sphBall 1) volume :=
      ((hmono_int 2 2 2 2).const_mul (n 2 ^ 4)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hm01 : IntegrableOn (fun x : E3 => 6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 0 0 1 1).const_mul (6 * n 0 ^ 2 * n 1 ^ 2)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hm02 : IntegrableOn (fun x : E3 => 6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 0 0 2 2).const_mul (6 * n 0 ^ 2 * n 2 ^ 2)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hm12 : IntegrableOn (fun x : E3 => 6 * n 1 ^ 2 * n 2 ^ 2 * (x 1 ^ 2 * x 2 ^ 2)) (sphBall 1) volume :=
      ((hmono_int 1 1 2 2).const_mul (6 * n 1 ^ 2 * n 2 ^ 2)).congr (ae_of_all _ fun x => by dsimp only; ring)
    have he01 : IntegrableOn (fun x : E3 => n 0 ^ 4 * x 0 ^ 4 + n 1 ^ 4 * x 1 ^ 4) (sphBall 1) volume := he0.add he1
    have he012 : IntegrableOn (fun x : E3 => (n 0 ^ 4 * x 0 ^ 4 + n 1 ^ 4 * x 1 ^ 4) + n 2 ^ 4 * x 2 ^ 4)
        (sphBall 1) volume := he01.add he2
    have hm012a : IntegrableOn (fun x : E3 => 6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2) +
        6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) (sphBall 1) volume := hm01.add hm02
    have hm012 : IntegrableOn (fun x : E3 => (6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2) +
        6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) +
        6 * n 1 ^ 2 * n 2 ^ 2 * (x 1 ^ 2 * x 2 ^ 2)) (sphBall 1) volume := hm012a.add hm12
    refine ⟨he012.add hm012, ?_⟩
    rw [integral_add he012 hm012, integral_add he01 he2, integral_add he0 he1,
      integral_add hm012a hm12, integral_add hm01 hm02,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hI4_eq.1, hI4_eq.2, hI22_eq.1, hI22_eq.2, hval_4, hval_22]
    have hnsq : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    calc _ = (4 / 35 : ℝ) * Real.pi * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 := by ring
      _ = (4 / 35 : ℝ) * Real.pi * (‖n‖ ^ 2) ^ 2 := by rw [hnsq]
      _ = (4 / 35 : ℝ) * Real.pi * ‖n‖ ^ 4 := by ring
  have hfull_eq : ∫ x in sphBall 1, (inner ℝ n x) ^ 4 = (4 / 35 : ℝ) * Real.pi * ‖n‖ ^ 4 := by
    have hsplit : (fun x : E3 => (inner ℝ n x) ^ 4) = fun x =>
        (((n 0 ^ 4 * x 0 ^ 4 + n 1 ^ 4 * x 1 ^ 4) + n 2 ^ 4 * x 2 ^ 4) +
         ((6 * n 0 ^ 2 * n 1 ^ 2 * (x 0 ^ 2 * x 1 ^ 2) + 6 * n 0 ^ 2 * n 2 ^ 2 * (x 0 ^ 2 * x 2 ^ 2)) +
           6 * n 1 ^ 2 * n 2 ^ 2 * (x 1 ^ 2 * x 2 ^ 2))) +
        (((4 * n 0 ^ 3 * n 1 * (x 0 ^ 3 * x 1) + 4 * n 0 * n 1 ^ 3 * (x 0 * x 1 ^ 3)) +
          (4 * n 0 ^ 3 * n 2 * (x 0 ^ 3 * x 2) + 4 * n 0 * n 2 ^ 3 * (x 0 * x 2 ^ 3)) +
          (4 * n 1 ^ 3 * n 2 * (x 1 ^ 3 * x 2) + 4 * n 1 * n 2 ^ 3 * (x 1 * x 2 ^ 3))) +
         ((12 * n 0 ^ 2 * n 1 * n 2 * (x 0 ^ 2 * x 1 * x 2) +
           12 * n 0 * n 1 ^ 2 * n 2 * (x 0 * x 1 ^ 2 * x 2)) +
           12 * n 0 * n 1 * n 2 ^ 2 * (x 0 * x 1 * x 2 ^ 2))) := by
      ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring
    have hodd_int : IntegrableOn (fun x : E3 =>
        ((4 * n 0 ^ 3 * n 1 * (x 0 ^ 3 * x 1) + 4 * n 0 * n 1 ^ 3 * (x 0 * x 1 ^ 3)) +
         (4 * n 0 ^ 3 * n 2 * (x 0 ^ 3 * x 2) + 4 * n 0 * n 2 ^ 3 * (x 0 * x 2 ^ 3)) +
         (4 * n 1 ^ 3 * n 2 * (x 1 ^ 3 * x 2) + 4 * n 1 * n 2 ^ 3 * (x 1 * x 2 ^ 3))) +
        ((12 * n 0 ^ 2 * n 1 * n 2 * (x 0 ^ 2 * x 1 * x 2) +
          12 * n 0 * n 1 ^ 2 * n 2 * (x 0 * x 1 ^ 2 * x 2)) +
          12 * n 0 * n 1 * n 2 ^ 2 * (x 0 * x 1 * x 2 ^ 2))) (sphBall 1) volume := by
      have htot := (integrable_indicator_iff hball_meas).mp hint_pow4
      have hdiff := htot.sub heven_int.1
      refine hdiff.congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.sub_apply]
      have hx := congrFun hsplit x
      linarith
    rw [hsplit, integral_add heven_int.1 hodd_int, heven_int.2, hodd_sum, add_zero]
  linarith

/-- **Actual 3D Exterior Dipole Deviatoric Integral (Theorem 7(a), Eq. 3.26):**
For any `μ₀ > 0`, `R_* > 0`, `B_eq : ℝ`, and unit dipole axis `n ∈ S²`,
`∫_{r > R_*} (|B_⊥|² - 2 B_∥²) / μ₀ dV = -(8π / 15) B_eq² R_*³ / μ₀`
for `B = extDipoleField R_* B_eq n`. -/
theorem integral_extDipoleField_deviatoric {μ₀ R_star B_eq : ℝ} (hμ : 0 < μ₀) (hR : 0 < R_star)
    {n : E3} (hn : ‖n‖ = 1) :
    let B := extDipoleField R_star B_eq n
    ∫ x in {x : E3 | R_star < ‖x‖},
      (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ =
      -(8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) := by
  dsimp only
  let B := extDipoleField R_star B_eq n
  have hext_meas : MeasurableSet {x : E3 | R_star < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  -- Pointwise formula on `{r > 0}`: `(|B_⊥|² - 2 B_∥²) / μ₀ = -(B_eq² R_*⁶ / (μ₀ r⁶)) (27 u⁴ - 21 u² + 2)`
  have hpt : ∀ x : E3, 0 < ‖x‖ →
      (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ =
        -(B_eq ^ 2 * R_star ^ 6 / (μ₀ * ‖x‖ ^ 6)) *
          (27 * (inner ℝ n (eR x)) ^ 4 - 21 * (inner ℝ n (eR x)) ^ 2 + 2) := fun x hx => by
    have heR1 : ‖eR x‖ = 1 := norm_eR hx
    have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2 =
        ‖B x‖ ^ 2 - 3 * (inner ℝ (B x) n) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
    rw [hpyth]
    let s := B_eq * (R_star / ‖x‖) ^ 3
    let u := inner ℝ n (eR x)
    have hB_sq : ‖B x‖ ^ 2 = s ^ 2 * (3 * u ^ 2 + 1) := by
      dsimp only [B, extDipoleField, s, u]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, heR1,
        mul_one, Real.norm_eq_abs, sq_abs, hn, inner_smul_left, RCLike.conj_to_real, real_inner_comm (eR x) n]
      ring
    have hBn : inner ℝ (B x) n = s * (3 * u ^ 2 - 1) := by
      dsimp only [B, extDipoleField, s, u]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (eR x) n, real_inner_self_eq_norm_sq, hn]
      ring
    rw [hB_sq, hBn]
    dsimp only [s, u]
    field_simp [hμ.ne', hx.ne']
    ring
  -- Integrability via `integrable_ext_inv_pow6` (re-proved inline from `dipole_exterior_lower_bound` trick)
  have hint : Integrable ({x : E3 | R_star < ‖x‖}.indicator fun x : E3 =>
      (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) volume := by
    have hB_meas : Measurable B := by
      dsimp only [B, extDipoleField]
      have heR_m : Measurable eR := (measurable_const.div continuous_norm.measurable).smul measurable_id
      have h1 : Measurable (fun x : E3 => B_eq * (R_star / ‖x‖) ^ 3) :=
        measurable_const.mul ((measurable_const.div continuous_norm.measurable).pow_const 3)
      have h2 : Measurable (fun x : E3 => 3 * inner ℝ n (eR x)) :=
        measurable_const.mul ((innerSL ℝ n).continuous.measurable.comp heR_m)
      exact h1.smul ((h2.smul heR_m).sub measurable_const)
    have hmeas : AEStronglyMeasurable ({x : E3 | R_star < ‖x‖}.indicator fun x : E3 =>
        (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) volume := by
      have hm1 : Measurable (fun x : E3 => inner ℝ (B x) n) := by
        have hfn : (fun x : E3 => inner ℝ (B x) n) = fun x => inner ℝ n (B x) :=
          funext fun x => real_inner_comm n (B x)
        rw [hfn]; exact (innerSL ℝ n).continuous.measurable.comp hB_meas
      have hm2 : Measurable (fun x : E3 =>
          (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) :=
        (((hB_meas.sub (hm1.smul measurable_const)).norm.pow_const 2).sub
          (measurable_const.mul (hm1.pow_const 2))).div_const μ₀
      exact (hm2.indicator hext_meas).aestronglyMeasurable
    -- Dominate by `50 * B_eq² * R_*⁶ / μ₀ * (1 / ‖x‖⁶)` via `integral_eq_integral_toSphere`?
    -- Actually prove `Integrable ({R_* < ‖x‖}.indicator (1/‖x‖⁶))` directly using `integral_sphShell_radial`?
    -- Even faster: use `MemLp` of `fun x => if R_star < ‖x‖ then (1/‖x‖³) else 0` via `MeasureTheory.integrable_of_norm_sub_le`?
    -- Wait: we can just compute the `lintegral` via `homeomorphUnitSphereProd` in 15 lines!
    have hinv6 : Integrable ({x : E3 | R_star < ‖x‖}.indicator fun x : E3 => 1 / ‖x‖ ^ 6) volume := by
      have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
      have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      refine ⟨((measurable_const.div (continuous_norm.measurable.pow_const 6)).indicator hext_meas).aestronglyMeasurable, ?_⟩
      have heq_f : ∀ x : E3, ‖({x : E3 | R_star < ‖x‖}.indicator fun y : E3 => 1 / ‖y‖ ^ 6) x‖ₑ =
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖) := fun x => by
        by_cases hx : R_star < ‖x‖
        · rw [Set.indicator_of_mem (s := {x : E3 | R_star < ‖x‖}) hx,
            Set.indicator_of_mem (s := Set.Ioi R_star) hx,
            Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 1 / ‖x‖ ^ 6)]
        · rw [Set.indicator_of_notMem (s := {x : E3 | R_star < ‖x‖}) hx,
            Set.indicator_of_notMem (s := Set.Ioi R_star) hx, eNorm_zero, ENNReal.ofReal_zero]
      rw [HasFiniteIntegral]; simp_rw [heq_f]
      have hcompl_eq : ∫⁻ x : E3, ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖) =
          ∫⁻ x : ({(0 : E3)}ᶜ : Set E3), ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) ‖x.val‖)
            ∂((volume : Measure E3).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton (0 : E3)).compl
            (fun x : E3 => ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) ‖x‖)),
          restrict_compl_singleton]
      rw [hcompl_eq]
      have hcomp := hmp.lintegral_comp_emb (homeomorphUnitSphereProd E3).measurableEmbedding
        (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) p.2.val))
      have hcongr : ∀ x : ({(0 : E3)}ᶜ : Set E3),
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) ‖x.val‖) =
            ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) (homeomorphUnitSphereProd E3 x).2.val) :=
        fun x => by simp [homeomorphUnitSphereProd]
      simp_rw [hcongr]
      have hmp_m : Measurable (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun r : ℝ => 1 / r ^ 6) p.2.val)) :=
        (((measurable_const.div (measurable_id.pow_const 6)).indicator measurableSet_Ioi).comp
          (measurable_subtypeVal.comp measurable_snd)).ennreal_ofReal
      rw [hcomp, lintegral_prod _ hmp_m.aemeasurable]
      simp only [Measure.volumeIoiPow, hdim, Nat.reduceSub]
      have hS_fin : (volume : Measure E3).toSphere Set.univ < ⊤ := by
        rw [Measure.toSphere_apply_univ, hdim]; exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
      have hrad_int : IntegrableOn (fun r : ℝ => r ^ (-4 : ℝ)) (Set.Ioi R_star) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR
      have hm1 : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) :=
        (measurable_subtypeVal.pow_const 2).ennreal_ofReal
      have hm2 : Measurable (fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => 1 / s ^ 6) r.val)) :=
        (((measurable_const.div (measurable_id.pow_const 6)).indicator measurableSet_Ioi).comp
          measurable_subtypeVal).ennreal_ofReal
      have hrad_lt : ∫⁻ r : Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => 1 / s ^ 6) r.val)
            ∂(volume.comap Subtype.val).withDensity (fun r => ENNReal.ofReal (r.val ^ 2)) < ⊤ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hm1.aemeasurable hm2.aemeasurable]
        have hmul_eq : ∀ r : Set.Ioi (0 : ℝ),
            ((fun s : Set.Ioi (0 : ℝ) => ENNReal.ofReal (s.val ^ 2)) *
              fun s : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((Set.Ioi R_star).indicator (fun t : ℝ => 1 / t ^ 6) s.val)) r =
              ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) r.val) := fun r => by
          dsimp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          by_cases hr : R_star < r.val
          · rw [Set.indicator_of_mem (s := Set.Ioi R_star) hr, Set.indicator_of_mem (s := Set.Ioi R_star) hr]
            have hr_pos : 0 < r.val := lt_trans hR hr
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
            field_simp [hr_pos.ne']
          · rw [Set.indicator_of_notMem (s := Set.Ioi R_star) hr, Set.indicator_of_notMem (s := Set.Ioi R_star) hr, mul_zero]
        rw [lintegral_congr hmul_eq,
          lintegral_subtype_comap measurableSet_Ioi
            (fun x : ℝ => ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x))]
        have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hrad_int).2
        have h2 : ∫⁻ x : ℝ in Set.Ioi 0, ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x) ≤
            ∫⁻ x : ℝ, ‖(Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x‖ₑ := by
          calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x) :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ x : ℝ, ‖(Set.Ioi R_star).indicator (fun s : ℝ => s ^ (-4 : ℝ)) x‖ₑ := by
                refine lintegral_congr fun x => ?_
                by_cases hx : R_star < x
                · rw [Set.indicator_of_mem (s := Set.Ioi R_star) hx,
                    Real.eNorm_eq_ofReal (Real.rpow_nonneg (lt_trans hR hx).le _)]
                · rw [Set.indicator_of_notMem (s := Set.Ioi R_star) hx]; simp
        exact lt_of_le_of_lt h2 h1
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hrad_lt hS_fin
    refine (hinv6.const_mul (50 * B_eq ^ 2 * R_star ^ 6 / μ₀)).mono' hmeas (ae_of_all _ fun x => ?_)
    by_cases hx : R_star < ‖x‖
    · rw [Set.indicator_of_mem (s := {x : E3 | R_star < ‖x‖}) hx,
        Set.indicator_of_mem (s := {x : E3 | R_star < ‖x‖}) hx,
        hpt x (lt_trans hR hx), Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hu : |inner ℝ n (eR x)| ≤ 1 := by
        simpa [hn, norm_eR (lt_trans hR hx)] using abs_real_inner_le_norm n (eR x)
      have hu2 : (inner ℝ n (eR x)) ^ 2 ≤ 1 := by nlinarith [sq_abs (inner ℝ n (eR x)), abs_nonneg (inner ℝ n (eR x))]
      have hu4 : (inner ℝ n (eR x)) ^ 4 ≤ 1 := by nlinarith [sq_nonneg ((inner ℝ n (eR x)) ^ 2)]
      have hpoly : |27 * (inner ℝ n (eR x)) ^ 4 - 21 * (inner ℝ n (eR x)) ^ 2 + 2| ≤ 50 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (inner ℝ n (eR x))]
      calc B_eq ^ 2 * R_star ^ 6 / (μ₀ * ‖x‖ ^ 6) *
            |27 * (inner ℝ n (eR x)) ^ 4 - 21 * (inner ℝ n (eR x)) ^ 2 + 2|
          ≤ B_eq ^ 2 * R_star ^ 6 / (μ₀ * ‖x‖ ^ 6) * 50 :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = 50 * B_eq ^ 2 * R_star ^ 6 / μ₀ * (1 / ‖x‖ ^ 6) := by ring
    · rw [Set.indicator_of_notMem (s := {x : E3 | R_star < ‖x‖}) hx,
        Set.indicator_of_notMem (s := {x : E3 | R_star < ‖x‖}) hx]; simp
  -- Evaluate via `integral_eq_integral_toSphere`, `integral_toSphere_inner_pow4`, and `integral_toSphere_inner_sq`!
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have : IsFiniteMeasure μS := by
    refine ⟨?_⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  have hS_val : ∫ uS : Metric.sphere (0 : E3) 1,
      (27 * (inner ℝ n uS.val) ^ 4 - 21 * (inner ℝ n uS.val) ^ 2 + 2) ∂μS = 8 * Real.pi / 5 := by
    have h4 : Integrable (fun uS : Metric.sphere (0 : E3) 1 => 27 * (inner ℝ n uS.val) ^ 4) μS :=
      (continuous_const.mul (((innerSL ℝ n).continuous.comp continuous_subtypeVal).pow 4)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun uS : Metric.sphere (0 : E3) 1 => 21 * (inner ℝ n uS.val) ^ 2) μS :=
      (continuous_const.mul (((innerSL ℝ n).continuous.comp continuous_subtypeVal).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : Integrable (fun uS : Metric.sphere (0 : E3) 1 =>
        27 * (inner ℝ n uS.val) ^ 4 - 21 * (inner ℝ n uS.val) ^ 2) μS := h4.sub h2
    rw [integral_add hsub (integrable_const _), integral_sub h4 h2,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      integral_toSphere_inner_pow4 n, integral_toSphere_inner_sq n, hn,
      show μS.real Set.univ = 4 * Real.pi from toSphere_real_univ_E3]
    norm_num; ring
  rw [← integral_indicator hext_meas, integral_eq_integral_toSphere hint]
  have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1,
        ({x : E3 | R_star < ‖x‖}.indicator fun x =>
          (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) (r • uS.val) ∂μS =
        (Set.Ioi R_star).indicator
          (fun s => (-(8 * Real.pi / 5) * (B_eq ^ 2 * R_star ^ 6 / μ₀)) * s ^ (-4 : ℝ)) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
    by_cases hgt : R_star < r
    · rw [Set.indicator_of_mem (s := Set.Ioi R_star) hgt]
      have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
          ({x : E3 | R_star < ‖x‖}.indicator fun x =>
            (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) (r • uS.val) =
            -(B_eq ^ 2 * R_star ^ 6 / (μ₀ * r ^ 6)) *
              (27 * (inner ℝ n uS.val) ^ 4 - 21 * (inner ℝ n uS.val) ^ 2 + 2) := fun uS => by
        rw [Set.indicator_of_mem (s := {x : E3 | R_star < ‖x‖}) (by change R_star < ‖r • uS.val‖; rw [hnorm uS]; exact hgt),
          hpt (r • uS.val) (by rw [hnorm uS]; exact hr_pos), hnorm uS]
        have heR : eR (r • uS.val) = uS.val := by
          unfold eR; rw [hnorm uS, smul_smul, one_div_mul_cancel hr_pos.ne', one_smul]
        rw [heR]
      simp_rw [hcongr, integral_const_mul, hS_val]
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      field_simp [hμ.ne', hr_pos.ne']
    · rw [Set.indicator_of_notMem (s := Set.Ioi R_star) hgt]
      have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
          ({x : E3 | R_star < ‖x‖}.indicator fun x =>
            (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) (r • uS.val) = 0 := fun uS =>
        Set.indicator_of_notMem (s := {x : E3 | R_star < ‖x‖})
          (by change ¬ R_star < ‖r • uS.val‖; rw [hnorm uS]; exact hgt) _
      simp_rw [hcongr, integral_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice,
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr fun r hr => lt_trans hR hr,
    integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR]
  have h1 : (-4 : ℝ) + 1 = -3 := by norm_num
  have h2 : R_star ^ (-3 : ℝ) = (R_star ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [h1, h2]; field_simp [hμ.ne', hR.ne']; ring

/-! ## 2. Theorem 7(c): Newtonian Poisson Self-Gravity Maxwell Tensor Weak Identity -/

/-- **Poisson Self-Gravity Maxwell Stress Weak Identity (Theorem 7(c), discharges `hTG_weak`):**
For any `G > 0`, `Φ ∈ C²(ℝ³)`, and `ρ_m : E3 → ℝ` satisfying Poisson's equation
`ΔΦ = 4πG ρ_m`, letting `g = -∇Φ` and `f_grav = ρ_m ∇Φ`, every `φ ∈ C^∞_c(ℝ³; ℝ³)` satisfies
`∫ T_G(g) : D(φ) dV = ∫ ⟪f_grav, φ⟫ dV`. -/
theorem gravMaxwell_weak_of_poisson {G : ℝ} (hG : 0 < G) {Φ : E3 → ℝ} {ρm : E3 → ℝ}
    (hΦ : ContDiff ℝ 2 Φ)
    (hPoisson : ∀ x : E3, lap3 Φ x = 4 * Real.pi * G * ρm x)
    (φ : E3 → E3) (hφ_sm : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    let g : E3 → E3 := fun x => -grad3 Φ x
    ∫ x : E3, frobInner (gravMaxwellTensor G (g x)) (symGrad φ x) =
      ∫ x : E3, inner ℝ (ρm x • grad3 Φ x) (φ x) := by
  dsimp only
  let g : E3 → E3 := fun x => -grad3 Φ x
  have hpiG : 0 < 4 * Real.pi * G := by positivity
  have hdp_cd : ∀ k : Fin 3, ContDiff ℝ 1 (partialDeriv k Φ) := fun k => by
    unfold partialDeriv
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (hΦ.fderiv_right (by norm_num))
  have hgk_eq : ∀ (k : Fin 3) (x : E3), g x k = -partialDeriv k Φ x := fun k x => by
    simp [g, grad3]
  have hgk_cd : ∀ k : Fin 3, ContDiff ℝ 1 (fun x => g x k) := fun k => by
    have hfn : (fun x => g x k) = fun x => -partialDeriv k Φ x := funext (hgk_eq k)
    rw [hfn]; exact (hdp_cd k).neg
  have hTG_cd : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => gravMaxwellTensor G (g x) i j) := fun i j => by
    have hnorm_cd : ContDiff ℝ 1 (fun x => ‖g x‖ ^ 2) := by
      have hfn : (fun x => ‖g x‖ ^ 2) = fun x => g x 0 ^ 2 + g x 1 ^ 2 + g x 2 ^ 2 := by
        ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [hfn]; exact (((hgk_cd 0).pow 2).add ((hgk_cd 1).pow 2)).add ((hgk_cd 2).pow 2)
    unfold gravMaxwellTensor
    simp only [Matrix.of_apply]
    exact contDiff_const.mul (((hgk_cd i).mul (hgk_cd j)).sub
      ((contDiff_const.mul hnorm_cd).mul contDiff_const))
  have hφk_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => φ x i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ_sm).of_le (by simp)
  have hφk_supp : ∀ i : Fin 3, HasCompactSupport (fun x => φ x i) := fun i =>
    hφ_supp.comp_left (g := fun v : E3 => v i) rfl
  -- Symmetry of mixed partials of `Φ`: `∂_a ∂_b Φ = ∂_b ∂_a Φ`
  have hsymm : ∀ (a b : Fin 3) (x : E3),
      partialDeriv a (partialDeriv b Φ) x = partialDeriv b (partialDeriv a Φ) x := fun a b x => by
    have hbil : fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
      hΦ.contDiffAt.isSymmSndFDerivAt (by simp) _ _
    have hcomp : ∀ (p q : Fin 3), partialDeriv p (partialDeriv q Φ) x =
        fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q => by
      unfold partialDeriv
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
        (hΦ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have hfd := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp x
        hfd1.hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))) ∘ fderiv ℝ Φ) x
        (EuclideanSpace.single p 1) = _
      rw [hfd.fderiv]; rfl
    rw [hcomp a b, hcomp b a, hbil]
  -- Pointwise divergence identity: `∑ j, ∂_j (T_G i j) x = -ρm x * ∂_i Φ x`
  have hdiv_TG : ∀ (i : Fin 3) (x : E3),
      partialDeriv 0 (fun y => gravMaxwellTensor G (g y) i 0) x +
      partialDeriv 1 (fun y => gravMaxwellTensor G (g y) i 1) x +
      partialDeriv 2 (fun y => gravMaxwellTensor G (g y) i 2) x =
        -(ρm x * partialDeriv i Φ x) := by
    intro i x
    have hder_entry : ∀ j : Fin 3,
        partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x =
          -(1 / (4 * Real.pi * G)) *
            (partialDeriv j (partialDeriv i Φ) x * partialDeriv j Φ x +
             partialDeriv i Φ x * partialDeriv j (partialDeriv j Φ) x -
             (if i = j then
               partialDeriv 0 Φ x * partialDeriv j (partialDeriv 0 Φ) x +
               partialDeriv 1 Φ x * partialDeriv j (partialDeriv 1 Φ) x +
               partialDeriv 2 Φ x * partialDeriv j (partialDeriv 2 Φ) x
              else 0)) := fun j => by
      have hfn : (fun y => gravMaxwellTensor G (g y) i j) = fun y =>
          -(1 / (4 * Real.pi * G)) *
            (partialDeriv i Φ y * partialDeriv j Φ y -
              (1 / 2 : ℝ) * (partialDeriv 0 Φ y ^ 2 + partialDeriv 1 Φ y ^ 2 + partialDeriv 2 Φ y ^ 2) *
                (if i = j then 1 else 0)) := by
        ext y
        have hnsq : ‖g y‖ ^ 2 = partialDeriv 0 Φ y ^ 2 + partialDeriv 1 Φ y ^ 2 + partialDeriv 2 Φ y ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [g, grad3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        simp [gravMaxwellTensor, Matrix.of_apply, hgk_eq, hnsq]
      rw [hfn]
      have hd := fun k : Fin 3 => ((hdp_cd k).differentiable (by simp) x).hasFDerivAt
      have hprod := (hd i).mul (hd j)
      have hsq : ∀ k : Fin 3, HasFDerivAt (fun y => partialDeriv k Φ y ^ 2)
          ((2 * partialDeriv k Φ x) • fderiv ℝ (partialDeriv k Φ) x) x := fun k => by
        convert (hd k).pow 2 using 1; ext w; simp
      have hsum_sq := ((hsq 0).add (hsq 1)).add (hsq 2)
      have hall : HasFDerivAt (fun y => -(1 / (4 * Real.pi * G)) *
          (partialDeriv i Φ y * partialDeriv j Φ y -
            (1 / 2 : ℝ) * (partialDeriv 0 Φ y ^ 2 + partialDeriv 1 Φ y ^ 2 + partialDeriv 2 Φ y ^ 2) *
              (if i = j then (1 : ℝ) else 0))) _ x :=
        (hprod.sub ((hsum_sq.const_mul (1 / 2 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0))).const_mul
          (-(1 / (4 * Real.pi * G)))
      change fderiv ℝ _ x (EuclideanSpace.single j 1) = _
      rw [hall.fderiv]
      change -(1 / (4 * Real.pi * G)) *
        ((partialDeriv i Φ x * fderiv ℝ (partialDeriv j Φ) x (EuclideanSpace.single j 1) +
          partialDeriv j Φ x * fderiv ℝ (partialDeriv i Φ) x (EuclideanSpace.single j 1)) -
          (if i = j then (1 : ℝ) else 0) * ((1 / 2 : ℝ) *
            (2 * partialDeriv 0 Φ x * fderiv ℝ (partialDeriv 0 Φ) x (EuclideanSpace.single j 1) +
             2 * partialDeriv 1 Φ x * fderiv ℝ (partialDeriv 1 Φ) x (EuclideanSpace.single j 1) +
             2 * partialDeriv 2 Φ x * fderiv ℝ (partialDeriv 2 Φ) x (EuclideanSpace.single j 1)))) = _
      unfold partialDeriv
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [hder_entry 0, hder_entry 1, hder_entry 2]
    have hP : partialDeriv 0 (partialDeriv 0 Φ) x + partialDeriv 1 (partialDeriv 1 Φ) x +
        partialDeriv 2 (partialDeriv 2 Φ) x = 4 * Real.pi * G * ρm x := by
      simpa [lap3, Fin.sum_univ_three] using hPoisson x
    match i with
    | 0 =>
      simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
      rw [hsymm 1 0 x, hsymm 2 0 x]
      have hsimp : -(1 / (4 * Real.pi * G)) *
          (partialDeriv 0 Φ x * (partialDeriv 0 (partialDeriv 0 Φ) x +
            partialDeriv 1 (partialDeriv 1 Φ) x + partialDeriv 2 (partialDeriv 2 Φ) x)) =
          -(ρm x * partialDeriv 0 Φ x) := by rw [hP]; field_simp [hpiG.ne']
      linear_combination hsimp
    | 1 =>
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
      rw [hsymm 0 1 x, hsymm 2 1 x]
      have hsimp : -(1 / (4 * Real.pi * G)) *
          (partialDeriv 1 Φ x * (partialDeriv 0 (partialDeriv 0 Φ) x +
            partialDeriv 1 (partialDeriv 1 Φ) x + partialDeriv 2 (partialDeriv 2 Φ) x)) =
          -(ρm x * partialDeriv 1 Φ x) := by rw [hP]; field_simp [hpiG.ne']
      linear_combination hsimp
    | 2 =>
      simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [hsymm 0 2 x, hsymm 1 2 x]
      have hsimp : -(1 / (4 * Real.pi * G)) *
          (partialDeriv 2 Φ x * (partialDeriv 0 (partialDeriv 0 Φ) x +
            partialDeriv 1 (partialDeriv 1 Φ) x + partialDeriv 2 (partialDeriv 2 Φ) x)) =
          -(ρm x * partialDeriv 2 Φ x) := by rw [hP]; field_simp [hpiG.ne']
      linear_combination hsimp
  -- Integration by parts on each `(i, j)` term using `integral_partialDeriv_eq_zero`!
  have hterm_ibp : ∀ i j : Fin 3,
      ∫ x : E3, gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x =
        -∫ x : E3, partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x * φ x i := fun i j => by
    have hprod_cd := (hTG_cd i j).mul (hφk_cd i)
    have h0 := integral_partialDeriv_eq_zero j hprod_cd (hφk_supp i).mul_left
    have hrule : ∀ x : E3, partialDeriv j (fun y => gravMaxwellTensor G (g y) i j * φ y i) x =
        partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x * φ x i +
          gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x := fun x => by
      have hmul := ((hTG_cd i j).differentiable (by simp) x).hasFDerivAt.mul
        ((hφk_cd i).differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((fun y => gravMaxwellTensor G (g y) i j) * fun y => φ y i) x
        (EuclideanSpace.single j 1) = _
      rw [hmul.fderiv]; simp [partialDeriv]; ring
    have hint1 : Integrable (fun x => partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x * φ x i) volume := by
      have hc : Continuous (partialDeriv j (fun y => gravMaxwellTensor G (g y) i j)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous).comp
          ((hTG_cd i j).continuous_fderiv (by simp))
      exact (hc.mul (hφk_cd i).continuous).integrable_of_hasCompactSupport (hφk_supp i).mul_left
    have hint2 : Integrable (fun x => gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x) volume := by
      have hc : Continuous (partialDeriv j (fun y => φ y i)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous).comp
          ((hφk_cd i).continuous_fderiv (by simp))
      have hs : HasCompactSupport (partialDeriv j (fun y => φ y i)) :=
        ((hφk_supp i).fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl
      exact ((hTG_cd i j).continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left
    rw [show (fun x => partialDeriv j (fun y => gravMaxwellTensor G (g y) i j * φ y i) x) =
        fun x => partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x * φ x i +
          gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x from funext hrule,
      integral_add hint1 hint2] at h0
    linarith
  -- Assemble `∫ T_G : D(φ) = ∑_i ∑_j ∫ T_G i j * ∂_j φ_i = ∑_i ∫ ρm * ∂_i Φ * φ_i = ∫ ⟪ρm ∇Φ, φ⟫`!
  have hTG_sym : ∀ (x : E3) (i j : Fin 3), gravMaxwellTensor G (g x) i j = gravMaxwellTensor G (g x) j i :=
    fun x i j => by simp [gravMaxwellTensor, Matrix.of_apply, mul_comm, eq_comm]
  have hφ_comp : ∀ (x : E3) (i j : Fin 3),
      fderiv ℝ φ x (EuclideanSpace.single j 1) i = partialDeriv j (fun y => φ y i) x := fun x i j => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hφ_sm.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ φ x (EuclideanSpace.single j 1) i =
      fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ φ) x (EuclideanSpace.single j 1)
    rw [h1.fderiv]; rfl
  have hfrob_eq : ∀ x : E3, frobInner (gravMaxwellTensor G (g x)) (symGrad φ x) =
      let f := fun i j => gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x
      ((f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2)) + (f 2 0 + f 2 1 + f 2 2) := fun x => by
    unfold frobInner symGrad
    simp only [Matrix.of_apply, Fin.sum_univ_three, hφ_comp]
    rw [hTG_sym x 1 0, hTG_sym x 2 0, hTG_sym x 2 1]; ring
  have hint_ij : ∀ i j : Fin 3,
      Integrable (fun x => gravMaxwellTensor G (g x) i j * partialDeriv j (fun y => φ y i) x) volume := fun i j => by
    have hc : Continuous (partialDeriv j (fun y => φ y i)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous).comp
        ((hφk_cd i).continuous_fderiv (by simp))
    have hs : HasCompactSupport (partialDeriv j (fun y => φ y i)) :=
      ((hφk_supp i).fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl
    exact ((hTG_cd i j).continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hint_dij : ∀ i j : Fin 3,
      Integrable (fun x => partialDeriv j (fun y => gravMaxwellTensor G (g y) i j) x * φ x i) volume := fun i j => by
    have hc : Continuous (partialDeriv j (fun y => gravMaxwellTensor G (g y) i j)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous).comp
        ((hTG_cd i j).continuous_fderiv (by simp))
    exact (hc.mul (hφk_cd i).continuous).integrable_of_hasCompactSupport (hφk_supp i).mul_left
  have hrow : ∀ i : Fin 3,
      (∫ x, gravMaxwellTensor G (g x) i 0 * partialDeriv 0 (fun y => φ y i) x) +
      (∫ x, gravMaxwellTensor G (g x) i 1 * partialDeriv 1 (fun y => φ y i) x) +
      (∫ x, gravMaxwellTensor G (g x) i 2 * partialDeriv 2 (fun y => φ y i) x) =
        ∫ x, ρm x * partialDeriv i Φ x * φ x i := fun i => by
    rw [hterm_ibp i 0, hterm_ibp i 1, hterm_ibp i 2]
    have h01 : Integrable (fun x =>
        partialDeriv 0 (fun y => gravMaxwellTensor G (g y) i 0) x * φ x i +
        partialDeriv 1 (fun y => gravMaxwellTensor G (g y) i 1) x * φ x i) volume :=
      (hint_dij i 0).add (hint_dij i 1)
    have hsum : (∫ x, partialDeriv 0 (fun y => gravMaxwellTensor G (g y) i 0) x * φ x i) +
        (∫ x, partialDeriv 1 (fun y => gravMaxwellTensor G (g y) i 1) x * φ x i) +
        (∫ x, partialDeriv 2 (fun y => gravMaxwellTensor G (g y) i 2) x * φ x i) =
        -∫ x, ρm x * partialDeriv i Φ x * φ x i := by
      rw [← integral_add (hint_dij i 0) (hint_dij i 1), ← integral_add h01 (hint_dij i 2), ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hd := hdiv_TG i x
      calc _ = (partialDeriv 0 (fun y => gravMaxwellTensor G (g y) i 0) x +
                partialDeriv 1 (fun y => gravMaxwellTensor G (g y) i 1) x +
                partialDeriv 2 (fun y => gravMaxwellTensor G (g y) i 2) x) * φ x i := by ring
        _ = -(ρm x * partialDeriv i Φ x * φ x i) := by rw [hd]; ring
    linarith
  have hrow_int : ∀ i : Fin 3, Integrable (fun x => ρm x * partialDeriv i Φ x * φ x i) volume := fun i => by
    have h01 : Integrable (fun x =>
        partialDeriv 0 (fun y => gravMaxwellTensor G (g y) i 0) x * φ x i +
        partialDeriv 1 (fun y => gravMaxwellTensor G (g y) i 1) x * φ x i) volume :=
      (hint_dij i 0).add (hint_dij i 1)
    refine ((h01.add (hint_dij i 2)).neg).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.neg_apply, Pi.add_apply]
    linear_combination -(φ x i) * hdiv_TG i x
  have hL0 := ((hint_ij 0 0).add (hint_ij 0 1)).add (hint_ij 0 2)
  have hL1 := ((hint_ij 1 0).add (hint_ij 1 1)).add (hint_ij 1 2)
  have hL2 := ((hint_ij 2 0).add (hint_ij 2 1)).add (hint_ij 2 2)
  have hL0a : Integrable (fun x =>
      gravMaxwellTensor G (g x) 0 0 * partialDeriv 0 (fun y => φ y 0) x +
      gravMaxwellTensor G (g x) 0 1 * partialDeriv 1 (fun y => φ y 0) x) volume := (hint_ij 0 0).add (hint_ij 0 1)
  have hL1a : Integrable (fun x =>
      gravMaxwellTensor G (g x) 1 0 * partialDeriv 0 (fun y => φ y 1) x +
      gravMaxwellTensor G (g x) 1 1 * partialDeriv 1 (fun y => φ y 1) x) volume := (hint_ij 1 0).add (hint_ij 1 1)
  have hL2a : Integrable (fun x =>
      gravMaxwellTensor G (g x) 2 0 * partialDeriv 0 (fun y => φ y 2) x +
      gravMaxwellTensor G (g x) 2 1 * partialDeriv 1 (fun y => φ y 2) x) volume := (hint_ij 2 0).add (hint_ij 2 1)
  have hL0b : Integrable (fun x =>
      gravMaxwellTensor G (g x) 0 0 * partialDeriv 0 (fun y => φ y 0) x +
      gravMaxwellTensor G (g x) 0 1 * partialDeriv 1 (fun y => φ y 0) x +
      gravMaxwellTensor G (g x) 0 2 * partialDeriv 2 (fun y => φ y 0) x) volume := hL0a.add (hint_ij 0 2)
  have hL1b : Integrable (fun x =>
      gravMaxwellTensor G (g x) 1 0 * partialDeriv 0 (fun y => φ y 1) x +
      gravMaxwellTensor G (g x) 1 1 * partialDeriv 1 (fun y => φ y 1) x +
      gravMaxwellTensor G (g x) 1 2 * partialDeriv 2 (fun y => φ y 1) x) volume := hL1a.add (hint_ij 1 2)
  have hL2b : Integrable (fun x =>
      gravMaxwellTensor G (g x) 2 0 * partialDeriv 0 (fun y => φ y 2) x +
      gravMaxwellTensor G (g x) 2 1 * partialDeriv 1 (fun y => φ y 2) x +
      gravMaxwellTensor G (g x) 2 2 * partialDeriv 2 (fun y => φ y 2) x) volume := hL2a.add (hint_ij 2 2)
  have hL01b : Integrable (fun x =>
      (gravMaxwellTensor G (g x) 0 0 * partialDeriv 0 (fun y => φ y 0) x +
       gravMaxwellTensor G (g x) 0 1 * partialDeriv 1 (fun y => φ y 0) x +
       gravMaxwellTensor G (g x) 0 2 * partialDeriv 2 (fun y => φ y 0) x) +
      (gravMaxwellTensor G (g x) 1 0 * partialDeriv 0 (fun y => φ y 1) x +
       gravMaxwellTensor G (g x) 1 1 * partialDeriv 1 (fun y => φ y 1) x +
       gravMaxwellTensor G (g x) 1 2 * partialDeriv 2 (fun y => φ y 1) x)) volume := hL0b.add hL1b
  have hR_fn : (fun x => inner ℝ (ρm x • grad3 Φ x) (φ x)) = fun x =>
      (ρm x * partialDeriv 0 Φ x * φ x 0 + ρm x * partialDeriv 1 Φ x * φ x 1) +
        ρm x * partialDeriv 2 Φ x * φ x 2 := by
    ext x
    simp only [grad3, inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three]
    ring
  have hR01 : Integrable (fun x => ρm x * partialDeriv 0 Φ x * φ x 0 + ρm x * partialDeriv 1 Φ x * φ x 1) volume :=
    (hrow_int 0).add (hrow_int 1)
  rw [show (fun x => frobInner (gravMaxwellTensor G (g x)) (symGrad φ x)) = fun x =>
      ((gravMaxwellTensor G (g x) 0 0 * partialDeriv 0 (fun y => φ y 0) x +
        gravMaxwellTensor G (g x) 0 1 * partialDeriv 1 (fun y => φ y 0) x +
        gravMaxwellTensor G (g x) 0 2 * partialDeriv 2 (fun y => φ y 0) x) +
       (gravMaxwellTensor G (g x) 1 0 * partialDeriv 0 (fun y => φ y 1) x +
        gravMaxwellTensor G (g x) 1 1 * partialDeriv 1 (fun y => φ y 1) x +
        gravMaxwellTensor G (g x) 1 2 * partialDeriv 2 (fun y => φ y 1) x)) +
      (gravMaxwellTensor G (g x) 2 0 * partialDeriv 0 (fun y => φ y 2) x +
       gravMaxwellTensor G (g x) 2 1 * partialDeriv 1 (fun y => φ y 2) x +
       gravMaxwellTensor G (g x) 2 2 * partialDeriv 2 (fun y => φ y 2) x) from funext hfrob_eq,
    integral_add hL01b hL2b, integral_add hL0b hL1b,
    integral_add hL0a (hint_ij 0 2), integral_add (hint_ij 0 0) (hint_ij 0 1),
    integral_add hL1a (hint_ij 1 2), integral_add (hint_ij 1 0) (hint_ij 1 1),
    integral_add hL2a (hint_ij 2 2), integral_add (hint_ij 2 0) (hint_ij 2 1),
    hrow 0, hrow 1, hrow 2, hR_fn, integral_add hR01 (hrow_int 2),
    integral_add (hrow_int 0) (hrow_int 1)]

/-! ## 3. Theorem 7(b): Derived `IsLinearGrowthLip`, `vecPhi = 0`, and Per-Sphere Eq. (3.27) -/

/-- Any `C¹` radial twist profile `om` vanishing on `(-∞, R_c]` and constant on `[R_*, ∞)`
automatically produces a globally `IsLinearGrowthLip` twist field `vOmega om`! -/
theorem isLinearGrowthLip_vOmega_of_compact_deriv {R_c R_star : ℝ} (hRc : 0 < R_c)
    {om ψ : ℝ → ℝ} (hω_deriv : ∀ r : ℝ, HasDerivAt om (ψ r) r)
    (hψ_cont : Continuous ψ)
    (hω_zero : ∀ r : ℝ, r ≤ R_c → om r = 0)
    (hω_const : ∀ r : ℝ, R_star ≤ r → ψ r = 0) :
    IsLinearGrowthLip (vOmega om) := by
  have hω_cont : Continuous om := continuous_iff_continuousAt.mpr fun r => (hω_deriv r).continuousAt
  have hrot_norm : ∀ x : E3, ‖rotZ x‖ ≤ ‖x‖ := fun x => by
    have hsq : ‖rotZ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [rotZ, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 2)]
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  have hrotCLM_le : ‖rotZCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa [rotZCLM_apply] using hrot_norm x
  -- `vOmega om` is everywhere differentiable with continuous `fderiv` bounded on every closed ball
  have hfd_bd : ∀ x : E3, ‖fderiv ℝ (vOmega om) x‖ ≤ |om ‖x‖| + ‖x‖ * |ψ ‖x‖| := fun x => by
    by_cases hx : ‖x‖ < R_c
    · have hloc : vOmega om =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        simp [vOmega, hω_zero ‖y‖ hy.le]
      rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero]
      exact add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg x) (abs_nonneg _))
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hRc (le_of_not_gt hx)
      rw [(hasFDerivAt_vOmega hx_pos (hω_deriv ‖x‖)).fderiv]
      have h1 : ‖om ‖x‖ • rotZCLM‖ ≤ |om ‖x‖| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hrotCLM_le
      have h2 : ‖((ψ ‖x‖ / ‖x‖) • innerSL ℝ x).smulRight (rotZ x)‖ ≤ ‖x‖ * |ψ ‖x‖| := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos hx_pos]
        have hinner : ‖innerSL ℝ x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
          fun w => by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x w
        calc |ψ ‖x‖| / ‖x‖ * ‖innerSL ℝ x‖ * ‖rotZ x‖
            ≤ |ψ ‖x‖| / ‖x‖ * ‖x‖ * ‖x‖ := by gcongr; exact hrot_norm x
          _ = ‖x‖ * |ψ ‖x‖| := by field_simp [hx_pos.ne']
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hdiff_all : Differentiable ℝ (vOmega om) := fun x => by
    by_cases hx : ‖x‖ < R_c
    · have hloc : vOmega om =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        simp [vOmega, hω_zero ‖y‖ hy.le]
      exact (hasFDerivAt_const (0 : E3) x).congr_of_eventuallyEq hloc |>.differentiableAt
    · exact (hasFDerivAt_vOmega (lt_of_lt_of_le hRc (le_of_not_gt hx)) (hω_deriv ‖x‖)).differentiableAt
  -- For `r ≥ R_star`, `om r = om (max R_star R_c)` is constant!
  let R₁ := max R_star R_c + 1
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith [le_max_right R_star R_c]
  have hω_tail : ∀ r : ℝ, R₁ ≤ r → om r = om R₁ ∧ ψ r = 0 := fun r hr => by
    have hr_ge : R_star ≤ r := (le_max_left R_star R_c).trans (by dsimp only [R₁] at hr; linarith)
    refine ⟨?_, hω_const r hr_ge⟩
    have hcont : ContinuousOn om (Set.Icc R₁ r) := hω_cont.continuousOn
    have hdiff : DifferentiableOn ℝ om (interior (Set.Icc R₁ r)) := fun s _ =>
      (hω_deriv s).differentiableAt.differentiableWithinAt
    have hder0 : ∀ s ∈ interior (Set.Icc R₁ r), deriv om s = 0 := fun s hs => by
      rw [interior_Icc] at hs
      rw [(hω_deriv s).deriv]
      exact hω_const s ((le_max_left R_star R_c).trans (by dsimp only [R₁] at hs; linarith [hs.1]))
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc R₁ r) hcont hdiff fun s hs => le_of_eq (hder0 s hs).symm
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc R₁ r) hcont hdiff fun s hs => le_of_eq (hder0 s hs)
    exact le_antisymm (hanti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr) (hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr)
  refine ⟨fun R hR => ?_, |om R₁| + 1, R₁, by positivity, hR₁_pos, ?_⟩
  · have hcont_bd : ContinuousOn (fun r : ℝ => |om r| + r * |ψ r|) (Set.Icc 0 R) :=
      (hω_cont.abs.add (continuous_id.mul hψ_cont.abs)).continuousOn
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn hcont_bd
    let K₀ : NNReal := ⟨max K 0, le_max_right _ _⟩
    refine ⟨K₀, (convex_closedBall (0 : E3) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => hdiff_all x) fun x hx => ?_⟩
    have hx_le : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
    have h1 : |om ‖x‖| + ‖x‖ * |ψ ‖x‖| ≤ K := by
      have hbd := hK ‖x‖ ⟨norm_nonneg x, hx_le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg x) (abs_nonneg _)))] at hbd
      exact hbd
    change ‖fderiv ℝ (vOmega om) x‖ ≤ (K₀ : ℝ)
    exact (hfd_bd x).trans (h1.trans (le_max_left K 0))
  · refine ae_of_all _ fun x hx => ?_
    obtain ⟨hωx, hψx⟩ := hω_tail ‖x‖ hx
    constructor
    · unfold vOmega
      rw [hωx, norm_smul, Real.norm_eq_abs]
      calc |om R₁| * ‖rotZ x‖ ≤ |om R₁| * ‖x‖ := mul_le_mul_of_nonneg_left (hrot_norm x) (abs_nonneg _)
        _ ≤ (|om R₁| + 1) * (1 + ‖x‖) := by nlinarith [abs_nonneg (om R₁), norm_nonneg x]
    · have h1 := hfd_bd x
      rw [hωx, hψx, abs_zero, mul_zero, add_zero] at h1
      linarith

/-- Any body force `f_body` with zero azimuthal component (`vecPhi (f_body x) x = 0` a.e.)
is automatically orthogonal to `vOmega om` a.e.! -/
lemma inner_f_vOmega_eq_zero_of_vecPhi_zero {f_body : E3 → E3} (om : ℝ → ℝ)
    (hf_azim : ∀ᵐ x ∂volume, vecPhi (f_body x) x = 0) :
    ∀ᵐ x ∂volume, inner ℝ (f_body x) (vOmega om x) = 0 := by
  filter_upwards [hf_azim] with x hfx
  by_cases hρ : cylRho x = 0
  · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have h1 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hρ] at h1; linarith
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    have hrot0 : rotZ x = 0 := by ext i; fin_cases i <;> simp [rotZ, hx0, hx1]
    simp [vOmega, hrot0]
  · have hrot_eq : rotZ x = cylRho x • ePhi x := by
      ext i; fin_cases i <;> simp [rotZ, ePhi, mul_div_cancel₀ _ hρ]
    unfold vOmega
    rw [hrot_eq, smul_smul, inner_smul_right]
    change (om ‖x‖ * cylRho x) * vecPhi (f_body x) x = 0
    rw [hfx, mul_zero]

/-- Exact spherical-surface integral `∫_{S²} sin θ dΩ = ∫_{S²} cylRho uS ∂volume.toSphere = π²`. -/
theorem integral_toSphere_cylRho_E3 :
    ∫ uS : Metric.sphere (0 : E3) 1, cylRho uS.val ∂(volume : Measure E3).toSphere = Real.pi ^ 2 := by
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have hball_meas : MeasurableSet (sphBall 1) := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hball_fin : volume (sphBall 1) < ⊤ := by
    rw [show sphBall 1 = Metric.ball (0 : E3) 1 by ext x; simp [sphBall]]
    exact measure_ball_lt_top
  have hcont_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have hint : Integrable ((sphBall 1).indicator cylRho) volume := by
    rw [integrable_indicator_iff hball_meas]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).mono'
      hcont_rho.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hball_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (cylRho_nonneg x)]
    have hle : cylRho x ≤ ‖x‖ := by
      have hsq : cylRho x ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [cylRho_sq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 2)]
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    linarith [show ‖x‖ < 1 from hx]
  -- Way 1 (spherical Fubini): `∫_{B₁} cylRho = (1/4) ∫_{S²} cylRho`
  have hpolar : ∫ x in sphBall 1, cylRho x =
      (1 / 4 : ℝ) * ∫ uS : Metric.sphere (0 : E3) 1, cylRho uS.val ∂μS := by
    rw [← integral_indicator hball_meas, integral_eq_integral_toSphere hint]
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, (sphBall 1).indicator cylRho (r • uS.val) ∂μS =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun s => s ^ 3 * ∫ uS : Metric.sphere (0 : E3) 1, cylRho uS.val ∂μS) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hr_pos, hlt⟩]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator cylRho (r • uS.val) = r * cylRho uS.val := fun uS => by
          rw [Set.indicator_of_mem (by change ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt)]
          unfold cylRho
          have h1 : (r * uS.val 0) ^ 2 + (r * uS.val 1) ^ 2 = r ^ 2 * (uS.val 0 ^ 2 + uS.val 1 ^ 2) := by ring
          simp only [PiLp.smul_apply, smul_eq_mul, h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
        simp_rw [hcongr, integral_const_mul]; ring
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun (hm : r ∈ Set.Ioo (0 : ℝ) 1) => hlt hm.2)]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphBall 1).indicator cylRho (r • uS.val) = 0 := fun uS =>
          Set.indicator_of_notMem (by change ¬ ‖r • uS.val‖ < 1; rw [hnorm uS]; exact hlt) _
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  -- Way 2 (cylindrical Fubini `z ∈ (-1, 1)`, 2D disk `{ρ < √(1 - z²)}`): `∫_{B₁} cylRho = π² / 4`!
  have hcyl : ∫ x in sphBall 1, cylRho x = Real.pi ^ 2 / 4 := by
    let e2 : E3 ≃ᵐ (Fin 2 → ℝ) × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans (MeasurableEquiv.prodComm))
    have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
      (Measure.measurePreserving_swap.comp
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    let eR2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
    have hmpR2 : MeasurePreserving eR2 volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    let e3 : E3 ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ := e2.trans (eR2.symm.prodCongr (MeasurableEquiv.refl ℝ))
    have hmp3 : MeasurePreserving e3 volume (volume.prod volume) :=
      (hmpR2.symm.prod (MeasurePreserving.id volume)).comp hmp2
    rw [← integral_indicator hball_meas,
      ← hmp3.symm.integral_comp e3.symm.measurableEmbedding ((sphBall 1).indicator cylRho)]
    have hint_p : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        (sphBall 1).indicator cylRho (e3.symm p)) (volume.prod volume) :=
      (hmp3.symm.integrable_comp_emb e3.symm.measurableEmbedding).mpr hint
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    -- Inner 2D disk integral for fixed `z`: `∫_{‖w‖ < √(1-z²)} ‖w‖ dw = (2π / 3) (1 - z²)^{3/2}`!
    have h2d : ∀ z : ℝ, ∫ w : EuclideanSpace ℝ (Fin 2), (sphBall 1).indicator cylRho (e3.symm (w, z)) =
        (Set.Ioo (-1 : ℝ) 1).indicator (fun t => (2 * Real.pi / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2)) z := by
      intro z
      have hcoord : ∀ w : EuclideanSpace ℝ (Fin 2),
          (e3.symm (w, z)) 0 = w 0 ∧ (e3.symm (w, z)) 1 = w 1 ∧ (e3.symm (w, z)) 2 = z := fun w => by
        refine ⟨?_, ?_, ?_⟩ <;> simp [e3, e2, eR2, Fin.insertNth, Fin.succAboveCases,
          MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr]
      have hrho_eq : ∀ w : EuclideanSpace ℝ (Fin 2), cylRho (e3.symm (w, z)) = ‖w‖ := fun w => by
        have hc := hcoord w
        unfold cylRho; rw [hc.1, hc.2.1, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖e3.symm (w, z)‖ ^ 2 = ‖w‖ ^ 2 + z ^ 2 := fun w => by
        have hc := hcoord w
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hc.1, hc.2.1, hc.2.2]
      by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hz]
        let rz := Real.sqrt (1 - z ^ 2)
        have hrz_pos : 0 < rz := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
        have hmem_iff : ∀ w : EuclideanSpace ℝ (Fin 2), e3.symm (w, z) ∈ sphBall 1 ↔ ‖w‖ < rz := fun w => by
          change ‖e3.symm (w, z)‖ < 1 ↔ ‖w‖ < rz
          constructor
          · intro hlt
            have h1 : ‖w‖ ^ 2 + z ^ 2 < 1 := by
              rw [← hnorm_sq w]; nlinarith [norm_nonneg (e3.symm (w, z))]
            have h2 : ‖w‖ ^ 2 < rz ^ 2 := by
              dsimp only [rz]; rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; linarith
            nlinarith [norm_nonneg w, hrz_pos]
          · intro hlt
            have h2 : ‖w‖ ^ 2 < 1 - z ^ 2 := by
              have hsq : ‖w‖ ^ 2 < rz ^ 2 := by nlinarith [norm_nonneg w, hrz_pos]
              rwa [show rz ^ 2 = 1 - z ^ 2 from Real.sq_sqrt (by nlinarith [hz.1, hz.2])] at hsq
            have h1 : ‖e3.symm (w, z)‖ ^ 2 < 1 := by rw [hnorm_sq w]; linarith
            nlinarith [norm_nonneg (e3.symm (w, z))]
        have hfun : (fun w : EuclideanSpace ℝ (Fin 2) => (sphBall 1).indicator cylRho (e3.symm (w, z))) =
            fun w => (Set.Iio rz).indicator (fun r : ℝ => r) ‖w‖ := by
          ext w
          by_cases hw : ‖w‖ < rz
          · rw [Set.indicator_of_mem ((hmem_iff w).mpr hw), Set.indicator_of_mem (s := Set.Iio rz) hw, hrho_eq w]
          · rw [Set.indicator_of_notMem (mt (hmem_iff w).mp hw), Set.indicator_of_notMem (s := Set.Iio rz) hw]
        rw [hfun, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
        have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
        have hvol2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
          rw [Measure.real, EuclideanSpace.volume_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)]
          simp [Fintype.card_fin, Real.sq_sqrt Real.pi_pos.le]
          rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
            ENNReal.toReal_ofReal Real.pi_pos.le]
        rw [hdim2, hvol2]
        simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        have hfn2 : (fun r : ℝ => r * (Set.Iio rz).indicator (fun t => t) r) =
            (Set.Iio rz).indicator (fun r => r ^ 2) := by
          ext r; by_cases hr : r < rz
          · rw [Set.indicator_of_mem (s := Set.Iio rz) hr, Set.indicator_of_mem (s := Set.Iio rz) hr]; ring
          · rw [Set.indicator_of_notMem (s := Set.Iio rz) hr, Set.indicator_of_notMem (s := Set.Iio rz) hr, mul_zero]
        rw [hfn2, setIntegral_indicator measurableSet_Iio,
          show Set.Ioi (0 : ℝ) ∩ Set.Iio rz = Set.Ioo 0 rz from rfl,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hrz_pos.le, integral_pow]
        have hpow3 : rz ^ 3 = (1 - z ^ 2) ^ ((3 : ℝ) / 2) := by
          dsimp only [rz]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - z ^ 2) ^ ((1 : ℝ) / 2)) 3,
            ← Real.rpow_mul (by nlinarith [hz.1, hz.2])]
          norm_num
        rw [hpow3]; norm_num; ring
      · rw [Set.indicator_of_notMem hz]
        have h0 : ∀ w : EuclideanSpace ℝ (Fin 2), (sphBall 1).indicator cylRho (e3.symm (w, z)) = 0 := fun w => by
          apply Set.indicator_of_notMem
          change ¬ ‖e3.symm (w, z)‖ < 1
          have hz2 : 1 ≤ z ^ 2 := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hz
            rcases hz with hle | hge <;> nlinarith
          have h1 : 1 ≤ ‖e3.symm (w, z)‖ ^ 2 := by rw [hnorm_sq w]; linarith [sq_nonneg ‖w‖]
          nlinarith [norm_nonneg (e3.symm (w, z))]
        simp [h0]
    simp_rw [h2d]
    rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul]
    -- Evaluate `∫_{-1}^1 (1 - z²)^{3/2} dz = 3π / 8` via explicit antiderivative
    -- `F(z) = (z/4)(1 - z²)^{3/2} + (3/8)(z √(1 - z²) + arcsin z)`!
    have hI_val : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((3 : ℝ) / 2) = 3 * Real.pi / 8 := by
      -- Substitution `t = sin θ`, `θ ∈ [-π/2, π/2]`: `∫_{-π/2}^{π/2} cos⁴ θ dθ = 3π / 8`!
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (g := fun t => (1 - t ^ 2) ^ ((3 : ℝ) / 2)) (f := Real.sin) (f' := Real.cos)
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
        (fun θ _ => Real.hasDerivAt_sin θ)
        Real.continuous_cos.continuousOn
        ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))
      rw [Real.sin_neg, Real.sin_pi_div_two] at hsub
      rw [← hsub]
      have hcongr : Set.EqOn (fun θ => ((fun t => (1 - t ^ 2) ^ ((3 : ℝ) / 2)) ∘ Real.sin) θ * Real.cos θ)
          (fun θ => Real.cos θ ^ 4) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        dsimp only [Function.comp_apply]; rw [h1, ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_nn]
        norm_num; ring
      rw [intervalIntegral.integral_congr hcongr]
      let F : ℝ → ℝ := fun θ => (3 / 8 : ℝ) * θ + (1 / 4 : ℝ) * Real.sin (2 * θ) + (1 / 32 : ℝ) * Real.sin (4 * θ)
      have hF : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt F (Real.cos θ ^ 4) θ := fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => (3 / 8 : ℝ) * t) (3 / 8 : ℝ) θ := by
          simpa using (hasDerivAt_id' θ).const_mul (3 / 8 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.sin (2 * t)) ((1 / 2 : ℝ) * Real.cos (2 * θ)) θ := by
          have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by simpa using (hasDerivAt_id' θ).const_mul 2
          have hb : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.sin (2 * t)) ((1 / 4 : ℝ) * (Real.cos (2 * θ) * 2)) θ :=
            ((Real.hasDerivAt_sin (2 * θ)).comp θ ha).const_mul (1 / 4 : ℝ)
          exact hb.congr_deriv (by ring)
        have h3 : HasDerivAt (fun t : ℝ => (1 / 32 : ℝ) * Real.sin (4 * t)) ((1 / 8 : ℝ) * Real.cos (4 * θ)) θ := by
          have ha : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by simpa using (hasDerivAt_id' θ).const_mul 4
          have hb : HasDerivAt (fun t : ℝ => (1 / 32 : ℝ) * Real.sin (4 * t)) ((1 / 32 : ℝ) * (Real.cos (4 * θ) * 4)) θ :=
            ((Real.hasDerivAt_sin (4 * θ)).comp θ ha).const_mul (1 / 32 : ℝ)
          exact hb.congr_deriv (by ring)
        convert (h1.add h2).add h3 using 1
        have hc2 := Real.cos_two_mul θ
        have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring]; exact Real.cos_two_mul (2 * θ)
        rw [hc4, hc2]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((Real.continuous_cos.pow 4).intervalIntegrable _ _)]
      dsimp only [F]
      have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]
      have hs2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
        rw [mul_neg, mul_div_cancel₀ _ two_ne_zero, Real.sin_neg, Real.sin_pi, neg_zero]
      have hs3 : Real.sin (4 * (Real.pi / 2)) = 0 := by
        rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_mul, Real.sin_pi]; ring
      have hs4 : Real.sin (4 * -(Real.pi / 2)) = 0 := by
        rw [show 4 * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_mul, Real.sin_pi]; ring
      rw [hs1, hs2, hs3, hs4]; ring
    rw [hI_val]; ring
  linarith

/-- **Theorem 7(b) Per-Sphere Localization & Exact `π² τ_max` Bound (Eq. 3.27):**
For any weak magnetar equilibrium on `Ω_crust = sphShell R_c R_*` (`0 < R_c < R_*`), axisymmetric
body force (`vecPhi (f_body x) x = 0` a.e.), and crustal shear bound `√((1/2) ‖τ_el‖_F²) ≤ τ_max`
on `Ω_crust`, at every radius `r ∈ (R_c, R_*)` where the radial shell-average torque function
`r ↦ ∫_{S²} (τ_{rφ} + B_r B_φ / μ₀) sin θ dΩ` is continuous, we have the exact per-sphere
equilibrium balance AND Eq. (3.27):
`|∫_{S²} (B_r(r uS) B_φ(r uS) / μ₀) sin θ dΩ| ≤ π² τ_max`. -/
theorem thm_7b_per_sphere_twist {μ₀ R_c R_star τ_max : ℝ}
    (hRc : 0 < R_c) (hRlt : R_c < R_star) (hτ : 0 ≤ τ_max)
    {τ_el : E3 → Mat3} {B f_body : E3 → E3} {p : E3 → ℝ}
    (h : WeakForceBalance μ₀ (sphShell R_c R_star) τ_el B p f_body)
    (hf_azim : ∀ᵐ x ∂volume, vecPhi (f_body x) x = 0)
    (hτ_bd : ∀ x ∈ sphShell R_c R_star, (τ_el x).IsHermitian ∧
      Real.sqrt ((1 / 2 : ℝ) * frobNormSq (τ_el x)) ≤ τ_max)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo R_c R_star)
    (hcont_tot : ContinuousAt (fun r : ℝ =>
      ∫ uS : Metric.sphere (0 : E3) 1,
        cylRho uS.val * (compRPhi (τ_el (r • uS.val)) (r • uS.val) +
          vecR (B (r • uS.val)) (r • uS.val) * vecPhi (B (r • uS.val)) (r • uS.val) / μ₀)
        ∂(volume : Measure E3).toSphere) r₀)
    (hmeas_el : AEStronglyMeasurable
      (fun uS : Metric.sphere (0 : E3) 1 => cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val))
      (volume : Measure E3).toSphere)
    (hmeas_mag : Integrable
      (fun uS : Metric.sphere (0 : E3) 1 =>
        cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) * vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀))
      (volume : Measure E3).toSphere) :
    |∫ uS : Metric.sphere (0 : E3) 1,
      cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) * vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀)
      ∂(volume : Measure E3).toSphere| ≤ Real.pi ^ 2 * τ_max := by
  let μS : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  let T : ℝ → ℝ := fun r =>
    ∫ uS : Metric.sphere (0 : E3) 1,
      cylRho uS.val * (compRPhi (τ_el (r • uS.val)) (r • uS.val) +
        vecR (B (r • uS.val)) (r • uS.val) * vecPhi (B (r • uS.val)) (r • uS.val) / μ₀) ∂μS
  -- Step 1: Prove `T r₀ = 0` by testing `thm_7b_axisymmetric_twist` with a bump `ψ` centered at `r₀`!
  have hT0 : T r₀ = 0 := by
    by_contra hne
    let d := |T r₀|
    have hd : 0 < d := abs_pos.mpr hne
    have hnhds : ∀ᶠ r in 𝓝 r₀, |T r - T r₀| < d / 2 := by
      have hT_cont : ContinuousAt T r₀ := hcont_tot
      have hlim : Tendsto (fun r => |T r - T r₀|) (𝓝 r₀) (𝓝 0) := by
        simpa only [Pi.sub_apply, sub_self, abs_zero] using
          (hT_cont.sub (continuousAt_const (y := T r₀))).abs.tendsto
      have hd2 : (0 : ℝ) < d / 2 := by linarith
      exact hlim.eventually (Iio_mem_nhds hd2)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε₁, hε₁, hbd1⟩ := hnhds
    let ε := min (ε₁ / 2) (min ((r₀ - R_c) / 2) ((R_star - r₀) / 2))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hr₀.1]) (by linarith [hr₀.2]))
    have hε_lt : ε < ε₁ := lt_of_le_of_lt (min_le_left (ε₁ / 2) _) (by linarith)
    have hε_r1 : ε ≤ (r₀ - R_c) / 2 := le_trans (min_le_right (ε₁ / 2) _) (min_le_left _ _)
    have hε_r2 : ε ≤ (R_star - r₀) / 2 := le_trans (min_le_right (ε₁ / 2) _) (min_le_right _ _)
    have hε_l : R_c < r₀ - ε := by linarith
    have hε_r : r₀ + ε < R_star := by linarith
    let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
    let ψ : ℝ → ℝ := fun r => b (r - r₀)
    let om : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, ψ t
    have hψ_cont : Continuous ψ := b.continuous.comp (continuous_id.sub continuous_const)
    have hψ_supp : ∀ r : ℝ, ε ≤ |r - r₀| → ψ r = 0 := fun r hr => by
      dsimp only [ψ]; apply b.zero_of_le_dist; simpa [Real.dist_eq] using hr
    have hω_deriv : ∀ r : ℝ, HasDerivAt om (ψ r) r := fun r =>
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 r)
        (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
    have hω_zero : ∀ r : ℝ, r ≤ R_c → om r = 0 := fun r hr => by
      dsimp only [om]
      have hcongr : Set.EqOn ψ (fun _ => (0 : ℝ)) (Set.uIcc 0 r) := fun t ht => by
        apply hψ_supp
        have hle : t ≤ R_c := by
          rcases le_total 0 r with h0r | hr0
          · rw [Set.uIcc_of_le h0r] at ht; linarith [ht.2]
          · rw [Set.uIcc_of_ge hr0] at ht; linarith [ht.2]
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hω_const : ∀ r : ℝ, R_star ≤ r → ψ r = 0 := fun r hr => by
      apply hψ_supp; rw [abs_of_nonneg (by linarith)]; linarith
    have hω_lip := isLinearGrowthLip_vOmega_of_compact_deriv hRc hω_deriv hψ_cont hω_zero hω_const
    have hf_orth := inner_f_vOmega_eq_zero_of_vecPhi_zero om hf_azim
    have htwist := thm_7b_axisymmetric_twist hRc hRlt.le h hω_deriv hω_zero hω_const hω_lip hf_orth
    -- Rewrite `htwist` via `integral_eq_integral_toSphere`
    have hS_meas : MeasurableSet (sphShell R_c R_star) :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hint_shell : Integrable ((sphShell R_c R_star).indicator fun x =>
        ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀)) volume := by
      -- Already integrable because `vOmega om` is locally Lipschitz on `sphShell R_c R_star`!
      rw [integrable_indicator_iff hS_meas]
      obtain ⟨hLip_loc, _, _, _, _, _⟩ := hω_lip
      obtain ⟨K₁, hK₁⟩ := hLip_loc (R_star + 1) (by linarith)
      have hD_bd : ∀ x ∈ sphShell R_c R_star, ‖fderiv ℝ (vOmega om) x‖ ≤ (K₁ : ℝ) := fun x hx =>
        norm_fderiv_le_of_lipschitzOn hK₁ (by linarith [hx.2])
      have hAn : ∀ (A : E3 → Mat3), (∀ i j : Fin 3, Integrable (fun x => A x i j) volume) →
          IntegrableOn (fun x => frobInner (A x) (symGrad (vOmega om) x)) (sphShell R_c R_star) volume := by
        intro A hA
        have hN : Integrable (fun x => matEntryNorm (A x)) volume := by
          have hfun : (fun x => matEntryNorm (A x)) = fun x =>
              (|A x 0 0| + |A x 0 1| + |A x 0 2|) + (|A x 1 0| + |A x 1 1| + |A x 1 2|) +
              (|A x 2 0| + |A x 2 1| + |A x 2 2|) := by ext x; simp [matEntryNorm, Fin.sum_univ_three]
          rw [hfun]
          have he := fun i j => (hA i j).abs
          exact (((he 0 0).add (he 0 1)).add (he 0 2)).add (((he 1 0).add (he 1 1)).add (he 1 2)) |>.add
            (((he 2 0).add (he 2 1)).add (he 2 2))
        have hD_m : AEStronglyMeasurable (fderiv ℝ (vOmega om)) volume :=
          (measurable_fderiv ℝ (vOmega om)).aestronglyMeasurable
        have hm : AEStronglyMeasurable (fun x => frobInner (A x) (symGrad (vOmega om) x))
            (volume.restrict (sphShell R_c R_star)) := by
          have hterm : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j * ((1 / 2 : ℝ) *
              (fderiv ℝ (vOmega om) x (EuclideanSpace.single j 1) i +
                fderiv ℝ (vOmega om) x (EuclideanSpace.single i 1) j))) volume := fun i j => by
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
              (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hD_m
            have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
              (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous).comp_aestronglyMeasurable hD_m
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
        refine (hN.mul_const (K₁ : ℝ)).integrableOn.mono' hm ?_
        filter_upwards [ae_restrict_mem hS_meas] with x hxS
        rw [Real.norm_eq_abs]
        exact (abs_frobInner_symGrad_le _ _).trans
          (mul_le_mul_of_nonneg_left (hD_bd x hxS) (matEntryNorm_nonneg _))
      have haxis : ∀ᵐ x ∂volume, 0 < cylRho x := by
        rw [ae_iff]
        have h0 : volume {x : E3 | cylRho x = 0} = 0 := by
          have hsub2 : {x : E3 | cylRho x = 0} ⊆ (Submodule.span ℝ ({eZ} : Set E3) : Set E3) := fun x hx => by
            have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
              have h1 : cylRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
              rw [hx] at h1; linarith
            have hx_eq : x = x 2 • eZ := by
              ext i; fin_cases i <;> simp [eZ, EuclideanSpace.single] <;> nlinarith
            rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton eZ))
          have hproper : Submodule.span ℝ ({eZ} : Set E3) ≠ ⊤ := fun htop => by
            have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Submodule.span ℝ ({eZ} : Set E3) := by
              rw [htop]; trivial
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
            have h0 := congrArg (fun v : E3 => v 0) hc
            simp [eZ, EuclideanSpace.single] at h0
          exact measure_mono_null hsub2 (Measure.addHaar_submodule volume _ hproper)
        exact measure_mono_null (fun x hx => le_antisymm (le_of_not_gt hx) (Real.sqrt_nonneg _)) h0
      have hsum := (hAn τ_el h.hσ_int).add (hAn (fun x => maxwellTensor μ₀ (B x))
        (integrable_maxwellTensor_entry h.hμ₀ h.hB_L2))
      refine hsum.congr ?_
      filter_upwards [ae_restrict_of_ae haxis, ae_restrict_of_ae h.hσ_sym] with x hx hsym
      dsimp only [Pi.add_apply]
      rw [frobInner_sym_vOmega hx (hω_deriv ‖x‖) hsym,
        frobInner_maxwell_vOmega h.hμ₀ hx (hω_deriv ‖x‖) (B x)]
      ring
    rw [← integral_indicator hS_meas, integral_eq_integral_toSphere hint_shell] at htwist
    have hslice : ∀ r ∈ Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1,
          (sphShell R_c R_star).indicator (fun x =>
            ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀)) (r • uS.val) ∂μS =
          (Set.Icc (r₀ - ε) (r₀ + ε)).indicator (fun s => (s ^ 3 * ψ s) * T s) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ uS : Metric.sphere (0 : E3) 1, ‖r • uS.val‖ = r := fun uS => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
      have hrho : ∀ uS : Metric.sphere (0 : E3) 1, cylRho (r • uS.val) = r * cylRho uS.val := fun uS => by
        unfold cylRho
        have h1 : (r * uS.val 0) ^ 2 + (r * uS.val 1) ^ 2 = r ^ 2 * (uS.val 0 ^ 2 + uS.val 1 ^ 2) := by ring
        simp only [PiLp.smul_apply, smul_eq_mul, h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
      by_cases hmem : r ∈ Set.Icc (r₀ - ε) (r₀ + ε)
      · rw [Set.indicator_of_mem hmem]
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphShell R_c R_star).indicator (fun x =>
              ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀)) (r • uS.val) =
              (r * ψ r) * (cylRho uS.val * (compRPhi (τ_el (r • uS.val)) (r • uS.val) +
                vecR (B (r • uS.val)) (r • uS.val) * vecPhi (B (r • uS.val)) (r • uS.val) / μ₀)) := fun uS => by
          rw [Set.indicator_of_mem (by
            change R_c ≤ ‖r • uS.val‖ ∧ ‖r • uS.val‖ ≤ R_star
            rw [hnorm uS]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩), hnorm uS, hrho uS]
          ring
        simp_rw [hcongr, integral_const_mul]; dsimp only [T]; ring
      · rw [Set.indicator_of_notMem hmem]
        have hψ0 : ψ r = 0 := by
          apply hψ_supp
          simp only [Set.mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with hlt | hgt
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hcongr : ∀ uS : Metric.sphere (0 : E3) 1,
            (sphShell R_c R_star).indicator (fun x =>
              ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀)) (r • uS.val) = 0 := fun uS => by
          by_cases hs : r • uS.val ∈ sphShell R_c R_star
          · rw [Set.indicator_of_mem hs, hnorm uS, hψ0]; ring
          · rw [Set.indicator_of_notMem hs]
        simp_rw [hcongr, integral_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr fun r hr => by show 0 < r; linarith [hr.1, hε_l, hRc]] at htwist
    -- On `[r₀ - ε, r₀ + ε]`, `T r` has constant sign (strictly bounded away from `0` by `d / 2`) while `r³ ψ r ≥ 0`
    -- with `∫ r³ ψ r > 0`, contradicting `htwist = 0`!
    have hpos_wt : 0 < ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r := by
      have hsub : Set.Ioo (r₀ - ε / 2) (r₀ + ε / 2) ⊆ Set.Icc (r₀ - ε) (r₀ + ε) := fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hint_w : IntegrableOn (fun r => r ^ 3 * ψ r) (Set.Icc (r₀ - ε) (r₀ + ε)) volume :=
        ((continuous_pow 3).mul hψ_cont).continuousOn.integrableOn_Icc
      have h1 : ∫ r in Set.Ioo (r₀ - ε / 2) (r₀ + ε / 2), (R_c ^ 3 : ℝ) ≤
          ∫ r in Set.Ioo (r₀ - ε / 2) (r₀ + ε / 2), r ^ 3 * ψ r := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hint_w.mono_set hsub) measurableSet_Ioo fun r hr => ?_
        have hb1 : ψ r = 1 := by
          dsimp only [ψ]
          exact b.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
            dsimp only [b]; constructor <;> linarith [hr.1, hr.2])
        rw [hb1, mul_one]
        exact pow_le_pow_left₀ hRc.le (by linarith [hr.1]) 3
      have h2 : ∫ r in Set.Ioo (r₀ - ε / 2) (r₀ + ε / 2), r ^ 3 * ψ r ≤
          ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r :=
        setIntegral_mono_set hint_w (ae_restrict_of_forall_mem measurableSet_Icc fun r hr =>
          mul_nonneg (pow_nonneg (by linarith [hr.1]) 3) b.nonneg) (Eventually.of_forall hsub)
      have hconst : 0 < ∫ r in Set.Ioo (r₀ - ε / 2) (r₀ + ε / 2), (R_c ^ 3 : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
        have : 0 < r₀ + ε / 2 - (r₀ - ε / 2) := by linarith
        positivity
      linarith
    have hint_w : IntegrableOn (fun r => r ^ 3 * ψ r) (Set.Icc (r₀ - ε) (r₀ + ε)) volume :=
      ((continuous_pow 3).mul hψ_cont).continuousOn.integrableOn_Icc
    -- Show `r ↦ (r³ ψ r) * T r` is integrable on `[r₀ - ε, r₀ + ε]` since `|T r| ≤ |T r₀| + d/2` on it!
    have hT_bd : ∀ r ∈ Set.Icc (r₀ - ε) (r₀ + ε), |T r - T r₀| ≤ d / 2 := fun r hr =>
      (hbd1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).le
    -- From `htwist`: `∫ (r³ ψ r) * (T r - T r₀) = -(T r₀) * ∫ (r³ ψ r)`
    have hprod_int : IntegrableOn (fun r => (r ^ 3 * ψ r) * T r) (Set.Icc (r₀ - ε) (r₀ + ε)) volume := by
      let g : E3 → ℝ := (sphShell R_c R_star).indicator (fun x =>
        ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀))
      have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
      have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      have hint_prod : Integrable (fun p : Metric.sphere (0 : E3) 1 × Set.Ioi (0 : ℝ) => g (p.2.val • p.1.val))
          (μS.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
        have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
        rw [← hmp.integrable_comp_emb hemb]
        have hcomap : Integrable (g ∘ (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3))
            ((volume : Measure E3).comap (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3)) := by
          rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E3)).compl]
          exact hint_shell.integrableOn
        refine hcomap.congr (ae_of_all _ fun x => ?_)
        have hx : ((homeomorphUnitSphereProd E3 x).2.val) • ((homeomorphUnitSphereProd E3 x).1.val) = x.val :=
          congrArg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
        change g x.val = g (((homeomorphUnitSphereProd E3 x).2.val) • ((homeomorphUnitSphereProd E3 x).1.val))
        rw [hx]
      have hint_rad : Integrable (fun r : Set.Ioi (0 : ℝ) => ∫ uS : Metric.sphere (0 : E3) 1, g (r.val • uS.val) ∂μS)
          (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) :=
        hint_prod.integral_prod_right
      simp only [Measure.volumeIoiPow, hdim, Nat.reduceSub, ENNReal.ofReal] at hint_rad
      have hint_smul : Integrable (fun r : Set.Ioi (0 : ℝ) =>
          (r.val ^ 2 : ℝ) * ∫ uS : Metric.sphere (0 : E3) 1, g (r.val • uS.val) ∂μS)
          ((volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
        have hwd := (integrable_withDensity_iff_integrable_smul
          (measurable_subtypeVal.pow_const 2).real_toNNReal).mp hint_rad
        refine hwd.congr (ae_of_all _ fun r => ?_)
        dsimp only; rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
      have hint_Ioi : IntegrableOn (fun r : ℝ => r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, g (r • uS.val) ∂μS)
          (Set.Ioi (0 : ℝ)) volume :=
        (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hint_smul
      have hint_Icc : IntegrableOn (fun r : ℝ => r ^ 2 * ∫ uS : Metric.sphere (0 : E3) 1, g (r • uS.val) ∂μS)
          (Set.Icc (r₀ - ε) (r₀ + ε)) volume :=
        hint_Ioi.mono_set fun r hr => by show 0 < r; linarith [hr.1, hε_l, hRc]
      refine hint_Icc.congr_fun (fun r hr => ?_) measurableSet_Icc
      have hs := hslice r (by show 0 < r; linarith [hr.1, hε_l, hRc])
      rw [Set.indicator_of_mem hr] at hs
      exact hs
    have hdiff_le : |(∫ r in Set.Icc (r₀ - ε) (r₀ + ε), (r ^ 3 * ψ r) * T r) -
        T r₀ * ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r| ≤
        (d / 2) * ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r := by
      rw [← integral_const_mul, ← integral_sub hprod_int (hint_w.const_mul (T r₀))]
      have hnorm := norm_integral_le_of_norm_le (f := fun r => (r ^ 3 * ψ r) * T r - T r₀ * (r ^ 3 * ψ r))
        (hint_w.const_mul (d / 2)) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          have hwnn : 0 ≤ r ^ 3 * ψ r := mul_nonneg (pow_nonneg (by linarith [hr.1]) 3) b.nonneg
          rw [Real.norm_eq_abs, show (r ^ 3 * ψ r) * T r - T r₀ * (r ^ 3 * ψ r) = (r ^ 3 * ψ r) * (T r - T r₀) by ring,
            abs_mul, abs_of_nonneg hwnn]
          nlinarith [hT_bd r hr])
      rw [Real.norm_eq_abs, integral_const_mul] at hnorm
      exact hnorm
    rw [htwist, zero_sub, abs_neg, abs_mul, abs_of_pos hpos_wt] at hdiff_le
    change d * ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r ≤
      (d / 2) * ∫ r in Set.Icc (r₀ - ε) (r₀ + ε), r ^ 3 * ψ r at hdiff_le
    nlinarith
  -- Step 2: Split `T r₀ = 0` into `∫ τ_{rφ} sin θ + ∫ (B_r B_φ/μ₀) sin θ = 0` and bound `|τ_{rφ}| ≤ τ_max`!
  have hS_fin : IsFiniteMeasure μS := by
    refine ⟨?_⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  have hrho_int : Integrable (fun uS : Metric.sphere (0 : E3) 1 => cylRho uS.val) μS :=
    ((Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_el_bd : ∀ uS : Metric.sphere (0 : E3) 1,
      ‖cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val)‖ ≤ τ_max * cylRho uS.val := fun uS => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cylRho_nonneg _)]
    by_cases hρ0 : cylRho uS.val = 0
    · simp [hρ0]
    · have hρ_pos : 0 < cylRho uS.val := lt_of_le_of_ne (cylRho_nonneg _) (Ne.symm hρ0)
      have hr0_pos : 0 < r₀ := lt_trans hRc hr₀.1
      have hρr_pos : 0 < cylRho (r₀ • uS.val) := by
        unfold cylRho
        have h1 : (r₀ * uS.val 0) ^ 2 + (r₀ * uS.val 1) ^ 2 = r₀ ^ 2 * (uS.val 0 ^ 2 + uS.val 1 ^ 2) := by ring
        simp only [PiLp.smul_apply, smul_eq_mul, h1, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr0_pos.le]
        exact mul_pos hr0_pos hρ_pos
      have hmem : r₀ • uS.val ∈ sphShell R_c R_star := by
        change R_c ≤ ‖r₀ • uS.val‖ ∧ ‖r₀ • uS.val‖ ≤ R_star
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos, mem_sphere_zero_iff_norm.mp uS.property, mul_one]
        exact ⟨hr₀.1.le, hr₀.2.le⟩
      have hsh := (thm_7b_twist_angular_and_shear (hτ_bd _ hmem).1 (hτ_bd _ hmem).2 hρr_pos).2
      rw [mul_comm τ_max]; exact mul_le_mul_of_nonneg_left hsh hρ_pos.le
  have hint_el : Integrable
      (fun uS : Metric.sphere (0 : E3) 1 => cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val)) μS :=
    (hrho_int.const_mul τ_max).mono' hmeas_el (ae_of_all _ h_el_bd)
  have hT_split : T r₀ =
      (∫ uS : Metric.sphere (0 : E3) 1, cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val) ∂μS) +
      (∫ uS : Metric.sphere (0 : E3) 1,
        cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) * vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀) ∂μS) := by
    rw [← integral_add hint_el hmeas_mag]
    refine integral_congr_ae (ae_of_all _ fun uS => by ring)
  rw [hT_split] at hT0
  have hmag_eq : (∫ uS : Metric.sphere (0 : E3) 1,
      cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) * vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀) ∂μS) =
      -(∫ uS : Metric.sphere (0 : E3) 1, cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val) ∂μS) := by
    linarith
  rw [hmag_eq, abs_neg]
  have hnorm := norm_integral_le_of_norm_le (hrho_int.const_mul τ_max) (ae_of_all _ h_el_bd)
  rw [Real.norm_eq_abs, integral_const_mul, integral_toSphere_cylRho_E3, mul_comm] at hnorm
  exact hnorm

/-- **Theorem 7(a) Full Unconditional Exterior Dipole Bound (Eq. 3.26):**
Combines Eq. (3.25) (`thm_7a_magnetar_deviatoric` + `barotropic_potential_ibp`), the actual 3D
exterior dipole integral (`integral_extDipoleField_deviatoric`), and the crustal shell volume
`(4π/3) R_*³ (1 - (R_c/R_*)³)` to deduce `B_eq ≤ √(5 √3 (1 - (R_c/R_*)³) μ₀ τ_max)` whenever
`B` agrees a.e. with `extDipoleField R_* B_eq n` on `{r > R_*}` and the interior satisfies
`∫_{B_{R_*}} (|B_⊥|² - 2 B_∥²) / μ₀ dV ≤ 0` (i.e., `2 E_∥^{int} ≥ E_⊥^{int}`). -/
theorem thm_7a_barotropic_dipole_bound {μ₀ R_c R_star τ_max B_eq : ℝ}
    (hRc : 0 ≤ R_c) (hRstar : 0 < R_star) (hRle : R_c ≤ R_star)
    (hτ_max : 0 ≤ τ_max) (hBeq : 0 ≤ B_eq)
    {τ_el : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    {Φ : E3 → ℝ} {Ψ ρbar : ℝ → ℝ}
    (h : WeakForceBalance μ₀ (sphShell R_c R_star) τ_el B p (fun x => ρbar (Φ x) • grad3 Φ x))
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hΨ' : ∀ s : ℝ, HasDerivAt Ψ (ρbar s) s)
    (hΨΦ_int : Integrable (fun x => Ψ (Φ x)) volume)
    (hτ_tr : ∀ᵐ x ∂(volume.restrict (sphShell R_c R_star)), Matrix.trace (τ_el x) = 0)
    (hτ_bd : ∀ᵐ x ∂(volume.restrict (sphShell R_c R_star)),
      Real.sqrt ((1 / 2 : ℝ) * frobNormSq (τ_el x)) ≤ τ_max)
    {n : E3} (hn : ‖n‖ = 1)
    (hB_ext : ∀ᵐ x ∂(volume.restrict {x : E3 | R_star < ‖x‖}),
      B x = extDipoleField R_star B_eq n x)
    (hB_int_nonpos : ∫ x in sphBall R_star,
      (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ ≤ 0) :
    B_eq ≤ Real.sqrt (5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max) := by
  have hdev := (thm_7a_magnetar_deviatoric h hΨΦ_int
    (fun φ hφ_sm hφ_supp => barotropic_potential_ibp hΦ hΨ hΨ' φ hφ_sm hφ_supp)
    hτ_max hτ_tr hτ_bd hn).1
  have hvol : volume.real (sphShell R_c R_star) =
      (4 * Real.pi / 3) * R_star ^ 3 * (1 - (R_c / R_star) ^ 3) := by
    by_cases hRc0 : R_c = 0
    · subst hRc0
      have hsph_zero : volume (Metric.sphere (0 : E3) R_star) = 0 :=
        Measure.addHaar_sphere volume (0 : E3) R_star
      have hae : (sphShell 0 R_star : Set E3) =ᵐ[volume] sphBall R_star := by
        rw [ae_eq_set]
        constructor
        · refine measure_mono_null (fun x hx => ?_) hsph_zero
          simp only [Set.mem_sdiff, sphShell, sphBall, Set.mem_ofPred_eq, not_lt,
            Metric.mem_sphere, dist_zero_right] at hx ⊢
          linarith
        · refine measure_mono_null (fun x hx => ?_) (by simp : volume (∅ : Set E3) = 0)
          simp only [Set.mem_sdiff, sphShell, sphBall, Set.mem_ofPred_eq, not_and, not_le] at hx
          exact (not_lt_of_ge hx.1.le (hx.2 (norm_nonneg x))).elim
      rw [Measure.real, measure_congr hae, ← Measure.real, volume_real_sphBall hRstar.le]
      ring
    · have hRc_pos : 0 < R_c := lt_of_le_of_ne hRc (Ne.symm hRc0)
      rw [volume_real_sphShell hRc_pos hRle]
      field_simp [hRstar.ne']
  let f : E3 → ℝ := fun x =>
    (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀
  have hf_int : Integrable f volume := by
    have hB_asm : AEStronglyMeasurable B volume := h.hB_L2.aestronglyMeasurable
    have hBn_asm : AEStronglyMeasurable (fun x : E3 => inner ℝ (B x) n) volume := by
      have hfn : (fun x : E3 => inner ℝ (B x) n) = fun x => inner ℝ n (B x) :=
        funext fun x => real_inner_comm n (B x)
      rw [hfn]
      exact (innerSL ℝ n).continuous.comp_aestronglyMeasurable hB_asm
    have hf_asm : AEStronglyMeasurable f volume := by
      have h1 : AEStronglyMeasurable
          (fun x : E3 => (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) * μ₀⁻¹) volume :=
        (((hB_asm.sub (hBn_asm.smul_const n)).norm.pow 2).sub
          ((hBn_asm.pow 2).const_mul 2)).mul_const μ₀⁻¹
      exact h1.congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    refine (((integrable_norm_sq_of_memLp h.hB_L2).const_mul (4 / μ₀))).mono' hf_asm (ae_of_all _ fun x => ?_)
    have hpyth : ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2 =
        ‖B x‖ ^ 2 - 3 * (inner ℝ (B x) n) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]; ring
    have hcs : (inner ℝ (B x) n) ^ 2 ≤ ‖B x‖ ^ 2 := by
      have h1 : |inner ℝ (B x) n| ≤ ‖B x‖ := by
        simpa [hn] using abs_real_inner_le_norm (B x) n
      nlinarith [sq_abs (inner ℝ (B x) n)]
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [hpyth, abs_div, abs_of_pos h.hμ₀]
    have habs : |‖B x‖ ^ 2 - 3 * (inner ℝ (B x) n) ^ 2| ≤ 4 * ‖B x‖ ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (inner ℝ (B x) n)],
                  by linarith [sq_nonneg (inner ℝ (B x) n)]⟩
    calc |‖B x‖ ^ 2 - 3 * (inner ℝ (B x) n) ^ 2| / μ₀
        ≤ (4 * ‖B x‖ ^ 2) / μ₀ := div_le_div_of_nonneg_right habs h.hμ₀.le
      _ = 4 / μ₀ * ‖B x‖ ^ 2 := by ring
  have hsplit : ∫ x, f x = (∫ x in sphBall R_star, f x) + ∫ x in {x : E3 | R_star < ‖x‖}, f x := by
    have hsph_zero : volume (Metric.sphere (0 : E3) R_star) = 0 :=
      Measure.addHaar_sphere volume (0 : E3) R_star
    have hunion_ae : (sphBall R_star ∪ {x : E3 | R_star < ‖x‖} : Set E3) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]
      refine measure_mono_null (fun x hx => ?_) hsph_zero
      simp only [Set.mem_compl_iff, Set.mem_union, sphBall, Set.mem_ofPred_eq, not_or, not_lt,
        Metric.mem_sphere, dist_zero_right] at hx ⊢
      linarith
    have hdisj : Disjoint (sphBall R_star) {x : E3 | R_star < ‖x‖} :=
      Set.disjoint_left.mpr fun x h1 h2 => by
        have h1' : ‖x‖ < R_star := h1
        have h2' : R_star < ‖x‖ := h2
        linarith
    have hext_meas : MeasurableSet {x : E3 | R_star < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    calc ∫ x, f x = ∫ x in Set.univ, f x := (setIntegral_univ).symm
      _ = ∫ x in (sphBall R_star ∪ {x : E3 | R_star < ‖x‖}), f x :=
          (setIntegral_congr_set hunion_ae).symm
      _ = (∫ x in sphBall R_star, f x) + ∫ x in {x : E3 | R_star < ‖x‖}, f x :=
          setIntegral_union hdisj hext_meas hf_int.integrableOn hf_int.integrableOn
  have hext_eq : ∫ x in {x : E3 | R_star < ‖x‖}, f x =
      -(8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) := by
    have hcongr : ∫ x in {x : E3 | R_star < ‖x‖}, f x =
        ∫ x in {x : E3 | R_star < ‖x‖},
          (‖extDipoleField R_star B_eq n x -
              (inner ℝ (extDipoleField R_star B_eq n x) n) • n‖ ^ 2 -
            2 * (inner ℝ (extDipoleField R_star B_eq n x) n) ^ 2) / μ₀ := by
      refine setIntegral_congr_ae (isOpen_lt continuous_const continuous_norm).measurableSet ?_
      filter_upwards [(ae_restrict_iff' (isOpen_lt continuous_const continuous_norm).measurableSet).mp hB_ext] with x hx hxmem
      dsimp only [f]
      rw [hx hxmem]
    rw [hcongr]
    exact integral_extDipoleField_deviatoric h.hμ₀ hRstar hn
  have hcomb : (8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) ≤
      2 * Real.sqrt 3 * τ_max * ((4 * Real.pi / 3) * R_star ^ 3 * (1 - (R_c / R_star) ^ 3)) := by
    have hle_neg : (8 * Real.pi / 15) * (B_eq ^ 2 * R_star ^ 3 / μ₀) ≤ -(∫ x, f x) := by
      linarith [hsplit, hext_eq, hB_int_nonpos]
    have hneg_abs : -(∫ x, f x) ≤ |∫ x, f x| := neg_le_abs _
    rw [hvol] at hdev
    exact hle_neg.trans (hneg_abs.trans hdev)
  exact (thm_7a_exterior_dipole_bound h.hμ₀ hRc hRstar hRle hτ_max hBeq hcomb).2

end MagnetStrength
