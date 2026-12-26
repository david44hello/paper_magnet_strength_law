-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagnetStrength.Defs
public import MagnetStrength.Proofs.SpectralBounds
public import MagnetStrength.Proofs.Cutoff
public import MagnetStrength.Proofs.Deviatoric
public import MagnetStrength.Proofs.Conformal
public import MagnetStrength.Proofs.PhaseTransition
public import MagnetStrength.Proofs.Pulsed
public import MagnetStrength.Proofs.Spherical
public import MagnetStrength.Proofs.Bessel
public import MagnetStrength.Proofs.Magnetar
public import MagnetStrength.Proofs.Cylindrical
public import MagnetStrength.Proofs.Corollaries
public import MagnetStrength.Proofs.SphericalFull
public import MagnetStrength.Proofs.HarmonicMeanValue
public import MagnetStrength.Proofs.SphericalMultipole
public import MagnetStrength.Proofs.SphericalMultipoleFull
public import MagnetStrength.Proofs.BesselHarmonic
public import MagnetStrength.Proofs.BesselHarmonicFull
public import MagnetStrength.Proofs.PulsedFull
public import MagnetStrength.Proofs.MagnetarTwist
public import MagnetStrength.Proofs.MagnetarFull

/-!
# Main Paper Statements (Version 1)

Unconditional formalization of Lemma 1, Theorems 1–7, and Corollary 1 of
*Material Strength Enforces Exact 3D Field and Energy Ceilings on Self-Contained Magnets
from Fusion Coils to Magnetar Crusts* (version 1).

Five headline core theorems (`thm_1a_cylindrical_law`, `thm_2_unified_master_law`,
`cor_1a_toroidal_ceiling`, `cor_1b_solenoid_phase_transition`, and
`thm_4a_spherical_cubic_mass_law`) are mirrored verbatim in `RegistryChallenge.lean` and
checked by `lake comparator`. The remaining ten theorems (`lemma_1_cutoff`,
`thm_1b_bessel_ceiling`, `thm_3_deviatoric_energy_law`, `thm_4b_spherical_multipole_law`,
`thm_5_conformal_classification`, `thm_6a_pulsed_finite_strain_law`,
`thm_6b_pulsed_cylindrical_law`, `thm_7a_magnetar_deviatoric_law`,
`thm_7b_magnetar_twist_law`, and `thm_7c_magnetar_self_gravity_law`) are also proved
in this library (Theorem 6(a) assumes the pulled-back radial force identity `hmass`; see
`WHAT_TO_READ.md`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-! ## Five Compared Core Theorems (Mirrored in `RegistryChallenge.lean`) -/

/-- **Theorem 1(a) (3D clear-bore cylindrical weighted-virial identity and Tresca/von Mises
logarithmic ceilings, Eqs. 3.1 & 3.3).**
Hypotheses:
- `hRin : 0 < R_in`, `h : StaticEquilibrium μ₀ Ωs σ B p`,
- `hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x}` (clear cylindrical bore `{ρ < R_in}`).
Conclusions:
1. Exact 3D clear-bore identity (Eq. 3.1) for arbitrary 3D `B` (no `B_φ = 0` condition).
2. For any `R_out ≥ R_in`, `L > 0`, `σY ≥ 0` with `Ωs ⊆ cylAnnulus R_in R_out L` and
   poloidal exterior field `B_φ = 0` a.e. on `{ρ > R_in}`: Tresca ceiling
   `σY ln(R_out / R_in)` and von Mises ceiling `(2/√3) σY ln(R_out / R_in)` (Eq. 3.3). -/
theorem thm_1a_cylindrical_law {μ₀ R_in : ℝ} (hRin : 0 < R_in)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R_in ≤ cylRho x}) :
    ((∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) +
        (∫ x in cylExt R_in, (vecRho (B x) x ^ 2 - vecPhi (B x) x ^ 2) / (2 * Real.pi * μ₀ * cylRho x ^ 2)) =
      ∫ x in Ωs, (compPhiPhi (σ x) x - compRhoRho (σ x) x) / (2 * Real.pi * cylRho x ^ 2)) ∧
    (∀ {R_out L σY : ℝ}, R_in ≤ R_out → 0 < L → 0 ≤ σY →
      Ωs ⊆ cylAnnulus R_in R_out L →
      (∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0) →
      ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) →
        (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
          σY * Real.log (R_out / R_in)) ∧
      ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) σY) →
        (1 / L) * (∫ x in cylBore R_in, (p x + B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
          (2 / Real.sqrt 3) * σY * Real.log (R_out / R_in))) :=
  ⟨thm_1a_cylindrical_identity hRin h hbore,
   fun hRout hL hσY hΩ_sub hpol => thm_1a_cylindrical_log hRin hRout hL hσY h hΩ_sub hpol⟩

/-- **Theorem 2 (Unified one-parameter joint radial–axial master law, Eqs. 3.8 & 3.9).**
Hypotheses:
- `hR₀ : 0 < R₀`, `hlam : 0 ≤ lam`,
- `h : StaticEquilibrium μ₀ Ωs σ B p`,
- `hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x}` (hollow central bore).
Conclusions:
1. Exact one-parameter weighted-virial identity (Eq. 3.8).
2. Pointwise Tresca and von Mises upper bounds on `|stressI σ lam x|` for all `x` with
   `cylRho x > 0` (Eq. 3.9). -/
theorem thm_2_unified_master_law {μ₀ R₀ lam : ℝ} (hR₀ : 0 < R₀) (hlam : 0 ≤ lam)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x}) :
    ((∫ x in cylExt R₀,
        ((1 / cylRho x ^ 2 + lam) * vecPhi (B x) x ^ 2
          + (lam - 1 / cylRho x ^ 2) * vecRho (B x) x ^ 2
          - 2 * lam * B x 2 ^ 2) / μ₀)
      - (∫ x in cylBore R₀,
        ((1 / R₀ ^ 2 + 2 * lam) * B x 2 ^ 2
          - lam * (vecRho (B x) x ^ 2 + vecPhi (B x) x ^ 2)) / μ₀)
      - (∫ x in cylBore R₀, 2 * p x / R₀ ^ 2) =
      ∫ x in Ωs, stressI σ lam x) ∧
    (∀ (x : E3) (σY : ℝ), 0 < cylRho x →
      (ObeysTresca (σ x) σY → |stressI σ lam x| ≤ max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY) ∧
      (ObeysVonMises (σ x) σY → |stressI σ lam x| ≤ 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY)) :=
  ⟨thm_2_unified_identity hR₀ h hbore, fun _ _ hx => thm_2_pointwise_stress_bounds hlam hx⟩

/-- **Corollary 1(a) (Axisymmetric pure-toroidal tokamak wedging–bursting ceiling, Eq. 3.10).**
Hypotheses:
- `hR₀ : 0 < R₀`, `hlam : 0 ≤ lam`,
- `h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0)` (zero fluid pressure `p = 0`),
- `hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x}`,
- `hBρ : ∀ᵐ x ∂volume, vecRho (B x) x = 0`, `hBz : ∀ᵐ x ∂volume, B x 2 = 0` (purely toroidal field),
- `hσY_int_tr`, `hσY_int_vm` (integrability of the heterogeneous yield weights on `Ωs`).
Conclusions:
1. Bore vanishing `B_φ = 0` a.e. on `cylBore R₀ = {ρ < R₀}` (proved internally from Lemma 1).
2. Tresca and von Mises pure-toroidal ceilings integrated over all of `ℝ³` (Eq. 3.10). -/
theorem cor_1a_toroidal_ceiling {μ₀ R₀ lam : ℝ} (hR₀ : 0 < R₀) (hlam : 0 ≤ lam)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {σY : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hbore : Ωs ⊆ {x : E3 | R₀ ≤ cylRho x})
    (hBρ : ∀ᵐ x ∂volume, vecRho (B x) x = 0)
    (hBz : ∀ᵐ x ∂volume, B x 2 = 0)
    (hσY_int_tr : IntegrableOn (fun x => max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY x) Ωs volume)
    (hσY_int_vm : IntegrableOn (fun x => 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY x) Ωs volume) :
    (∀ᵐ x ∂(volume.restrict (cylBore R₀)), vecPhi (B x) x = 0) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) (σY x)) →
      ∫ x, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) ≤
        ∫ x in Ωs, max (1 / cylRho x ^ 2 + lam) (2 * lam) * σY x) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) (σY x)) →
      ∫ x, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) ≤
        ∫ x in Ωs, 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY x) := by
  have hvan := toroidal_bore_vanishing hR₀ h hbore hBρ hBz
  have hbd := cor_1a_toroidal_bound hR₀ hlam h hbore hBρ hBz hσY_int_tr hσY_int_vm
  have hcont_rho : Continuous cylRho :=
    Real.continuous_sqrt.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
  have hext_meas : MeasurableSet (cylExt R₀) :=
    (isOpen_lt continuous_const hcont_rho).measurableSet
  have hzeroR : volume {x : E3 | cylRho x = R₀} = 0 := measure_cylSphere_zero hR₀
  have hfull_eq : ∫ x, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) =
      ∫ x in cylExt R₀, (1 / cylRho x ^ 2 + lam) * (vecPhi (B x) x ^ 2 / μ₀) := by
    rw [← integral_indicator hext_meas]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure E3), cylRho x ≠ R₀ := by rw [ae_iff]; simpa using hzeroR
    have hbore_meas : MeasurableSet (cylBore R₀) :=
      (isOpen_lt hcont_rho continuous_const).measurableSet
    have hvan_all : ∀ᵐ x ∂(volume : Measure E3), x ∈ cylBore R₀ → vecPhi (B x) x = 0 :=
      (ae_restrict_iff' hbore_meas).mp hvan
    filter_upwards [hne, hvan_all] with x hneR hvx
    by_cases hxE : x ∈ cylExt R₀
    · rw [Set.indicator_of_mem hxE]
    · rw [Set.indicator_of_notMem hxE]
      have hxB : x ∈ cylBore R₀ := lt_of_le_of_ne (le_of_not_gt hxE) hneR
      simp [hvx hxB]
  rw [hfull_eq]
  exact ⟨hvan, hbd.1, hbd.2⟩

/-- **Corollary 1(b) (Finite-solenoid `λ ≥ 0` inequality, critical ratio `α_* ∈ (1.8742, 1.8743)`,
global `λ ≥ 0` minimization, and full two-zone 1D Tresca stress-profile attainment, Eqs. 3.11
and 3.12 in part).**
Hypotheses:
- `hRin : 0 < R_in`, `hα : 1 < α`, `hL : 0 < L`, `hσY : 0 ≤ σY`, `hlam : 0 ≤ lam`,
- `h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0)`, `hΩ_sub : Ωs ⊆ cylAnnulus R_in (α * R_in) L`,
- `hBφ : ∀ᵐ x ∂volume, vecPhi (B x) x = 0`,
- `hT : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY`.
Conclusions:
1. Finite-solenoid `λ ≥ 0` inequality (Eq. 3.11).
2. Existence and uniqueness of `α_* ∈ (1.8742, 1.8743)` satisfying `α_*² - 1 = 4 ln α_*`.
3. Regime I (`α ≥ α_*`): the `λ = 0` bound equals `ln α`, is the global minimum over all
   `lhat ≥ 0`, and is attained by an explicit statically admissible 1D Tresca stress profile
   with bore pressure `σY ln α` and axial force balance `π R_in² (σY ln α)`.
4. Regime II (`1 < α < α_*`): `r_c(α) ∈ (1, α)` is the unique root `> 1` of
   `2 ln r + (1/2) r² = α² - 1/2`, the `lhat = 1/r_c²` bound equals `ln r_c(α) < ln α`,
   is the global minimum over all `lhat ≥ 0`, and is attained by an explicit two-zone 1D Tresca
   stress profile (inner hoop-tension core `[R_in, R_c]` and outer axial-compression jacket
   `[R_c, R_out]` satisfying Tresca yield, radial equilibrium, continuity at `R_c`, bore
   pressure `σY ln r_c(α)`, and exact total axial force balance).
   (The long-solenoid `L/R_out → ∞` field limit and 3D finite-`L` attainment construction of
   Eq. 3.12 are not formalized.) -/
theorem cor_1b_solenoid_phase_transition {μ₀ R_in α L σY lam : ℝ}
    (hRin : 0 < R_in) (hα : 1 < α) (hL : 0 < L) (hσY : 0 ≤ σY) (hlam : 0 ≤ lam)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in (α * R_in) L)
    (hBφ : ∀ᵐ x ∂volume, vecPhi (B x) x = 0)
    (hT : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) :
    ((1 + 2 * lam * R_in ^ 2) *
        ((1 / L) * ∫ x in cylBore R_in, (B x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) -
        (lam / (2 * Real.pi * L)) * ∫ x, vecRho (B x) x ^ 2 / μ₀ ≤
      σY * ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lam * R_in ^ 2) (2 * lam * R_in ^ 2) * u) ∧
    (∃! αStar : ℝ, 1 < αStar ∧ αStar ^ 2 - 1 = 4 * Real.log αStar) ∧
    (∃ αStar : ℝ, (1.8742 : ℝ) < αStar ∧ αStar < 1.8743 ∧
      αStar ^ 2 - 1 = 4 * Real.log αStar ∧
      ((1 / (1 + 2 * (0 : ℝ))) *
        ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + 0) (2 * (0 : ℝ)) * u = Real.log α) ∧
      (αStar ≤ α →
        let R_out := α * R_in
        let s := (1 / 2 : ℝ) - 2 * Real.log α / (α ^ 2 - 1)
        let σρ : ℝ → ℝ := fun ρ => -σY * Real.log (R_out / ρ)
        let σφ : ℝ → ℝ := fun ρ => σρ ρ + σY
        let σz : ℝ → ℝ := fun ρ => σρ ρ + s * σY
        (∀ lhat : ℝ, 0 ≤ lhat →
          Real.log α ≤ (1 / (1 + 2 * lhat)) *
            ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u) ∧
        (∀ ρ ∈ Set.Icc R_in R_out, σρ ρ ≤ σz ρ ∧ σz ρ ≤ σφ ρ ∧ σφ ρ - σρ ρ = σY) ∧
        (∀ ρ ∈ Set.Ioo R_in R_out, HasDerivAt σρ ((σφ ρ - σρ ρ) / ρ) ρ) ∧
        (σρ R_out = 0 ∧ -σρ R_in = σY * Real.log α) ∧
        (-∫ ρ in R_in..R_out, σz ρ * (2 * Real.pi * ρ) =
          Real.pi * R_in ^ 2 * (σY * Real.log α))) ∧
      (α < αStar →
        let rc := rCrit α
        let R_c := rc * R_in
        let R_out := α * R_in
        let σρ_in : ℝ → ℝ := fun ρ => -σY * Real.log (R_c / ρ)
        let σφ_in : ℝ → ℝ := fun ρ => σρ_in ρ + σY
        let σz_in : ℝ → ℝ := σρ_in
        let σρ_out : ℝ → ℝ := fun _ => 0
        let σφ_out : ℝ → ℝ := fun _ => 0
        let σz_out : ℝ → ℝ := fun _ => -σY
        (∃! r : ℝ, 1 < r ∧ 2 * Real.log r + (1 / 2 : ℝ) * r ^ 2 = α ^ 2 - 1 / 2) ∧
        1 < rc ∧ rc < α ∧
        2 * Real.log rc + (1 / 2 : ℝ) * rc ^ 2 = α ^ 2 - 1 / 2 ∧
        ((1 / (1 + 2 * (1 / rc ^ 2))) *
          ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + 1 / rc ^ 2) (2 * (1 / rc ^ 2)) * u = Real.log rc) ∧
        Real.log rc < Real.log α ∧
        (∀ lhat : ℝ, 0 ≤ lhat →
          Real.log rc ≤ (1 / (1 + 2 * lhat)) *
            ∫ u in (1 : ℝ)..α, max (1 / u ^ 2 + lhat) (2 * lhat) * u) ∧
        (∀ ρ ∈ Set.Icc R_in R_c, σρ_in ρ = σz_in ρ ∧ σφ_in ρ - σρ_in ρ = σY) ∧
        (∀ ρ ∈ Set.Ioo R_in R_c, HasDerivAt σρ_in ((σφ_in ρ - σρ_in ρ) / ρ) ρ) ∧
        (∀ ρ ∈ Set.Icc R_c R_out, σz_out ρ ≤ σρ_out ρ ∧ σρ_out ρ = σφ_out ρ ∧
          σφ_out ρ - σz_out ρ = σY) ∧
        (∀ ρ ∈ Set.Ioo R_c R_out, HasDerivAt σρ_out ((σφ_out ρ - σρ_out ρ) / ρ) ρ) ∧
        (σρ_in R_c = σρ_out R_c ∧ σρ_in R_c = 0 ∧ -σρ_in R_in = σY * Real.log rc) ∧
        (-(∫ ρ in R_in..R_c, σz_in ρ * (2 * Real.pi * ρ))
          - (∫ ρ in R_c..R_out, σz_out ρ * (2 * Real.pi * ρ)) =
          Real.pi * R_in ^ 2 * (σY * Real.log rc)))) := by
  refine ⟨cor_1b_finite_solenoid_lambda hRin hα hL hσY hlam h hΩ_sub hBφ hT,
    exists_unique_alphaStar,
    alphaStar, alphaStar_bounds.1, alphaStar_bounds.2, alphaStar_eq,
    (cor_1b_upper_bound hα).1,
    fun hge => ?_,
    fun hlt => ?_⟩
  · have hmin := (cor_1b_global_min hα).1 hge
    have hatt := cor_1b_regime1_attainment hRin hge hσY
    exact ⟨hmin, hatt.1, hatt.2.1, hatt.2.2.1, hatt.2.2.2⟩
  · have huniq := exists_unique_rCrit hα hlt
    have hrc := rCrit_spec hα hlt
    have hup := (cor_1b_upper_bound hα).2 hlt
    have hmin := (cor_1b_global_min hα).2 hlt
    have hatt := cor_1b_regime2_attainment hRin hα hlt hσY
    exact ⟨huniq, hrc.1, hrc.2.1, hrc.2.2, hup.1, hup.2, hmin,
      hatt.1, hatt.2.1, hatt.2.2.1, hatt.2.2.2.1, hatt.2.2.2.2.1, hatt.2.2.2.2.2⟩

/-- **Theorem 4(a) (3D arbitrary-field clear-spherical-bore law and universal cubic mass law,
Eqs. 3.16–3.18; the algebraic part of Eq. 3.15 for `diag(g', g/r, g/r)` is proved separately in
the library as `MagnetStrength.thm_4a_radial_positivity`, while `D(g(r) e_r) = diag(g', g/r, g/r)`
is not proved in Lean).**
Hypotheses:
- `hR : 0 < R`, `h : StaticEquilibrium μ₀ Ωs σ B p`, `hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖}`.
Conclusions:
1. Exact 3D clear-spherical-bore identity (Eq. 3.16) for arbitrary `StaticEquilibrium` (no
   current-free, Rankine, or non-negative pressure assumption needed).
2. For `σT > 0`, `ρs > 0`, `p ≥ 0` a.e., a.e. Rankine yield `ObeysRankine (σ x) σT` on `Ωs`,
   and a current-free `C³` magnetic field on the open bore `B_R` (`divV B = 0`, `curl3 B = 0`
   on `sphBall R`; by Weyl's lemma, cited and not proved in Lean, a distributional current-free
   `B` equals such a field a.e. on `B_R`, with `B 0` the value of that smooth version):
   internal proof of the harmonic mean-value lower bound (via `harmonic_of_div_curl_zero` and
   `meanValue_sq_of_harmonic_vec`), Rankine shell-rearrangement ceiling (Eq. 3.17, sharing
   `σT > 0` and `ρs > 0` with Eq. 3.18), and universal cubic mass law (Eq. 3.18). -/
theorem thm_4a_spherical_cubic_mass_law {μ₀ R : ℝ} (hR : 0 < R)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hbore : Ωs ⊆ {x : E3 | R ≤ ‖x‖}) :
    ((∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀))) +
        (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (2 * p x + vecR (B x) x ^ 2 / μ₀)) =
      ∫ x in Ωs, (R / ‖x‖) * (Matrix.trace (σ x) - compRR (σ x) x)) ∧
    (∀ {σT ρs : ℝ}, 0 < σT → 0 < ρs →
      (∀ᵐ x ∂volume, 0 ≤ p x) →
      (∀ᵐ x ∂(volume.restrict Ωs), ObeysRankine (σ x) σT) →
      (∀ i : Fin 3, ContDiffOn ℝ 3 (fun x => B x i) (sphBall R)) →
      (∀ x ∈ sphBall R, divV B x = 0) →
      (∀ x ∈ sphBall R, curl3 B x = 0) →
      let Vbore := volume.real (sphBall R)
      let Vs := volume.real Ωs
      let avgB := (1 / Vbore) * ∫ x in sphBall R, (3 * p x + ‖B x‖ ^ 2 / (2 * μ₀))
      (‖B 0‖ ^ 2 / (2 * μ₀) + (3 / Vbore) * ∫ x in sphBall R, p x ≤ avgB) ∧
      (avgB ≤ 3 * σT * ((1 + Vs / Vbore) ^ ((2 : ℝ) / 3) - 1)) ∧
      (ρs * Vbore * ((1 + ‖B 0‖ ^ 2 / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ ρs * Vs)) :=
  ⟨thm_4a_spherical_identity hR h hbore,
   fun hσT hρs hp_nn hRank hB_cd hdiv hcurl =>
     thm_4a_rankine_cubic_mass hR hσT hρs h hbore hp_nn hRank
       (meanValue_sq_of_harmonic_vec hR h.hB_L2
         (fun i => (hB_cd i).of_le (by norm_num))
         (harmonic_of_div_curl_zero hB_cd hdiv hcurl))⟩

/-! ## Ten Additional Unconditional Paper Theorems Proved in the Library -/

/-- **Lemma 1 (Lipschitz extension and linear-growth cutoff, Eq. 2.6).**
Hypotheses:
- `h : StaticEquilibrium μ₀ Ωs σ B p`,
- `hv : IsLinearGrowthLip v`.
Conclusion: exact global weighted-virial identity
`-∫ T_M : D(v) dV + ∫ p (∇·v) dV = ∫_{Ωs} σ : D(v) dV`. -/
theorem lemma_1_cutoff {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p) {v : E3 → E3} (hv : IsLinearGrowthLip v) :
    -(∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad v x)) + (∫ x, p x * divV v x) =
      ∫ x in Ωs, frobInner (σ x) (symGrad v x) :=
  lemma1_cutoff h hv

/-- **Theorem 1(b) (Unconditional Lommel integral, harmonic Fourier–Bessel central-field
inequality, and pointwise peak ceiling, Eqs. 3.4 & 3.6).**
Hypotheses:
- `hRin : 0 < R_in`, `hRout : R_in ≤ R_out`, `hL : 0 < L`, `hσY : 0 ≤ σY`,
- `h : StaticEquilibrium μ₀ Ωs σ B p`, `hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L`,
- `hpoloidal : ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0`,
- `hp_nn : ∀ᵐ x ∂volume, 0 ≤ p x`,
- `hB_cd : ContDiffOn ℝ 3 B (cylBore R_in)`, `hdivB : ∀ x ∈ cylBore R_in, divV B x = 0`,
  `hcurlB : ∀ x ∈ cylBore R_in, curl3 B x = 0` (current-free `C³` bore).
Conclusions:
1. Exact Lommel integral `∀ x, ∫₀^x t I₀(t)² dt = (x²/2) W(x)`.
2. Unconditional Bessel central-field inequality
   `cCyl * R_in * B_z(0)² ≤ ∫_{ρ < R_in} B_z²/(π R_in²) dV` (Eq. 3.4, symbolic `cCyl`;
   proved directly from azimuthal averaging, modified Bessel ODE factorization, Plancherel,
   and Cauchy–Schwarz without assuming any Fourier–Bessel amplitude `a(k)`).
3. Pointwise Tresca and von Mises central-field ceilings (Eq. 3.6, symbolic `cCyl`). -/
theorem thm_1b_bessel_ceiling {μ₀ R_in R_out L σY : ℝ}
    (hRin : 0 < R_in) (hRout : R_in ≤ R_out) (hL : 0 < L) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    (h : StaticEquilibrium μ₀ Ωs σ B p)
    (hΩ_sub : Ωs ⊆ cylAnnulus R_in R_out L)
    (hpoloidal : ∀ᵐ x ∂(volume.restrict (cylExt R_in)), vecPhi (B x) x = 0)
    (hp_nn : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hB_cd : ContDiffOn ℝ 3 B (cylBore R_in))
    (hdivB : ∀ x ∈ cylBore R_in, divV B x = 0)
    (hcurlB : ∀ x ∈ cylBore R_in, curl3 B x = 0) :
    (∀ x : ℝ, ∫ t in (0 : ℝ)..x, t * besselI0 t ^ 2 = (x ^ 2 / 2) * besselW x) ∧
    (cCyl * R_in * B 0 2 ^ 2 ≤ ∫ x in cylBore R_in, B x 2 ^ 2 / (Real.pi * R_in ^ 2)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (1 / cCyl) * (L / R_in) * σY * Real.log (R_out / R_in)) ∧
    ((∀ᵐ x ∂(volume.restrict Ωs), ObeysVonMises (σ x) σY) →
      B 0 2 ^ 2 / (2 * μ₀) ≤ (2 / (Real.sqrt 3 * cCyl)) * (L / R_in) * σY * Real.log (R_out / R_in)) :=
  thm_1b_unconditional hRin hRout hL hσY h hΩ_sub hpoloidal hp_nn hB_cd hdivB hcurlB

/-- **Theorem 3 (3D deviatoric-stress global energy law and anisotropy ratios, Eqs. 3.13 & 3.14).**
Hypotheses:
- `h : StaticEquilibrium μ₀ Ωs σ B p`,
- `hn : ‖n‖ = 1` (arbitrary unit axis `n ∈ S²`),
- `hσY_int : IntegrableOn σY Ωs volume`,
- `hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) (σY x) ∨ ObeysVonMises (σ x) (σY x)`.
Conclusions:
1. Exact pressure-independent deviatoric identity (Eq. 3.13).
2. Global anisotropic energy ceiling `|E_⊥(n) - 2 E_∥(n)| ≤ ∫_{Ωs} σY(x) dV` (Eq. 3.14).
3. For any uniform yield ceiling `σY_u ≥ 0`: `|E_⊥(n) - 2 E_∥(n)| ≤ σY_u V_s`,
   `E_∥(n) = 0 → E_mag ≤ σY_u V_s`, and `E_⊥(n) = 0 → E_mag ≤ (1/2) σY_u V_s`. -/
theorem thm_3_deviatoric_energy_law {μ₀ : ℝ} {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    {p : E3 → ℝ} (h : StaticEquilibrium μ₀ Ωs σ B p) {n : E3} (hn : ‖n‖ = 1)
    {σY : E3 → ℝ} (hσY_int : IntegrableOn σY Ωs volume)
    (hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) (σY x) ∨ ObeysVonMises (σ x) (σY x)) :
    (∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ =
      ∫ x in Ωs, (3 * quadForm (σ x) n n - Matrix.trace (σ x))) ∧
    (|perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤ ∫ x in Ωs, σY x) ∧
    (∀ {σY_u : ℝ}, 0 ≤ σY_u →
      (∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY_u ∨ ObeysVonMises (σ x) σY_u) →
      |perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤ σY_u * volume.real Ωs ∧
      (parallelEnergy μ₀ B n = 0 → magEnergy μ₀ B ≤ σY_u * volume.real Ωs) ∧
      (perpEnergy μ₀ B n = 0 → magEnergy μ₀ B ≤ (1 / 2 : ℝ) * σY_u * volume.real Ωs)) :=
  ⟨thm_3_deviatoric_identity h hn, thm_3_deviatoric_energy h hn hσY_int hyield,
   fun hσu hyu => thm_3_energy_anisotropy_ratio h hn hσu hyu⟩

/-- **Theorem 4(b) (Unconditional exterior-multipole spherical Tresca/von Mises ceiling, Eq. 3.19).**
Hypotheses:
- `hR : 0 < R`, `hRout : R ≤ R_out`, `hσY : 0 ≤ σY`,
- `h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0)`, `hΩ_sub : Ωs ⊆ sphShell R R_out`,
- `hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY ∨ ObeysVonMises (σ x) σY`,
- `hB_cd`, `hdiv_bore`, `hcurl_bore`: `B` is `C³` and current-free (`∇·B = 0`, `∇×B = 0`) in `B_R`,
- `hdivB_weak`: weak solenoidal condition `∇·B = 0` in `𝒟'(ℝ³)`,
- `hTM_ext`: current-free exterior `∇·T_M = 0` in `𝒟'({r > R})` (all currents on `∂B_R`).
Conclusions:
1. Exact per-mode multipole radial power integral (Step 6).
2. Exact 3D exterior-divergence-free spherical identity (Step 5).
3. Unconditional dipole mode floor `2π (‖B(0)‖² / (2 μ₀)) ≤ LHS` proved directly from Maxwell's
   equations without assuming any multipole floor hypothesis.
4. Exact Tresca/von Mises ceiling `‖B(0)‖² / (2 μ₀) ≤ 4 σY ln(R_out / R)` (Eq. 3.19). -/
theorem thm_4b_spherical_multipole_law {μ₀ R R_out σY : ℝ}
    (hR : 0 < R) (hRout : R ≤ R_out) (hσY : 0 ≤ σY)
    {Ωs : Set E3} {σ : E3 → Mat3} {B : E3 → E3}
    (h : StaticEquilibrium μ₀ Ωs σ B (fun _ => 0))
    (hΩ_sub : Ωs ⊆ sphShell R R_out)
    (hyield : ∀ᵐ x ∂(volume.restrict Ωs), ObeysTresca (σ x) σY ∨ ObeysVonMises (σ x) σY)
    (hB_cd : ∀ i : Fin 3, ContDiffOn ℝ 3 (fun x => B x i) (sphBall R))
    (hdiv_bore : ∀ x ∈ sphBall R, divV B x = 0)
    (hcurl_bore : ∀ x ∈ sphBall R, curl3 B x = 0)
    (hdivB_weak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (B x) (grad3 φ x) = 0)
    (hTM_ext : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x : E3 | R < ‖x‖} →
      ∫ x, frobInner (maxwellTensor μ₀ (B x)) (symGrad φ x) = 0) :
    (∀ ℓ : ℕ, (∫ r in Set.Ioi R, r ^ (-(2 * (ℓ : ℝ) + 5))) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) =
      ((ℓ : ℝ) + 1) / 2 * R ^ (-(2 * (ℓ : ℝ) + 4))) ∧
    ((1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3)) =
      ∫ x in Ωs, (Matrix.trace (σ x) - 3 * compRR (σ x) x) / ‖x‖ ^ 3) ∧
    (2 * Real.pi * (‖B 0‖ ^ 2 / (2 * μ₀)) ≤
        (1 / R ^ 3) * (∫ x in sphBall R, ‖B x‖ ^ 2 / (2 * μ₀)) +
        (∫ x in {x : E3 | R < ‖x‖}, (3 * vecR (B x) x ^ 2 - ‖B x‖ ^ 2) / (μ₀ * ‖x‖ ^ 3))) ∧
    (‖B 0‖ ^ 2 / (2 * μ₀) ≤ 4 * σY * Real.log (R_out / R)) := by
  have hm := thm_4b_multipole_ceiling hR hRout hσY h hΩ_sub hyield
  have hfloor := thm_4b_dipole_floor h.hμ₀ hR h.hB_L2
    (fun i => (hB_cd i).of_le (by norm_num))
    (harmonic_of_div_curl_zero hB_cd hdiv_bore hcurl_bore)
    hdivB_weak hTM_ext
  exact ⟨multipole_radial_cancellation hR, hm.1, hfloor, hm.2 hfloor⟩

/-- **Theorem 5(a)–(c) (Conformal-distortion classification, `C¹` axisymmetric field bridge,
no-go rigidity, and extremality, Eqs. 3.20 & 3.21).**
Hypotheses: `hμ : 0 < μ₀`, `hρ : 0 < ρ`.
Conclusions:
1. Part (a) (poloidal positivity, Eq. 3.20).
2. Part (b) (full 3D positivity, Eq. 3.21).
3. Part (c) (no-go rigidity and extremality of `w = 1/ρ` and `w = ζ/r`).
4. Explicit `C¹` axisymmetric vector-field bridge (`axisymField_div_and_maxwell`) proving that
   for any differentiable swirl-free axisymmetric field `v(ρ, z) = v_ρ(ρ, z) e_ρ + v_z(ρ, z) e_z`
   at any `x ∈ ℝ³` with `cylRho x > 0`, `divV v x = axisymDiv ...` and
   `-T_M(B) : symGrad v x = -T_M(B_cyl) : axisymSymGrad ...`. -/
theorem thm_5_conformal_classification {μ₀ ρ : ℝ} (hμ : 0 < μ₀) (hρ : 0 < ρ) :
    (∀ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ,
      (∀ Bρ Bz : ℝ,
        let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then 0 else Bz)
        0 ≤ -frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) ↔
        0 ≤ vρ ∧ ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ ≤ vρ / ρ) ∧
    (∀ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ,
      (∀ Bρ Bφ Bz : ℝ,
        let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then Bρ else if i = 1 then Bφ else Bz)
        0 ≤ -frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) ↔
        0 ≤ vρ ∧ ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ ≤ vρ / ρ ∧
          2 * (vρ / ρ) ≤ axisymDiv ρ vρ dvρ_dρ dvz_dz) ∧
    ((∀ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz Bφ : ℝ,
        axisymDiv ρ vρ dvρ_dρ dvz_dz = 0 → 0 < vρ → Bφ ≠ 0 →
        let B : E3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 0 else if i = 1 then Bφ else 0);
        (-frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) =
          -(2 * (vρ / ρ)) * (Bφ ^ 2 / (2 * μ₀))) ∧
        (-frobInner (maxwellTensor μ₀ B) (axisymSymGrad ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz) < 0)) ∧
      (axisymDiv ρ (1 / ρ) (-1 / ρ ^ 2) 0 = 0 ∧
        ‖twoDbarW (-1 / ρ ^ 2) 0 0 0‖ = (1 / ρ) / ρ) ∧
      (∀ z : ℝ,
        let r := Real.sqrt (ρ ^ 2 + z ^ 2)
        let vρ := ρ / r
        let dvρ_dρ := z ^ 2 / r ^ 3
        let dvρ_dz := -(ρ * z) / r ^ 3
        let dvz_dρ := -(ρ * z) / r ^ 3
        let dvz_dz := ρ ^ 2 / r ^ 3
        axisymDiv ρ vρ dvρ_dρ dvz_dz = 2 * (vρ / ρ) ∧
        ‖twoDbarW dvρ_dρ dvρ_dz dvz_dρ dvz_dz‖ = vρ / ρ)) ∧
    (∀ {vρ vz : ℝ → ℝ → ℝ} {x : E3} (_ : 0 < cylRho x)
      {dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ},
      HasFDerivAt (fun p : ℝ × ℝ => vρ p.1 p.2)
        (dvρ_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvρ_dz • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (cylRho x, x 2) →
      HasFDerivAt (fun p : ℝ × ℝ => vz p.1 p.2)
        (dvz_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ + dvz_dz • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (cylRho x, x 2) →
      divV (axisymField vρ vz) x =
        axisymDiv (cylRho x) (vρ (cylRho x) (x 2)) dvρ_dρ dvz_dz ∧
      ∀ B : E3,
        -frobInner (maxwellTensor μ₀ B) (symGrad (axisymField vρ vz) x) =
          -frobInner (maxwellTensor μ₀
            (WithLp.toLp 2 (fun i : Fin 3 =>
              if i = 0 then vecRho B x else if i = 1 then vecPhi B x else B 2)))
            (axisymSymGrad (cylRho x) (vρ (cylRho x) (x 2)) dvρ_dρ dvρ_dz dvz_dρ dvz_dz)) :=
  ⟨thm_5a_conformal_poloidal hμ hρ, thm_5b_conformal_3d hμ hρ, thm_5c_nogo_and_extremality hμ hρ,
   fun {_ _ _} hx {_ _ _ _} hvρ hvz => axisymField_div_and_maxwell hμ hx hvρ hvz⟩

/-- **Theorem 6(a) (Unconditional Lagrangian finite-strain spherical pulsed law, Eq. 3.22).**
Proved directly from an explicit `C²` Lagrangian motion `χ(X, t)` with reference density
`ρ₀(X) ≥ 0`, starting from rest `v_lag X 0 = 0`, obeying `‖χ X t‖ ≥ R` and mass conservation
`∫_{Ωs(t)} ⟪f_body t x, eR x⟫ = ∫_{Ω₀} ρ₀(X) ⟪a_lag X t, eR (χ X t)⟫`, without any abstract
radial moment function `R_mom` or assumed centrifugal bound `hcentrif`. -/
theorem thm_6a_pulsed_finite_strain_law {μ₀ R τ δ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hδ : 0 < δ)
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
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in sphBall R, ‖B t x‖ ^ 2 / (2 * μ₀)) +
        (1 / Vbore) * (∫ x in {x : E3 | R < ‖x‖}, (R / ‖x‖) * (vecR (B t x) x ^ 2 / μ₀)))) ≤
    (2 / τ ^ 2) * (∫ t in (0 : ℝ)..τ, (τ - t) *
      ((1 / Vbore) * (∫ x in Ωs t, (R / ‖x‖) * (Matrix.trace (σ t x) - compRR (σ t x) x)))) +
    (2 * R / (τ ^ 2 * Vbore)) *
      (∫ X in Ω₀, ρ₀ X * (‖χ X τ‖ - ‖χ X 0‖)) := by
  have hmain := thm_6a_lagrangian_finite_strain_pulsed hR hτ hδ hbal hbore hf_supp hρ₀_nn hχ_out
    hχ_v hv_a ha_cont hrest hρ₀_meas hχ_meas hv_meas ha_meas hχ_int hv_bd ha_bd hMv_int hMa_int
    hmass hLHS_int hRHS_int
  have hdiff : (∫ X in Ω₀, ρ₀ X * ‖χ X τ‖) - (∫ X in Ω₀, ρ₀ X * ‖χ X 0‖) =
      ∫ X in Ω₀, ρ₀ X * (‖χ X τ‖ - ‖χ X 0‖) := by
    rw [← integral_sub (hχ_int τ ⟨by linarith, by linarith⟩) (hχ_int 0 ⟨by linarith, by linarith⟩)]
    exact integral_congr_ae (ae_of_all _ fun X => by ring)
  simpa only [hdiff] using hmain

/-- **Theorem 6(b) (Unconditional elastodynamic displacement cylindrical Tresca pulsed ceiling
and crossover time, Eq. 3.23).**
Proved directly from an explicit `C²` displacement field `u(x, t)` starting from rest
(`u x 0 = 0`, `u_dot x 0 = 0`), Newton's law `f_body t x = ρ_m • u_ddot x t`, and the pointwise
final hoop-strain bound `u_ρ(x, τ) / ρ ≤ ε_max` a.e. on `Ωs`, without any abstract moment
function `U`. -/
theorem thm_6b_pulsed_cylindrical_law {μ₀ R_in R_out L σY ρ_m ε_max τ δ : ℝ}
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
    ((2 / τ ^ 2) * ∫ t in (0 : ℝ)..τ, (τ - t) *
        ((1 / L) * ∫ x in cylBore R_in, (B t x 2 ^ 2 / (2 * μ₀)) / (Real.pi * R_in ^ 2)) ≤
      σY * Real.log (R_out / R_in) + ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / τ ^ 2) ∧
    (R_in < R_out → 0 < σY → 0 < ρ_m → 0 < ε_max →
      ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / (tauInertia ρ_m ε_max R_in R_out σY) ^ 2 =
        σY * Real.log (R_out / R_in)) :=
  ⟨thm_6b_displacement_cylindrical_pulsed hRin hRout hL hσY hρm hε hτ hδ hbal hΩ_sub hf_supp
      hpoloidal hTresca hu_dot hu_ddot hu_ddot_cont hu0 hu'0 hu_meas hud_meas hudd_meas hu_int
      hv_bd ha_bd hMv_int hMa_int hnewton hhoop hLHS_int,
   fun hlt hσp hρp hεp => tauInertia_crossover hρm hε hRin hlt hσp hρp hεp⟩

/-- **Theorem 7(a) (Unconditional potential-stratified magnetar deviatoric virial law and
3D exterior dipole field ceiling, Eqs. 3.25 & 3.26).**
Hypotheses:
- Potential-stratified density `f_grav x = ρbar (Φ x) • grad3 Φ x` with `Φ ∈ C¹(ℝ³)`, `Ψ ∈ C¹(ℝ)`,
  `Ψ' = ρbar`, and `Ψ ∘ Φ ∈ L¹(ℝ³)` (eliminating `hΨΦ_ibp` via `barotropic_potential_ibp`),
- `h : WeakForceBalance μ₀ Ω_crust τ_el B p (fun x => ρbar (Φ x) • grad3 Φ x)`,
- `hτ_max : 0 ≤ τ_max`, `hτ_tr` (`tr τ_el = 0` a.e. on `Ω_crust`), `hτ_bd` (von Mises crustal
  breaking limit `√((1/2) ‖τ_el‖_F²) ≤ τ_max` a.e. on `Ω_crust`), `hn : ‖n‖ = 1`.
Conclusions:
1. Potential-stratified deviatoric virial ceilings `|∫ (|B_⊥|² - 2 B_∥²)/μ₀| ≤ 2√3 τ_max |Ω_crust|`
   and `|E_⊥(n) - 2 E_∥(n)| ≤ √3 τ_max |Ω_crust|` (Eq. 3.25).
2. Whenever `Ω_crust = sphShell R_c R_*` (`0 ≤ R_c ≤ R_*`, `0 < R_*`), `B` matches the actual
   3D exterior dipole field `extDipoleField R_* B_eq n` (`0 ≤ B_eq`) a.e. on `{r > R_*}`, and
   the interior satisfies `∫_{B_{R_*}} (|B_⊥|² - 2 B_∥²)/μ₀ dV ≤ 0` (`2 E_∥^{int} ≥ E_⊥^{int}`):
   exact exterior dipole bound `B_eq ≤ √(5 √3 (1 - (R_c/R_*)³) μ₀ τ_max)` (Eq. 3.26), derived
   directly from Eq. (3.25) and `integral_extDipoleField_deviatoric`. -/
theorem thm_7a_magnetar_deviatoric_law {μ₀ τ_max : ℝ} {Ω_crust : Set E3}
    {τ_el : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    {Φ : E3 → ℝ} {Ψ ρbar : ℝ → ℝ}
    (h : WeakForceBalance μ₀ Ω_crust τ_el B p (fun x => ρbar (Φ x) • grad3 Φ x))
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hΨ' : ∀ s : ℝ, HasDerivAt Ψ (ρbar s) s)
    (hΨΦ_int : Integrable (fun x => Ψ (Φ x)) volume)
    (hτ_max : 0 ≤ τ_max)
    (hτ_tr : ∀ᵐ x ∂(volume.restrict Ω_crust), Matrix.trace (τ_el x) = 0)
    (hτ_bd : ∀ᵐ x ∂(volume.restrict Ω_crust), Real.sqrt ((1 / 2 : ℝ) * frobNormSq (τ_el x)) ≤ τ_max)
    {n : E3} (hn : ‖n‖ = 1) :
    (|∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀| ≤
      2 * Real.sqrt 3 * τ_max * volume.real Ω_crust) ∧
    (|perpEnergy μ₀ B n - 2 * parallelEnergy μ₀ B n| ≤
      Real.sqrt 3 * τ_max * volume.real Ω_crust) ∧
    (∀ {R_c R_star B_eq : ℝ}, 0 ≤ R_c → 0 < R_star → R_c ≤ R_star → 0 ≤ B_eq →
      Ω_crust = sphShell R_c R_star →
      (∀ᵐ x ∂(volume.restrict {x : E3 | R_star < ‖x‖}), B x = extDipoleField R_star B_eq n x) →
      (∫ x in sphBall R_star,
        (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀ ≤ 0) →
      B_eq ≤ Real.sqrt (5 * Real.sqrt 3 * (1 - (R_c / R_star) ^ 3) * μ₀ * τ_max)) := by
  have hdev := thm_7a_magnetar_deviatoric h hΨΦ_int
    (fun φ hφ_sm hφ_supp => barotropic_potential_ibp hΦ hΨ hΨ' φ hφ_sm hφ_supp)
    hτ_max hτ_tr hτ_bd hn
  refine ⟨hdev.1, hdev.2, fun hRc hRstar hRle hBeq hΩ hB_ext hB_int => ?_⟩
  subst hΩ
  exact thm_7a_barotropic_dipole_bound hRc hRstar hRle hτ_max hBeq h hΦ hΨ hΨ' hΨΦ_int
    hτ_tr hτ_bd hn hB_ext hB_int

/-- **Theorem 7(b) (Unconditional axisymmetric crustal twist-torque balance and exact per-sphere
magnetic-torque ceiling `π² τ_max`, Eq. 3.27).**
Hypotheses:
- `hRc : 0 < R_c`, `hRlt : R_c < R_star`, `hτ : 0 ≤ τ_max`,
- `h : WeakForceBalance μ₀ (sphShell R_c R_star) τ_el B p f_body` (no stratification assumption),
- `hf_azim : ∀ᵐ x ∂volume, vecPhi (f_body x) x = 0` (axisymmetric body force has zero azimuthal
  component, covering arbitrary axisymmetric gravity and steady axisymmetric rotation).
Conclusions:
1. For any `C¹` radial twist profile `om` with continuous derivative `ψ` vanishing on `(-∞, R_c]`
   and constant on `[R_*, ∞)`: exact 3D crustal twist-torque balance (proving `IsLinearGrowthLip
   (vOmega om)` and orthogonality internally).
2. Under the crustal breaking limit `√((1/2) ‖τ_el‖_F²) ≤ τ_max` on `sphShell R_c R_star`, at
   every sphere `r₀ ∈ (R_c, R_*)` where the spherical-average torque is continuous and the
   elastic/magnetic integrands are measurable/integrable on `S²`: exact per-sphere magnetic-torque
   ceiling `|∫_{S²} sin θ (B_r B_φ / μ₀) dΩ| ≤ π² τ_max` (Eq. 3.27). -/
theorem thm_7b_magnetar_twist_law {μ₀ R_c R_star τ_max : ℝ}
    (hRc : 0 < R_c) (hRlt : R_c < R_star) (hτ : 0 ≤ τ_max)
    {τ_el : E3 → Mat3} {B f_body : E3 → E3} {p : E3 → ℝ}
    (h : WeakForceBalance μ₀ (sphShell R_c R_star) τ_el B p f_body)
    (hf_azim : ∀ᵐ x ∂volume, vecPhi (f_body x) x = 0) :
    (∀ {om ψ : ℝ → ℝ},
      (∀ r : ℝ, HasDerivAt om (ψ r) r) →
      Continuous ψ →
      (∀ r : ℝ, r ≤ R_c → om r = 0) →
      (∀ r : ℝ, R_star ≤ r → ψ r = 0) →
      ∫ x in sphShell R_c R_star,
        ψ ‖x‖ * cylRho x * (compRPhi (τ_el x) x + vecR (B x) x * vecPhi (B x) x / μ₀) = 0) ∧
    (∀ {r₀ : ℝ},
      (∀ x ∈ sphShell R_c R_star, (τ_el x).IsHermitian ∧
        Real.sqrt ((1 / 2 : ℝ) * frobNormSq (τ_el x)) ≤ τ_max) →
      r₀ ∈ Set.Ioo R_c R_star →
      ContinuousAt (fun r : ℝ =>
        ∫ uS : Metric.sphere (0 : E3) 1,
          cylRho uS.val * (compRPhi (τ_el (r • uS.val)) (r • uS.val) +
            vecR (B (r • uS.val)) (r • uS.val) * vecPhi (B (r • uS.val)) (r • uS.val) / μ₀)
          ∂(volume : Measure E3).toSphere) r₀ →
      AEStronglyMeasurable
        (fun uS : Metric.sphere (0 : E3) 1 =>
          cylRho uS.val * compRPhi (τ_el (r₀ • uS.val)) (r₀ • uS.val))
        (volume : Measure E3).toSphere →
      Integrable
        (fun uS : Metric.sphere (0 : E3) 1 =>
          cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) *
            vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀))
        (volume : Measure E3).toSphere →
      |∫ uS : Metric.sphere (0 : E3) 1,
        cylRho uS.val * (vecR (B (r₀ • uS.val)) (r₀ • uS.val) *
          vecPhi (B (r₀ • uS.val)) (r₀ • uS.val) / μ₀)
        ∂(volume : Measure E3).toSphere| ≤ Real.pi ^ 2 * τ_max) :=
  ⟨fun hω_deriv hψ_cont hω_zero hω_const =>
      thm_7b_axisymmetric_twist hRc hRlt.le h hω_deriv hω_zero hω_const
        (isLinearGrowthLip_vOmega_of_compact_deriv hRc hω_deriv hψ_cont hω_zero hω_const)
        (inner_f_vOmega_eq_zero_of_vecPhi_zero _ hf_azim),
   fun hτ_bd hr₀ hcont hmel hmmag =>
      thm_7b_per_sphere_twist hRc hRlt hτ h hf_azim hτ_bd hr₀ hcont hmel hmmag⟩

/-- **Theorem 7(c) (Unconditional exact general self-gravity quadrupole correction identity,
Eq. 3.28).**
Hypotheses:
- `hG : 0 < G`, `Φ ∈ C²(ℝ³)`, `ρm : ℝ³ → ℝ`, Poisson's equation `lap3 Φ x = 4πG ρm x`,
- `h : WeakForceBalance μ₀ Ω_crust τ_el B p (fun x => ρm x • grad3 Φ x)`,
- `hg_L2 : MemLp (fun x => -grad3 Φ x) 2 volume` (finite gravitational field energy),
- `hτ_tr : ∀ᵐ x ∂(volume.restrict Ω_crust), Matrix.trace (τ_el x) = 0`, `hn : ‖n‖ = 1`.
Conclusion: exact general self-gravity quadrupole correction identity (Eq. 3.28) with
`g := -grad3 Φ`, deriving `∇ · T_G = -ρm ∇Φ` internally from Poisson's equation via
`gravMaxwell_weak_of_poisson`. -/
theorem thm_7c_magnetar_self_gravity_law {μ₀ G : ℝ} (hG : 0 < G) {Ω_crust : Set E3}
    {τ_el : E3 → Mat3} {B : E3 → E3} {p : E3 → ℝ}
    {Φ : E3 → ℝ} {ρm : E3 → ℝ}
    (hΦ : ContDiff ℝ 2 Φ)
    (hPoisson : ∀ x : E3, lap3 Φ x = 4 * Real.pi * G * ρm x)
    (h : WeakForceBalance μ₀ Ω_crust τ_el B p (fun x => ρm x • grad3 Φ x))
    (hg_L2 : MemLp (fun x => -grad3 Φ x) 2 volume)
    (hτ_tr : ∀ᵐ x ∂(volume.restrict Ω_crust), Matrix.trace (τ_el x) = 0)
    {n : E3} (hn : ‖n‖ = 1) :
    let g : E3 → E3 := fun x => -grad3 Φ x
    (∫ x, (‖B x - (inner ℝ (B x) n) • n‖ ^ 2 - 2 * (inner ℝ (B x) n) ^ 2) / μ₀) -
      (∫ x, (‖g x - (inner ℝ (g x) n) • n‖ ^ 2 - 2 * (inner ℝ (g x) n) ^ 2) / (4 * Real.pi * G)) =
      ∫ x in Ω_crust, 3 * quadForm (τ_el x) n n :=
  thm_7c_self_gravity_quadrupole hG h hg_L2
    (fun φ hφ_sm hφ_supp => gravMaxwell_weak_of_poisson hG hΦ hPoisson φ hφ_sm hφ_supp)
    hτ_tr hn

end MagnetStrength
