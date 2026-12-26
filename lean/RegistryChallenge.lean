-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Registry Challenge File

Self-contained challenge file importing Mathlib only. Reproduces every public definition from
`MagnetStrength/Defs.lean` and states the five compared headline core theorems
(`thm_1a_cylindrical_law`, `thm_2_unified_master_law`, `cor_1a_toroidal_ceiling`,
`cor_1b_solenoid_phase_transition`, and `thm_4a_spherical_cubic_mass_law` of version 1) with
open proofs for independent verification with `lake comparator`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace MagnetStrength

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices representing Cauchy and Maxwell stress tensors and velocity gradients. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ## Tensor Algebra and Yield Criteria (H4) -/

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}` on `3 × 3` real matrices. -/
def frobInner (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F² = A : A`. -/
def frobNormSq (A : Mat3) : ℝ :=
  frobInner A A

/-- Trace-free deviatoric part `A_dev = A - (1/3) (tr A) I`. -/
def devPart (A : Mat3) : Mat3 :=
  A - ((1 / 3 : ℝ) * Matrix.trace A) • (1 : Mat3)

/-- Equivalent von Mises stress `σ_vM = √((3/2) ‖σ_dev‖_F²)`. -/
def vonMisesStress (A : Mat3) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * frobNormSq (devPart A))

/-- Tresca shear-yield criterion: `σ` is symmetric and `σ_1 - σ_3 ≤ σY`. -/
def ObeysTresca (A : Mat3) (σY : ℝ) : Prop :=
  ∃ hA : A.IsHermitian, ∀ i j : Fin 3, hA.eigenvalues i - hA.eigenvalues j ≤ σY

/-- von Mises shear-yield criterion: `σ` is symmetric and `σ_vM ≤ σY`. -/
def ObeysVonMises (A : Mat3) (σY : ℝ) : Prop :=
  A.IsHermitian ∧ vonMisesStress A ≤ σY

/-- Rankine maximum tensile stress criterion: `σ` is symmetric and `σ_1 ≤ σT`. -/
def ObeysRankine (A : Mat3) (σT : ℝ) : Prop :=
  ∃ hA : A.IsHermitian, ∀ i : Fin 3, hA.eigenvalues i ≤ σT

/-- Bilinear form `uᵀ A v = ∑_{i,j} u_i A_{ij} v_j` on `ℝ³`. -/
def quadForm (A : Mat3) (u v : E3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * A i j * v j

/-- Vacuum Maxwell stress tensor `T_M = (1/μ₀)(B ⊗ B - (1/2) |B|² I)` (Eq. 2.1). -/
def maxwellTensor (μ₀ : ℝ) (B : E3) : Mat3 :=
  Matrix.of fun i j =>
    (1 / μ₀) * (B i * B j - (1 / 2 : ℝ) * (‖B‖ ^ 2) * (if i = j then 1 else 0))

/-- Symmetric gradient `D(v) = (1/2)(∇v + (∇v)ᵀ)` computed from the Fréchet derivative. -/
def symGrad (v : E3 → E3) (x : E3) : Mat3 :=
  Matrix.of fun i j =>
    (1 / 2 : ℝ) *
      (fderiv ℝ v x (EuclideanSpace.single j 1) i + fderiv ℝ v x (EuclideanSpace.single i 1) j)

/-- Pointwise divergence `∇ · v = tr(D(v))`. -/
def divV (v : E3 → E3) (x : E3) : ℝ :=
  Matrix.trace (symGrad v x)

/-! ## Cylindrical and Spherical Coordinates, Frames, and Regions -/

/-- Cylindrical radius `ρ(x) = √(x₀² + x₁²)`. -/
def cylRho (x : E3) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Clear cylindrical bore `{x ∈ ℝ³ | ρ(x) < R_in}`. -/
def cylBore (R_in : ℝ) : Set E3 :=
  {x : E3 | cylRho x < R_in}

/-- Exterior of cylindrical bore `{x ∈ ℝ³ | ρ(x) > R_in}`. -/
def cylExt (R_in : ℝ) : Set E3 :=
  {x : E3 | R_in < cylRho x}

/-- Finite cylindrical annular envelope `{R_in ≤ ρ ≤ R_out, |z| ≤ L/2}`. -/
def cylAnnulus (R_in R_out L : ℝ) : Set E3 :=
  {x : E3 | R_in ≤ cylRho x ∧ cylRho x ≤ R_out ∧ |x 2| ≤ L / 2}

/-- Open spherical bore `B_R = {x ∈ ℝ³ | ‖x‖ < R}`. -/
def sphBall (R : ℝ) : Set E3 :=
  {x : E3 | ‖x‖ < R}

/-- Closed spherical shell `{R_in ≤ ‖x‖ ≤ R_out}`. -/
def sphShell (R_in R_out : ℝ) : Set E3 :=
  {x : E3 | R_in ≤ ‖x‖ ∧ ‖x‖ ≤ R_out}

/-- Cylindrical radial unit vector `e_ρ` (returns `0` on the measure-zero axis `ρ = 0`). -/
def eRho (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then x 0 / cylRho x else if i = 1 then x 1 / cylRho x else 0)

/-- Cylindrical azimuthal unit vector `e_φ` (returns `0` on the measure-zero axis `ρ = 0`). -/
def ePhi (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then -x 1 / cylRho x else if i = 1 then x 0 / cylRho x else 0)

/-- Axial unit vector `e_z = (0, 0, 1)`. -/
def eZ : E3 :=
  EuclideanSpace.single 2 1

/-- Spherical radial unit vector `e_r = x / ‖x‖` (returns `0` at the origin). -/
def eR (x : E3) : E3 :=
  (1 / ‖x‖) • x

/-- Spherical colatitudinal unit vector `e_θ` (returns `0` on the measure-zero `z`-axis). -/
def eTheta (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then x 0 * x 2 / (‖x‖ * cylRho x)
    else if i = 1 then x 1 * x 2 / (‖x‖ * cylRho x)
    else -cylRho x / ‖x‖)

/-- Cylindrical radial component `B_ρ = B · e_ρ`. -/
def vecRho (B x : E3) : ℝ := inner ℝ B (eRho x)

/-- Cylindrical azimuthal component `B_φ = B · e_φ`. -/
def vecPhi (B x : E3) : ℝ := inner ℝ B (ePhi x)

/-- Axial component `B_z = B · e_z`. -/
def vecZ (B : E3) : ℝ := B 2

/-- Spherical radial component `B_r = B · e_r`. -/
def vecR (B x : E3) : ℝ := inner ℝ B (eR x)

/-- Spherical colatitudinal component `B_θ = B · e_θ`. -/
def vecTheta (B x : E3) : ℝ := inner ℝ B (eTheta x)

/-- Stress component `σ_{ρρ} = e_ρᵀ σ e_ρ`. -/
def compRhoRho (A : Mat3) (x : E3) : ℝ := quadForm A (eRho x) (eRho x)

/-- Stress component `σ_{φφ} = e_φᵀ σ e_φ`. -/
def compPhiPhi (A : Mat3) (x : E3) : ℝ := quadForm A (ePhi x) (ePhi x)

/-- Stress component `σ_{zz} = A_{22}`. -/
def compZZ (A : Mat3) : ℝ := A 2 2

/-- Stress component `σ_{rr} = e_rᵀ σ e_r`. -/
def compRR (A : Mat3) (x : E3) : ℝ := quadForm A (eR x) (eR x)

/-- Stress component `σ_{θθ} = e_θᵀ σ e_θ`. -/
def compThetaTheta (A : Mat3) (x : E3) : ℝ := quadForm A (eTheta x) (eTheta x)

/-- Stress component `σ_{rφ} = e_rᵀ σ e_φ`. -/
def compRPhi (A : Mat3) (x : E3) : ℝ := quadForm A (eR x) (ePhi x)

/-! ## Weak Equilibrium Hypotheses (H1)–(H3) and Virtual Velocity Fields -/

/-- Weak momentum balance `∇ · (σ - p I + T_M) = f_body` in `𝒟'(ℝ³)` with bounded structural
support `Ωs` and finite magnetic energy `B ∈ L²(ℝ³)`.
For static equilibrium (H1)–(H3), take `f_body = 0`; for dynamic/pulsed equilibrium (Theorem 6),
take `f_body = ρ_m • a`; for magnetar equilibrium (Theorem 7), take `f_body = ρ_m • ∇Φ`. -/
structure WeakForceBalance (μ₀ : ℝ) (Ωs : Set E3) (σ : E3 → Mat3) (B : E3 → E3)
    (p : E3 → ℝ) (f_body : E3 → E3) : Prop where
  hμ₀ : 0 < μ₀
  hΩ_meas : MeasurableSet Ωs
  hΩ_bdd : Bornology.IsBounded Ωs
  hσ_int : ∀ i j : Fin 3, Integrable (fun x => σ x i j) volume
  hσ_sym : ∀ᵐ x ∂volume, (σ x).IsHermitian
  hσ_supp : ∀ᵐ x ∂volume, x ∉ Ωs → σ x = 0
  hB_L2 : MemLp B 2 volume
  hp_int : Integrable p volume
  hf_int : Integrable f_body volume
  hf_bdd : ∃ Ωf : Set E3, Bornology.IsBounded Ωf ∧ ∀ᵐ x ∂volume, x ∉ Ωf → f_body x = 0
  hweak : ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, frobInner (σ x - p x • (1 : Mat3) + maxwellTensor μ₀ (B x)) (symGrad φ x) =
      -∫ x, inner ℝ (f_body x) (φ x)

/-- Weak static equilibrium (H1)–(H3) with zero external body forces. -/
def StaticEquilibrium (μ₀ : ℝ) (Ωs : Set E3) (σ : E3 → Mat3) (B : E3 → E3)
    (p : E3 → ℝ) : Prop :=
  WeakForceBalance μ₀ Ωs σ B p (fun _ => 0)

/-- Locally Lipschitz vector field with linear growth and bounded derivative outside a ball
(hypotheses of Lemma 1). -/
def IsLinearGrowthLip (v : E3 → E3) : Prop :=
  (∀ R : ℝ, 0 < R → ∃ K : NNReal, LipschitzOnWith K v (Metric.closedBall 0 R)) ∧
  ∃ C R₁ : ℝ, 0 < C ∧ 0 < R₁ ∧
    ∀ᵐ x ∂volume, R₁ ≤ ‖x‖ → ‖v x‖ ≤ C * (1 + ‖x‖) ∧ ‖fderiv ℝ v x‖ ≤ C

/-- Clear-bore cylindrical virtual velocity field `v_cyl` of Theorem 1(a). -/
def vCyl (R_in : ℝ) (x : E3) : E3 :=
  let r2 := x 0 ^ 2 + x 1 ^ 2
  let c := if r2 ≤ R_in ^ 2 then 1 / R_in ^ 2 else 1 / r2
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then c * x 0 else if i = 1 then c * x 1 else 0)

/-- Globally divergence-free deviatoric test field `v_dev(x) = 3 (x · n) n - x` of Theorem 3. -/
def vDev (n x : E3) : E3 :=
  (3 * inner ℝ x n) • n - x

/-- Unified one-parameter test field `v_λ(x) = -v_cyl(R₀; x) + λ v_dev(e_z; x)` of Theorem 2. -/
def vLambda (R₀ lam : ℝ) (x : E3) : E3 :=
  -vCyl R₀ x + lam • vDev eZ x

/-- Clear-spherical-bore virtual velocity field `v_sph(x) = min(1, R/‖x‖) x / R` of Theorem 4(a). -/
def vSph (R : ℝ) (x : E3) : E3 :=
  if ‖x‖ ≤ R then (1 / R) • x else (1 / ‖x‖) • x

/-- Exterior-divergence-free spherical test field `vSphDiv(x) = min(1/R³, 1/‖x‖³) x` of Theorem 4(b). -/
def vSphDiv (R : ℝ) (x : E3) : E3 :=
  if ‖x‖ ≤ R then (1 / R ^ 3) • x else (1 / ‖x‖ ^ 3) • x

/-- Parallel magnetic energy `E_∥(n) = ∫ (B · n)² / (2 μ₀) dV`. -/
def parallelEnergy (μ₀ : ℝ) (B : E3 → E3) (n : E3) : ℝ :=
  ∫ x, (inner ℝ (B x) n) ^ 2 / (2 * μ₀)

/-- Total magnetic energy `E_mag = ∫ ‖B‖² / (2 μ₀) dV`. -/
def magEnergy (μ₀ : ℝ) (B : E3 → E3) : ℝ :=
  ∫ x, ‖B x‖ ^ 2 / (2 * μ₀)

/-- Perpendicular magnetic energy `E_⊥(n) = ∫ ‖B - (B · n) n‖² / (2 μ₀) dV`. -/
def perpEnergy (μ₀ : ℝ) (B : E3 → E3) (n : E3) : ℝ :=
  ∫ x, ‖B x - (inner ℝ (B x) n) • n‖ ^ 2 / (2 * μ₀)

/-! ## Modified Bessel Functions `I₀`, `I₁` and Universal Constant `C_cyl` -/

/-- Modified Bessel function of the first kind of order `0`: `I₀(x) = ∑_{n≥0} (x/2)^{2n} / (n!)²`. -/
def besselI0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, (x / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2)

/-- Modified Bessel function of the first kind of order `1`: `I₁(x) = ∑_{n≥0} (x/2)^{2n+1} / (n! (n+1)!)`. -/
def besselI1 (x : ℝ) : ℝ :=
  ∑' n : ℕ, (x / 2) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))

/-- Lommel weight function `W(x) = I₀(x)² - I₁(x)²`. -/
def besselW (x : ℝ) : ℝ :=
  besselI0 x ^ 2 - besselI1 x ^ 2

/-- Sharp universal cylindrical Bessel constant `C_cyl = ((1/π) ∫₀^∞ 1/W(x) dx)⁻¹` (Eq. 3.5). -/
def cCyl : ℝ :=
  ((1 / Real.pi) * ∫ x in Set.Ioi (0 : ℝ), (1 / besselW x))⁻¹

/-! ## Principal Lambert `W` Branch and Phase-Transition Constants (Corollary 1b) -/

/-- Principal real branch `W₀(y)` of the Lambert `W` function on `[-e⁻¹, ∞)`
(inverse of `w ↦ w e^w` on `[-1, ∞)`). -/
def lambertW0 (y : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ => w * Real.exp w) (Set.Ici (-1 : ℝ)) y

/-- Regime-II inner hoop-tension radius ratio `r_c(α) = √(2 W₀((1/2) e^{α² - 1/2}))`. -/
def rCrit (α : ℝ) : ℝ :=
  Real.sqrt (2 * lambertW0 ((1 / 2 : ℝ) * Real.exp (α ^ 2 - 1 / 2)))

/-- Joint radial–axial stress contraction `I_σ(x; λ)` of Theorem 2. -/
def stressI (σ : E3 → Mat3) (lam : ℝ) (x : E3) : ℝ :=
  (1 / cylRho x ^ 2 - lam) * compRhoRho (σ x) x
    - (1 / cylRho x ^ 2 + lam) * compPhiPhi (σ x) x
    + 2 * lam * compZZ (σ x)

/-- Gravitational Maxwell stress tensor `T_G = -(1/(4πG))(g ⊗ g - (1/2) |g|² I)` of Theorem 7(c). -/
def gravMaxwellTensor (G : ℝ) (g : E3) : Mat3 :=
  Matrix.of fun i j =>
    -(1 / (4 * Real.pi * G)) * (g i * g j - (1 / 2 : ℝ) * (‖g‖ ^ 2) * (if i = j then 1 else 0))

/-- Cylindrical symmetric gradient entries of a swirl-free axisymmetric `C¹` field
`v(ρ, z) = v_ρ(ρ, z) e_ρ + v_z(ρ, z) e_z` at a point `ρ > 0` (Theorem 5). -/
def axisymSymGrad (ρ vρ dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ) : Mat3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then dvρ_dρ
    else if i = 1 ∧ j = 1 then vρ / ρ
    else if i = 2 ∧ j = 2 then dvz_dz
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 / 2 : ℝ) * (dvρ_dz + dvz_dρ)
    else 0

/-- Divergence `∇·v = ∂_ρ v_ρ + ∂_z v_z + v_ρ / ρ` of a swirl-free axisymmetric field (Theorem 5). -/
def axisymDiv (ρ vρ dvρ_dρ dvz_dz : ℝ) : ℝ :=
  dvρ_dρ + dvz_dz + vρ / ρ

/-- Complex antiholomorphic derivative `2 ∂_{ζ̄} w = (∂_ρ v_ρ - ∂_z v_z) + i (∂_z v_ρ + ∂_ρ v_z)`
for `ζ = ρ + i z`, `w = v_ρ + i v_z` (Theorem 5). -/
def twoDbarW (dvρ_dρ dvρ_dz dvz_dρ dvz_dz : ℝ) : ℂ :=
  ⟨dvρ_dρ - dvz_dz, dvρ_dz + dvz_dρ⟩

/-- Radial symmetric gradient `D(g(r) e_r) = diag(g'(r), g(r)/r, g(r)/r)` in spherical basis (Theorem 4a). -/
def radialSymGrad (r gr g'r : ℝ) : Mat3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then g'r
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then gr / r
    else 0

/-- Static-to-inertial crossover time `τ_inertia` of Theorem 6(b). -/
def tauInertia (ρ_m ε_max R_in R_out σY : ℝ) : ℝ :=
  Real.sqrt (ρ_m * ε_max * (R_out ^ 2 - R_in ^ 2) / (σY * Real.log (R_out / R_in)))

/-- Rotation generator vector `rotZ(x) = (-x₁, x₀, 0) = ρ e_φ` (Theorem 7b). -/
def rotZ (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then -x 1 else if i = 1 then x 0 else 0)

/-- Purely azimuthal twist field `v_ω(x) = ω(‖x‖) (-x₁, x₀, 0)` of Theorem 7(b). -/
def vOmega (om : ℝ → ℝ) (x : E3) : E3 :=
  om ‖x‖ • rotZ x

/-- Partial derivative along standard basis vector `e_k` in `ℝ³`. -/
def partialDeriv (k : Fin 3) (u : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single k 1)

/-- Three-dimensional gradient `∇ φ = (∂₀ φ, ∂₁ φ, ∂₂ φ)`. -/
def grad3 (φ : E3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (fun k : Fin 3 => partialDeriv k φ x)

/-- Three-dimensional Laplacian `Δ u = ∂₀² u + ∂₁² u + ∂₂² u`. -/
def lap3 (u : E3 → ℝ) (x : E3) : ℝ :=
  ∑ k : Fin 3, partialDeriv k (partialDeriv k u) x

/-- Three-dimensional curl `∇ × B = (∂₁ B₂ - ∂₂ B₁, ∂₂ B₀ - ∂₀ B₂, ∂₀ B₁ - ∂₁ B₀)`. -/
def curl3 (B : E3 → E3) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then partialDeriv 1 (fun y => B y 2) x - partialDeriv 2 (fun y => B y 1) x
    else if i = 1 then partialDeriv 2 (fun y => B y 0) x - partialDeriv 0 (fun y => B y 2) x
    else partialDeriv 0 (fun y => B y 1) x - partialDeriv 1 (fun y => B y 0) x)


/-! ## Five Compared Headline Core Theorems (Version 1) -/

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
          (2 / Real.sqrt 3) * σY * Real.log (R_out / R_in))) := by
  sorry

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
      (ObeysVonMises (σ x) σY → |stressI σ lam x| ≤ 2 * Real.sqrt (lam ^ 2 + 1 / (3 * cylRho x ^ 4)) * σY)) := by
  sorry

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
  sorry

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
  sorry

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
      (ρs * Vbore * ((1 + ‖B 0‖ ^ 2 / (6 * μ₀ * σT)) ^ ((3 : ℝ) / 2) - 1) ≤ ρs * Vs)) := by
  sorry

end MagnetStrength
