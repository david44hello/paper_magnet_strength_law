-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for 3D Magnetostatic Virial Laws

All shared definitions for the formalization of
*Material Strength Enforces Exact 3D Field and Energy Ceilings on Self-Contained Magnets
from Fusion Coils to Magnetar Crusts* (version 1).
Every definition is written directly on `EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ`,
and Lebesgue `volume` measure, with pure-term bodies and no tactics in definitions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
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

end MagnetStrength
