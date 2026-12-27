# Material Strength Enforces Exact 3D Field and Energy Ceilings on Self-Contained Magnets from Fusion Coils to Magnetar Crusts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/VVMRH.XWHQR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25656439  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639121

## Abstract

The classical magnetostatic virial theorem of Chandrasekhar, Fermi, Parker, and Levy constrains only global magnetic energy under tensile bounds; it is blind to hydrostatic stress under ductile shear yield (Tresca or von Mises) and places no universal ceiling on the magnetic field inside a clear bore. Directly from weak three-dimensional Cauchy–Maxwell equilibrium — assuming only bounded structural support, non-magnetic media (M = 0), and finite magnetic energy B ∈ L²(ℝ³), with no linear-elasticity, isotropy, symmetry, or uniform-winding assumptions — we prove seven exact deviatoric and spatially weighted virial laws. First, for any finite-length poloidal magnet (B_φ = 0 outside a clear cylindrical bore R_in), a divergence-free exterior radial weight eliminates hydrostatic stress, proves three-dimensional fringing (+B_ρ² ≥ 0) tightens the logarithmic Tresca/von Mises ceiling on axially integrated bore pressure, and yields a current-free bore central-field ceiling scaling with L/R_in and governed by the sharp universal Bessel constant C_cyl = 1.730638... Second, a one-parameter radial–axial family couples tokamak inboard wedging and vertical bursting inside one yield budget, covers non-planar stellarators, and uncovers an exact zero-gap phase transition in the bulk-uniform long-solenoid limit at α_* = 1.874263... (α_*² − 1 = 4 ln α_*), proving the classical one-dimensional ceiling σ_Y^{Tresca} ln α is strictly unattainable for 1 < α < α_* and replaced by the sharp Lambert-W law σ_Y^{Tresca} ln r_c(α) (up to 3/2 tighter as α → 1⁺). Third, a globally divergence-free test field resolves hydrostatic blindness under Tresca or von Mises alone via |E_⊥ − 2E_∥| ≤ σ_Y V_s (E_mag ≤ (1/2) σ_Y V_s purely axial; ≤ σ_Y V_s purely toroidal/transverse). Fourth, for arbitrary non-axisymmetric three-dimensional windings (B_φ ≠ 0, including force-free helical coils) around a current-free spherical bore B_R, Rankine tension σ₁ ≤ σ_T implies a universal cubic high-field mass law M_s ∝ |B(0)|³, while every surface-current shell on ∂B_R obeys |B(0)|²/(2μ₀) ≤ 4 σ_Y ln(R_out/R) under Tresca or von Mises. Fifth, we classify swirl-free axisymmetric weighted virial fields via |2 ∂_{ζ̄} w| ≤ v_ρ/ρ (proving B_φ = 0 structurally necessary), derive finite-strain spherical and small-strain cylindrical pulsed-magnet inertial ceilings, and prove magnetar crustal breaking laws for potential-stratified stars with spherical equipotential surfaces alongside stratification-free axisymmetric twist-torque and gravitational-quadrupole balances. Direct three-dimensional numerical suites and a primary-source audit of sixteen real systems spanning over twenty-one orders of magnitude in magnetic pressure confirm zero violations of the corresponding layered and asymptotic estimates across all fourteen terrestrial magnets, with record coils reaching 39%–60% in layered pressure (62%–78% in field).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_magnet_strength_law/tree/v1.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; also mirrored at `main/lean`). **Partial formalization.** Theorem 7(a) allows a bounded measurable density profile, including profiles with jumps. Lean requires the profile to be the derivative of a continuously differentiable function, so it covers only continuous profiles.

Five compared headline core theorems — Theorem 1(a) (Eqs. 3.1 and 3.3, not Eq. 3.2), Theorem 2 (Eqs. 3.8–3.9), Corollary 1(a) (Eq. 3.10), Corollary 1(b) (Eq. 3.11 and the minimization and 1D stress profiles behind Eq. 3.12, not the `L/R_out → ∞` field ceiling itself), and Theorem 4(a) (Eqs. 3.16–3.18) — are proved in Lean 4 using only Lean's three standard axioms, with zero `sorry` and no custom axioms. Four are unconditional; Theorem 4(a) (Eqs. 3.17–3.18) takes `B` to be `C³` on the current-free open bore as an explicit typed input rather than deriving interior smoothness via Weyl's lemma (Weyl 1940, not formalized in Lean), and Corollary 1(a) takes weighted-yield integrability on `Ωs` as theorem hypotheses. Ten additional theorems (Lemma 1, Theorems 1(b), 3, 4(b), 5, 6(a)–(b), and 7(a)–(c)) are proved in the `MagnetStrength` library (not compared in `RegistryChallenge.lean`; Theorem 6(a) takes the pulled-back force identity `hmass` as a hypothesis). For Theorem 7(a), Lean assumes a C¹ primitive `Ψ` of `ρ̄` with `Ψ ∘ Φ` integrable, where the paper’s own proof constructs a Lipschitz primitive with compactly supported composition. For Theorem 7(c), Lean assumes square integrability of the gravitational field where the paper uses Newtonian decay to establish integrability of the gravitational stress. Numerical suites, engineering tables, and the remaining remarks and unformalized parts are outside Lean; see [`lean/README.md`](lean/README.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_magnet_strength_law/

## Contents

- `paper/magnet_strength_law_v2.pdf`: the paper (v2, 25 pages).
- `paper/magnet_strength_law_v2.tex`: its LaTeX source.
- `paper/fig1_solenoid_bessel.pdf, paper/fig2_tokamak_deviatoric.pdf, paper/fig3_spherical_cubic_pulsed.pdf, paper/fig4_real_magnets_audit.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnet_strength_law/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnet_strength_law/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 19:55:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981595** (`2026-12-25 20:18:58 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnet_strength_law/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnet_strength_law/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 12:48:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981689** (`2026-12-26 13:32:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
